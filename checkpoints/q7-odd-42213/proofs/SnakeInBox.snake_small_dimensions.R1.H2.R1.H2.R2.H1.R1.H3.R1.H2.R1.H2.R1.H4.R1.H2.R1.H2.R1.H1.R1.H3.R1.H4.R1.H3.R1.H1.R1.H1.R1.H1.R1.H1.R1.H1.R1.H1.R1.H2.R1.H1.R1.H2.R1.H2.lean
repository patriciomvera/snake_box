import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (lf 103914654638235) (lf 1564735) (lf 1008927827197329564)) (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 113812943986823) (lf 127008828350631)) (node (node (lf 1543675923) (lf 15301640222) (lf 1543675923) (lf 1543675923)) (lf 12684992653) (lf 7449747535) (lf 140754200232120)) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 990909030104334484) (lf 3244315))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (lf 10551960982613777399822) (lf 21475344432) (lf 123710025162959)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663461) (lf 12101424440460528091144) (lf 7315693645)) (node (node (lf 15944596496403) (lf 14227767331) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 44535523123217) (lf 17248936159)) (node (node (lf 963853893275631750) (lf 116561655005256) (lf 963853893275631750) (lf 963853893275631750)) (lf 855785096552530070) (lf 999917878962077846) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466531) (lf 55530236715013) (lf 123709890961617)) (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802173604) (lf 745549) (lf 1958063)) (node (node (lf 83417800140907063963435012) (lf 11274838056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702697) (lf 14027432081) (lf 3252619)) (node (node (lf 101715094462601) (lf 126458199326806) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424494424216) (lf 119311307448473) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3506533) (lf 13355901063) (lf 13355901063)) (lf 125905424130181) (lf 7822338331541218279556) (lf 1603336999258325028)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (lf 1532067) (lf 7315497029) (lf 1007699)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 14698602707) (lf 3211535)) (node (node (lf 50029859676187) (lf 2031851) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 14967087323) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (lf 6936696433977169445004) (lf 4228309023) (lf 1826911)) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 127008023109831) (lf 127008761233574)) (node (node (lf 5570224147) (lf 2031646) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 7449862223) (lf 1007707)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 1499191) (lf 52232641372183) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 581699) (lf 14967038159)) (node (node (lf 7379382255801213173892) (lf 98965710602256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1333091880732508196) (lf 114912455614661) (lf 15906676941)) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 53331750363153) (lf 140754267521214)) (node (node (lf 1253401) (lf 126457259802696) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 136903762043093) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3342687) (lf 4764803079) (lf 4764803079)) (lf 55528357437477) (lf 97926681079912863791333380) (lf 9445746397716005191840)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802157192) (lf 1695949) (lf 17248936145)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 15101206673) (lf 3326211)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 94905178124558541550665754) (lf 136904298930329) (lf 3391797))) (node (node (node (lf 13745036271623) (lf 3457383) (lf 13745036271623) (lf 13745036271623)) (lf 125906229436549) (lf 1630279) (lf 129757741859012)) (node (node (lf 44533509398537) (lf 16644276252) (lf 44533509398537) (lf 44533509398537)) (lf 3288703013) (lf 14832771277) (lf 679987)) (node (node (lf 7822122132367603810436) (lf 15772057652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 1744981) (lf 3178773)) (node (lf 10404369013426366930962) (lf 4094074925) (lf 16846151899) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (lf 8117414157133615890572) (lf 12819325111) (lf 53332690001951)) (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 7896134315035445444742) (lf 909419)) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 16040730831) (lf 2056379)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 123156108116112) (lf 1630403) (lf 23623114846)) (node (node (lf 1155085) (lf 109960827043856) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 119310502109321) (lf 1067481769849749676)) (node (node (lf 46731190542357) (lf 15435874339) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 14027448521) (lf 2105593)) (node (node (lf 153933305790484) (lf 123159530176596) (lf 153933305790484) (lf 153933305790484)) (lf 136901614297257) (lf 123709622509721) (lf 3195179))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88253503491431971867082756) (lf 112713432342661) (lf 1859683)) (node (node (lf 25840603766799) (lf 123155503644696) (lf 25840603766799) (lf 25840603766799)) (lf 876603) (lf 1794255) (lf 15906513073)) (node (node (lf 117110136283283) (lf 11275165736) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6107603027) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 16644833376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325107) (lf 9150562459341049888920) (lf 3522869))) (node (node (node (lf 40134925950983) (lf 3244397) (lf 40134925950983) (lf 40134925950983)) (lf 1368103) (lf 47833655336967) (lf 129757741613220)) (node (node (lf 97317584773257) (lf 12080021534) (lf 97317584773257) (lf 97317584773257)) (lf 7315234853) (lf 15906480325) (lf 2056371)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 3277079)) (node (lf 102265051635858) (lf 499757) (lf 123709890978005) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 52231030431767) (lf 175926021685296) (lf 12913153249393756454942)) (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (lf 6715398561535624495238) (lf 44535120453701) (lf 1958123)) (node (node (lf 14161207443) (lf 1335363) (lf 14161207443) (lf 14161207443)) (lf 91277957943850287122137102) (lf 13893165199) (lf 25502367804)) (node (node (lf 118209782161559) (lf 876611) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 122609976533143) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (lf 417827) (lf 46734412161093) (lf 123710025212121)) (node (node (lf 9887797121270329483268) (lf 85772107743256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716705222821) (lf 972888033719779464) (lf 1958119)) (node (node (lf 29139004465157) (lf 2031651) (lf 29139004465157) (lf 29139004465157)) (lf 26941055115281) (lf 14027432137) (lf 3162371)) (node (node (lf 88520954929301) (lf 15772319828) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 123709622493385) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 125908377247941) (lf 1876069)) (node (node (lf 9961593105864873598982) (lf 15771828248) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532077) (lf 1679437) (lf 1153052362329948336)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 92484965266054652776169490) (lf 6107586579) (lf 3178761)) (node (node (lf 7969822190145161560200) (lf 16644866148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16845856923) (lf 6376087635) (lf 3473719))) (node (node (node (lf 40134925950981) (lf 3244399) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 98531217785703672605851654) (lf 13208364209366475784230)) (node (node (lf 7674638256168252850316) (lf 13422362654) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906250925) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 47830836387863) (lf 125356540198966) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447573) (lf 121510330671253) (lf 3424537)) (node (lf 1279055281468424212) (lf 103916399665309) (lf 123709890928797) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (lf 103914386186381) (lf 4228341815) (lf 1008927827197264028)) (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 1812111379) (lf 15435874334) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 5436465167) (lf 16711876792)) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (lf 828761849185206420) (lf 990910679573102740) (lf 3293467))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (lf 10551960982613777367054) (lf 21475328048) (lf 15101321431)) (node (node (lf 110512261177481) (lf 9663922192) (lf 110512261177481) (lf 110512261177481)) (lf 22542605918217) (lf 1477220814650114056) (lf 7315693613)) (node (node (lf 29138736029715) (lf 14228414548) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 53331750412305) (lf 17248936127)) (node (node (lf 963870386017198226) (lf 117661166649416) (lf 963870386017198226) (lf 963870386017198226)) (lf 828762948696850582) (lf 999917328870719638) (lf 3375401))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (lf 1859747) (lf 55531042086981) (lf 123709890896033)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 745551) (lf 16040911055)) (node (node (lf 83418980732527781374738436) (lf 13087604776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702673) (lf 15101206729) (lf 3260675)) (node (node (lf 88520954912905) (lf 14362173526) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 136903762026649) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3539301) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 8412634141899923931268) (lf 1603340847750348836)) (node (node (lf 26939175837705) (lf 109961632350236) (lf 26939175837705) (lf 26939175837705)) (lf 1925307) (lf 5167947789) (lf 1007667)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 14430134419) (lf 3293455)) (node (lf 10404224882845128286226) (lf 499771) (lf 16846135515) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (lf 8117288054694580748428) (lf 4228243487) (lf 53332690034775)) (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 118211393151111) (lf 130857387475110)) (node (node (lf 82814444134824463330082835) (lf 11274616867) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 100949364644900102929432590) (lf 1007675)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 1540282755446358086) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 680003) (lf 1008928926708973774)) (node (node (lf 7379454317793297612932) (lf 100065222246416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1333088032240467976) (lf 119310502125765) (lf 15906676909)) (node (node (lf 46732801122323) (lf 15033720928) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 12396576851988690042896) (lf 140754267390142)) (node (node (lf 13745439023113) (lf 13422649416) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974297) (lf 119311441764505) (lf 3506473))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (lf 29139809902597) (lf 97926681115943859833552900) (lf 9445746397716005126304)) (node (node (lf 774704907479523460) (lf 109961363914776) (lf 774704907479523460) (lf 774704907479523460)) (lf 385069) (lf 1679555) (lf 16040730801)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 101715631349897) (lf 126458870415456) (lf 101715631349897) (lf 101715631349897)) (lf 12819341499) (lf 136903761928345) (lf 3424565))) (node (node (node (lf 22541129293831) (lf 3506535) (lf 22541129293831) (lf 22541129293831)) (lf 6641602578041397330052) (lf 47834058006599) (lf 129757741858980)) (node (node (lf 10035244958226898321416) (lf 286750) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094042157) (lf 15906513101) (lf 1666398938913718322)) (node (node (lf 7822230220957683957892) (lf 16644472884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464594523139899412) (lf 186922681647172) (lf 3277077)) (node (lf 10404369013426501148690) (lf 4094074909) (lf 14967070875) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (lf 34636696870935) (lf 12819292335) (lf 53332689936415)) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 8486430125394151096454) (lf 876643)) (node (node (lf 14161191059) (lf 12214255651) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 14027448463) (lf 16846119099)) (node (node (lf 118207768879251) (lf 15302418532) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036613654) (lf 12617996332616565440534) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (lf 123156108083344) (lf 1728707) (lf 193520556818512)) (node (node (lf 15944059559941) (lf 116557896908816) (lf 15944059559941) (lf 15944059559941)) (lf 101716168335525) (lf 972891882211819716) (lf 1957999)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 26941189333009) (lf 15101206735) (lf 17249018081)) (node (node (lf 1261021641035644936) (lf 125358553464916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297241) (lf 136903762043081) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (lf 88255274378863047984037892) (lf 125908377215173) (lf 6913040483)) (node (node (lf 43432789794823) (lf 125354526933016) (lf 43432789794823) (lf 43432789794823)) (lf 10994736881380318609442) (lf 1925327) (lf 140753462198480)) (node (node (lf 86321931657349) (lf 16644374568) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 5704933395) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325083) (lf 9150593986187843141784) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3309933) (lf 13745036271621) (lf 13745036271621)) (lf 30239724216359) (lf 56629748359175) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 12214255646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 13758931085) (lf 1859795)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 11363464594523139899412) (lf 186922681532436) (lf 3293463)) (node (lf 119859250954395) (lf 499741) (lf 123709890977949) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3359055) (lf 873787397950718084) (lf 873787397950718084)) (lf 10551816850382935736334) (lf 175926021685296) (lf 12913148743045081579550)) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 40136939708425) (lf 1925347)) (node (node (lf 14161240211) (lf 1597603) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 16040714383) (lf 208915397443644)) (node (node (lf 118209782145171) (lf 1597547) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 999917878962176198) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 811043) (lf 55530505183301) (lf 123710025212065)) (node (node (lf 86321394720901) (lf 10200793112) (lf 86321394720901) (lf 86321394720901)) (lf 97318121808009) (lf 972891882211819656) (lf 16040911055)) (node (node (lf 46731190509573) (lf 2031779) (lf 46731190509573) (lf 46731190509573)) (lf 3288702993) (lf 114912724066449) (lf 3187075)) (node (node (lf 84122774184073) (lf 16644735060) (lf 84122774184073) (lf 84122774184073)) (lf 136901614182553) (lf 136904298930389) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (lf 125905692598437) (lf 117111747289221) (lf 59930162274341)) (node (node (lf 96216999387271) (lf 16644243480) (lf 96216999387271) (lf 96216999387271)) (lf 1925293) (lf 5436448837) (lf 140753461969072)) (node (node (lf 117108257235077) (lf 109963242962996) (lf 117108257235077) (lf 117108257235077)) (lf 12282405043) (lf 14430150867) (lf 3211529)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 8255168603) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 98531217821735768159698950) (lf 1612345298024710182)) (node (node (lf 7674638256168252850312) (lf 14227767326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992677) (lf 1695823) (lf 141303956054201)) (node (node (lf 30238247673863) (lf 126456051843126) (lf 30238247673863) (lf 30238247673863)) (lf 101716973625493) (lf 990910679573217476) (lf 3473689)) (node (lf 1279055281468424204) (lf 103915996946589) (lf 123709890863261) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 155655) (lf 155655)) (lf 88521223348365) (lf 4228341791) (lf 995415378645057692)) (node (node (lf 79791760605864921497911300) (lf 3391859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 118210990497927) (lf 130857387704518)) (node (node (lf 5570207763) (lf 876574) (lf 5570207763) (lf 5570207763)) (lf 15906218125) (lf 6375989319) (lf 140754200232120)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 1761367) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 88521223381137) (lf 1597507) (lf 15101321423)) (node (node (lf 110512261243017) (lf 10939924496) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 1477224663142154248) (lf 7315497005)) (node (node (lf 46730922074131) (lf 14362001443) (lf 46730922074131) (lf 46730922074131)) (lf 11745419407) (lf 53331750395977) (lf 16040845503)) (node (node (lf 963870386017198214) (lf 123158724870216) (lf 963870386017198214) (lf 963870386017198214)) (lf 855785096552431766) (lf 123709622509781) (lf 3408169))) (node (node (node (lf 1543577607) (lf 3293535) (lf 1543577607) (lf 1543577607)) (lf 1351717) (lf 55531042021381) (lf 141302345474209)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 828755251310133384) (lf 876623) (lf 17248936173)) (node (node (lf 83418980840616371454885892) (lf 109962437656616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686313) (lf 123709085524113) (lf 3293443)) (node (node (lf 101715631349909) (lf 15772336214) (lf 101715631349909) (lf 101715631349909)) (lf 4228358203) (lf 136904298930377) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 3359079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 8412670170696942895236) (lf 130307497681061)) (node (node (lf 44531361882121) (lf 116558702215196) (lf 44531361882121) (lf 44531361882121)) (lf 1053944579064430754) (lf 7315496973) (lf 811091)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 14698569875) (lf 3440913)) (node (lf 10404368998033204142098) (lf 4094124085) (lf 14832853147) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (lf 8117414157133615939724) (lf 34638576148511) (lf 53332690034719)) (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 127007486173319) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (lf 3288719375) (lf 14027448519) (lf 8255135803)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (lf 88521156264080) (lf 811075) (lf 1843297)) (node (node (lf 7379454317793767399558) (lf 9664225296) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1333091880732508168) (lf 119311039013063) (lf 15906480301)) (node (node (lf 15944596496389) (lf 15301640227) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 140753462083774)) (node (node (lf 1261021641035644936) (lf 16644636744) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297269) (lf 123709622509769) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (lf 55528894308389) (lf 117111747322053) (lf 9445746397715736690848)) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 483373) (lf 1794253) (lf 17248919761)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 1728595) (lf 3416479)) (node (node (lf 119309428007049) (lf 15033262176) (lf 119309428007049) (lf 119309428007049)) (lf 12685107355) (lf 8265118743802991411352) (lf 3473717))) (node (node (node (lf 22541666164743) (lf 3539303) (lf 22541666164743) (lf 22541666164743)) (lf 8412490009117514285188) (lf 56630151028807) (lf 125909249589412)) (node (node (lf 10035389090457605734408) (lf 1335326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288702989) (lf 14027432077) (lf 2056419)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 1387141674136125476) (lf 186922681647124) (lf 3293461)) (node (lf 102814874558611) (lf 499765) (lf 14698569883) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (lf 52228882915351) (lf 105015844192430) (lf 52232909938719)) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 8486466157489704943750) (lf 1007723)) (node (node (lf 10403111059) (lf 12215148598) (lf 10403111059) (lf 10403111059)) (lf 4228243471) (lf 14966972615) (lf 25502367852)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 11437260579116744491030) (lf 122610110881991) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (lf 303139) (lf 1859779) (lf 193520556818512)) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 7969930299079227113608) (lf 61029808201775)) (node (node (lf 46730922074117) (lf 1335403) (lf 46730922074117) (lf 46730922074117)) (lf 3288719377) (lf 14027448465) (lf 2105569)) (node (node (lf 153933305790472) (lf 126458065109076) (lf 153933305790472) (lf 153933305790472)) (lf 101716973658265) (lf 119311441666201) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (lf 88255274414894044026257412) (lf 117111478853765) (lf 15504023779)) (node (node (lf 43433863667727) (lf 126454038577176) (lf 43433863667727) (lf 43433863667727)) (lf 1433773) (lf 1794243) (lf 140753462198448)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 6107619411) (lf 3358983)) (node (node (lf 7969822186296669536392) (lf 15301697636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16845889723) (lf 9150593986187708924056) (lf 3408183))) (node (node (node (lf 22541666164741) (lf 3342701) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 56630687948871) (lf 1612349146651181126)) (node (node (lf 7674566190327676371080) (lf 548894) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 14832738445) (lf 1859763)) (node (node (lf 17044108140551) (lf 117659958689846) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136010772) (lf 119311307530437) (lf 3375385)) (node (lf 119859250946194) (lf 4094074925) (lf 121510733455517) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (lf 10551960965571011592206) (lf 21475344444) (lf 123710025195735)) (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707295297670) (lf 44535120453641) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 13422362659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1712209) (lf 25502253116)) (node (node (lf 118209782145159) (lf 2031683) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 999917878962176150) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (lf 1351843) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 95117487743109) (lf 10200834072) (lf 95117487743109) (lf 95117487743109)) (lf 101716168319113) (lf 972891882211803272) (lf 16040911023)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 3288670225) (lf 15101206733) (lf 3195139)) (node (node (lf 88520954929289) (lf 123159664394326) (lf 88520954929289) (lf 88520954929289)) (lf 833265998702641304) (lf 123709622493337) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (lf 99517145063557) (lf 125907840311429) (lf 1603340847750594628)) (node (node (lf 113811198713999) (lf 92369446043676) (lf 113811198713999) (lf 113811198713999)) (lf 1532079) (lf 7315529805) (lf 140753327751344)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 14698586323) (lf 3293453)) (node (node (lf 17044376608787) (lf 16644882534) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 6376087579) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 7674638256168252833928) (lf 14362001438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 5436465223) (lf 17181909208)) (node (node (lf 47830433718279) (lf 12214689846) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 990910679573217428) (lf 3490073)) (node (lf 1279055281468375052) (lf 103916332548268) (lf 121510330736797) (lf 3227975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424585) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 121508719763613) (lf 4228309039) (lf 1008927826794610844)) (node (node (lf 79791760605869319544422404) (lf 3539315) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 100617059377319) (lf 127007083520135) (lf 130857387704486)) (node (node (lf 1812127763) (lf 1925150) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488437388) (lf 7449731143) (lf 2056315)) (node (node (lf 30238650327047) (lf 14228676692) (lf 30238650327047) (lf 30238650327047)) (lf 846777897163456660) (lf 52232641470487) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (lf 123705863938201) (lf 565315) (lf 14967070935)) (node (node (lf 6198790635083801870468) (lf 92368640737296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920688686960707141640) (lf 1477224663142137864) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 53331750395921) (lf 140754267521246)) (node (node (lf 963870385950048390) (lf 125357748158536) (lf 963870385950048390) (lf 963870385950048390)) (lf 855784546461073558) (lf 119311441764553) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (lf 29140078370853) (lf 97926090784102505085681668) (lf 9445746397716005191888)) (node (node (lf 112710479093893) (lf 10201096216) (lf 112710479093893) (lf 112710479093893)) (lf 828759099802173576) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 14027399313) (lf 3318163)) (node (node (lf 119307280490633) (lf 16644751446) (lf 119307280490633) (lf 119307280490633)) (lf 4228341787) (lf 123709622395033) (lf 3375413))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 44533509398541) (lf 126454307012636) (lf 44533509398541) (lf 44533509398541)) (lf 1417261) (lf 14027432133) (lf 811059)) (node (node (lf 6641530511650192507012) (lf 12080472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 8043744303020015894674) (lf 3358995)) (node (lf 10404369013426501156891) (lf 4094124061) (lf 14967070931) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 8117414155484147122316) (lf 11732412989545260630046) (lf 53332690001999)) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 127008023044231) (lf 893035)) (node (node (lf 10403094675) (lf 12080021539) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14966989007) (lf 2056411)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (lf 123156108116120) (lf 1614019) (lf 193520556818512)) (node (node (lf 7379454317793767399556) (lf 13087408144) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1333091880732491784) (lf 114912455614601) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 15302156388) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 123709085573321) (lf 137454927200446)) (node (node (lf 1261021641035644936) (lf 117661971955796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107875993) (lf 136904298930391) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (lf 55528088969221) (lf 125907840344261) (lf 9445746396616225063072)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 876591) (lf 1695939) (lf 17248919729)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 5839167571) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 15772418144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16845873339) (lf 9150593986187843240088) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3178861) (lf 40133852209159) (lf 40133852209159)) (lf 8412526040113556504708) (lf 56630687899719) (lf 1062975421309026468)) (node (node (lf 97316510998665) (lf 11274616862) (lf 97316510998665) (lf 97316510998665)) (lf 7315267629) (lf 14832738501) (lf 2056403)) (node (node (lf 17044108140563) (lf 13087719478) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 3227927)) (node (lf 120407060603027) (lf 4094009373) (lf 9224371956933029675162) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 52231030431771) (lf 4228358193) (lf 52232641437727)) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298439) (lf 1646665) (lf 1941739)) (node (node (lf 12013723795) (lf 548899) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 16040714439) (lf 208915397443644)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 105015777091751) (lf 122610110881943) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 319523) (lf 1613893) (lf 23623114832)) (node (node (lf 42333143965709) (lf 16644177936) (lf 42333143965709) (lf 42333143965709)) (lf 101716705222823) (lf 936859236700815496) (lf 1648378493627121710)) (node (node (lf 46732801155093) (lf 1925283) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 123709085556937) (lf 17249018081)) (node (node (lf 153933305774088) (lf 14227955796) (lf 153933305774088) (lf 153933305774088)) (lf 136901614280873) (lf 136903762043033) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 125907571875973) (lf 8634112179769926238370)) (node (node (lf 9961593105863934074886) (lf 10201423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417379) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 5839151123) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 15772450916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824091) (lf 1794139) (lf 3424567))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546759) (lf 56630687883271) (lf 1612349146651181094)) (node (node (lf 7674638247921714299016) (lf 1597470) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 15906480269) (lf 1728691)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 119311307415701) (lf 3408153)) (node (lf 1286173) (lf 4094074909) (lf 123709890928845) (lf 3293509)))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (lf 10551960982613777399830) (lf 175926021685296) (lf 15101321435)) (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1477224663142154308) (lf 1941613)) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 53331750412361) (lf 17249034431)) (node (node (lf 819738705199775878) (lf 2031811) (lf 819738705199775878) (lf 819738705199775878)) (lf 855785096552530086) (lf 972895731106496662) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (lf 1368227) (lf 46734143692805) (lf 123710025179297)) (node (node (lf 112709673787525) (lf 10939990040) (lf 112709673787525) (lf 112709673787525)) (lf 6789194545579406164104) (lf 647245) (lf 1958095)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (lf 11215841098488869093392) (lf 123709085556881) (lf 3227907)) (node (node (lf 101715631349911) (lf 125358687682646) (lf 101715631349911) (lf 101715631349911)) (lf 1116994424628641944) (lf 136903762026697) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (lf 125906229469349) (lf 125908377182341) (lf 1603340847750594596)) (node (node (lf 113261375774854) (lf 98966515908636) (lf 113261375774854) (lf 113261375774854)) (lf 1925295) (lf 5436448781) (lf 1007715)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 14295916691) (lf 3326221)) (node (node (lf 32437673631771) (lf 2031723) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 12765696389844703002650) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137479) (lf 127007486189767) (lf 13208364209366475784230)) (node (node (lf 1204243) (lf 15033171998) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 6376005711) (lf 17181909176)) (node (node (lf 47832447000599) (lf 16644489270) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 972894631594852500) (lf 3522841)) (node (lf 88521223397525) (lf 103916332482716) (lf 1008927827197329612) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a4f1c4090839 0x183c2c549e588de 0x222c42749e788ea 0x18c44f5c77913d3) (w 0x98c1fd838693db 0xd6c1d049ef82be 0x57c12e838693e3 0x27d62a7858c93e7)) (q (w 0x27de38a86e10ad5 0x16424fcc89510b5 0x27ee3ba87571066 0x27fe30889fd836a) (w 0xdba500c6110b21 0x166a501c34f026e 0x227c4194a058c52 0x282644f87d2940f))) (q (q (w 0x6c41c78a0b8eea 0x224a506c137069e 0x28464268a0f912a 0x284e0368075000d) (w 0x6c250ac6f50d0d 0x1bbc3934a1782fe 0x7fc08781f09433 0x8441e681f4821f)) (q (w 0x281c3ba41f18416 0x6d450dc58d03ff 0xcf44a94a1d80fa 0x287e044808d116e) (w 0xe3a510c6e90b19 0x15b2511c18b069e 0x62c2c74a258a9e 0x11f42d04a278a9e)))) (q (q (q (w 0x11542bf4a298c42 0xdba516c1651457 0x1ba4517c3eb025e 0x28060bc8a009463) (w 0x2572519c6530ce9 0x28d64b5895b0b7e 0x28de2e185cb1341 0x28dc4d685c11375)) (q (w 0x232c2df88cc946f 0x269251bca3711b6 0x26b251cc5cb0b92 0x28e651c89d10b8e) (w 0x236c46585c511a1 0x22543c24a3b9472 0x28f60ae857c8f0b 0x28fe419889f104d))) (q (q (w 0x7f43e5888b0f0d 0x22543f3436b86d6 0x290e44788109483 0x212a3b0c4c70ec2) (w 0x220c3754a45913e 0xee44a948838eae 0x222c3e54a47876a 0x21a444088389493)) (q (w 0x293650487c69497 0x20a2527c6e50cc1 0x294e4268a51912a 0x1a22522ca451065) (w 0x21544294a558906 0x1f2252cc7ed14af 0x21343194a5b9482 0x297e241859e94bb))))) (q (q (q (q (w 0x1e1c530c88b1055 0x1c62531c1fd0ae2 0x22544264a659136 0x29a6226857a94cf) (w 0x291c49e83bb12d5 0x29ae24285a0948f 0x1f92536c5430975 0x29241ba4a6f9412)) (q (w 0xb92538c4190fd2 0x11342c14a7384ae 0x29de3e9838c94eb 0xdc253cc5430c9d) (w 0x57449e4a7b869e 0x1d1c3b94a7d928e 0x1dce3a887888e8f 0x131c3db8847102d))) (q (q (w 0x1b04172478985a6 0xd7c1c04a7f8d32 0x121400d4a8182a2 0xb4c3a587b89507) (w 0x2a162ad857c8f73 0x1082543c6e70cc1 0x22243b74a898802 0x2a2e52c84208edf)) (q (w 0x139c25d4a8d8c6a 0xbd41724a8f8972 0x2a4e44a87c89523 0x267e49d899f0035) (w 0x20bc54ac8550f9d 0x2a662b78371152f 0x2a6e2da85cb138d 0x2a6c4d685b71345)))) (q (q (q (w 0x217c440882c953b 0x1984550c56f153f 0x2a9652986369547 0x11342fe814f0b05) (w 0x2aa620882e4954f 0x2aae1b986e90ae1 0x20ba552caa50ae5 0xedc37f4aad90aa)) (q (w 0x2a0e2188a82955f 0x2192558c61d14d5 0x2ad642c8ab3913e 0x19ea55bc6f70745) (w 0x1edc1694ab9956a 0x2aee2f286488f6f 0x135a55ec4f10da5 0x193c28a85e109de))) (q (q (w 0x7bc2f74abf8c9a 0x23dc00d4ac18aca 0xbfc36a48f791da 0x2b16537841c9587) (w 0x2b1e3ab87d30721 0x225a564ca49112d 0x2b2438c4acb9116 0x1bf2566c3751593)) (q (w 0x178c37c4acf8e62 0x2b4e2fe8a7495a3 0x257256ac0a103a1 0x231256bc8cd0772) (w 0x255256cc8c3075a 0x2b6656c83b30772 0xe3256dc7e50839 0x29044494add958a)))))) (q (q (q (q (q (w 0x762570c41d15bf 0x222c3f44ae382a6 0x102447d4ae58f4e 0x2ba6229866c95cf) (w 0x12f2575c7130df1 0x2bbe2268aed8a72 0xdba578c5bf159d 0x10043974af38dd2)) (q (w 0x212c3184af5871a 0x162c57bc8330eae 0x2bee30888ba95f3 0x21da57ec4091175) (w 0x1c6257fc4c71486 0x20cc3ab8b019122 0xfcc2114b038b16 0x20de4458836960b))) (q (q (w 0x213c403c88b100d 0x18d4584c4a5160f 0xa6415b86da9617 0x8fc39683970646) (w 0x1f5e44587d6961b 0x2c32587c18b1175 0x1fc4504b0d8df6 0x2c4e444873e9623)) (q (w 0x1e9a58ac0070f66 0x2c4c4094b179116 0x1c5a589c4c7000e 0x224c38c4b198d3e) (w 0x284438c4b1b8e9a 0xe0a58fc637163b 0xd3c1b64a7394e6 0x2c8e36f865e9643)))) (q (q (q (w 0x1bfa592c35b0705 0x14545868b278e62 0x2b3c2d484910a1a 0x1a0c031843115e2) (w 0x20a444a8804961b 0x29de3ab8a769653 0x37a595c34f0719 0x9343304b2d864a)) (q (w 0x1d263a58748965f 0x1be23a5c35f0239 0x1b9432e4b318e1e 0x1d34414885b0ad6) (w 0x2cce1b086f890b7 0x1f6c59ac8551075 0x2ce62a78af8966f 0xb9259dc24d0551))) (q (q (w 0x19b44694b3d86c2 0x2d0609e856c967f 0x2cfa5a1c69f0da5 0x2cfe2b58437087a) (w 0x18da533ca670f91 0xfb45804a119422 0xedc3e988c30eae 0xe5c4628299071a)) (q (w 0x165439684010646 0x153c46786fd0dfe 0x9c411f86e10dd2 0x20ac59f47d380c6) (w 0x1c1c38c88970e9e 0x120c2ca88cb0e4e 0x2cfe25686da9603 0x230c1f68b010b9a))))) (q (q (q (q (w 0x18b41db82b3056e 0x2c3446687d30d02 0x1cc437f86fd0d06 0x1c1c58188ce9603) (w 0x1cb439486090b2a 0x11a41f683bd072e 0x2cfc2484b0386ce 0x1cb428a8595167f)) (q (w 0x10c414c83230636 0x2b625a2c063047e 0x2c045a283891606 0x1a0c58688cd0fa6) (w 0x1f4e39886ff0dfa 0x18c4580ca590839 0xedc59c895e9607 0x11a437e86ff0b2a))) (q (q (w 0x165437e4b0d8c12 0xd3c2c589749673 0x2d1e1f6836e968b 0x1d4441987cf168a) (w 0x15b4413882f0eae 0x299c1b74757826e 0x1ba409b83ed0c62 0x153c2c547578eae)) (q (w 0xa6418d86da94cf 0x17342568757161a 0x11a430486fd0b2a 0x1a0c031823f0c5a) (w 0x1c623abc5690fa6 0x296c20e47d395c2 0xfb4586c36f14b7 0x1ab426b4b45869e)))) (q (q (q (w 0x10c436d86d50a1a 0xa6417282b71693 0x1c3c38883230dfe 0x1d5c393872d0d3a) (w 0x1d5e3418063047e 0x18c25a5c6ad0da5 0x12b45a54b1d963a 0x1bf417285950b9a)) (q (w 0x1a74387871109ae 0xe5c39687290a2a 0x15a411f862d0862 0x1b6c17c86d29697) (w 0x280657b8a00969b 0x1d5c14a8b4b0dfd 0xe5c20a47578d06 0x1c9c39687110646))) (q (q (w 0x1bfc2df84910a2a 0x18c21889af0dfa 0x2d3e59c872c9697 0x10541ea8b390e4d) (w 0x1bfc5a78323072e 0x16a437e4b4b9696 0x2d4e59b859096a3 0x1ca428a870f0c55)) (q (w 0x179c3154b558e5a 0xf4439386f90a2a 0xc8c1cb841507aa 0x2d2c2c286ff16aa) (w 0xf4634086830c5a 0x179e3698b4d0d61 0x1a0618d82b70531 0xb921e8c75707a1))))))) (q (q (q (q (q (q (w 0x2b7c38b47578e22 0x2d5659b83909697 0x2d5e0bf834f0b22 0x2d66248850d0db5) (w 0x202a4ffc17913fd 0x2d6e3d5880b90aa 0x12923bfc7530efd 0x10f42b54b5d8102)) (q (w 0x2d8609888de96bf 0x15cc5b1ca61112d 0x19b434f84370e2a 0x1b842b64b658cd6) (w 0x225c4178b678e32 0x1f2c3e7874f0ea2 0x1d0439f80068ea3 0x1d3c415856c8f97))) (q (q (w 0x1c641b788970dd2 0x1ddc0db474f8ea2 0x2da64f681b6905f 0x2dae09b83ed0e9d) (w 0x1b5436d84eb0d61 0x2dbe04081b696db 0x2baa5b8c07b0369 0x2042514b738ac2)) (q (w 0x256c21e896296eb 0x25e421e897096ef 0x2dee197842096f3 0xdfa5bec11f0ae5) (w 0x27a43d34b7f86b6 0x1e9e29482ad0c6e 0xab43d6c7530f59 0x1f763a987dc93d3)))) (q (q (q (w 0x1f4253dc13714f5 0x2c5416947538ea6 0x2c5634f87148fa3 0x18da5c0c3ad1649) (w 0x1d441b74b83960e 0x4dc5c2c6e30ea3 0x24f45b5cb6b07da 0xf4639883d0970f)) (q (w 0x15b23d9c7b305a5 0x1b7c32e4b8996c6 0x204e40984c69717 0x2e361fd83f905c9) (w 0x29ca5c7cadf0e39 0x29ce34e86f1079e 0x224c2b586e10e31 0x127a5c8c74d1052))) (q (q (w 0x10525c9c637160e 0x22543bb4b9585b2 0x27e44024b978f92 0x2e6e09888e29733) (w 0x2aa5cec9f90f49 0xbec1c04b9f8066 0x2e8e09b83709743 0x1dec404c8811011)) (q (w 0x2d8609b8b60974b 0x2dfa5d3c17711e1 0x1fa42104ba9875a 0x2eb64f586369757) (w 0x1cfe3a0873f1425 0xe4a3a0c3ad13e1 0x282c0da4a1382ee 0x1dda5d8c393175f))))) (q (q (q (q (w 0x1ce40034bb394a2 0x20415547398e76 0x1d34414856c8e77 0x1f9c2114bb58eee) (w 0x2ee644087a8976f 0x7fc2c74bbb8ef6 0x153c0bf8a17177b 0x2d565aa858e977f)) (q (w 0x2e8a5e0c16d0b21 0x18445004bc38ea6 0x1d5e34e87569403 0x2f162b68bb30361) (w 0x2e8e11a82391745 0x1c625e3c6090c61 0x10dc2b54bc987e6 0x2f360bd81b49797))) (q (q (w 0x1fa43bcc88b0ef1 0x2f462048392979f 0x23f25e9c54f1789 0x1a025eac17f02ee) (w 0x29044144681847e 0x2f5e0bc88f29483 0x6dc5eccb9706e1 0x2f7603b81b697b7)) (q (w 0x12825efc34f0721 0x117c33644a1886e 0x2f8e374858e97c3 0x1b5a5f2c9ff11e5) (w 0x2f3c0da46678cce 0x23ea5f3c0810846 0x1c525f4c1b502ee 0x2cc25f5c74d1126)))) (q (q (q (w 0xfb438b4b318aca 0x2fbe09981b697db 0x2caa5f8c24d0555 0x30407c4bf3958a) (w 0x2fde30888f297eb 0xdbc5fcc6e30e31 0x1d343e4889317f7 0x1f261f68bf28e9b)) (q (w 0x6c43be8a9506dd 0x164452286349127 0x2e965d281b4952b 0x160a5f9c17911f1) (w 0x2044774bfd88be 0x2045f84bff91f2 0x157c1b186f89803 0x226c3e78bfa9807))) (q (q (w 0x301e52c8636980b 0x1c0a604c89f1005 0x30361d98c0b8b6e 0x1c0a607c5c30e05) (w 0x304e1d98c118b96 0x1d4260ac89f0f45 0x2caa3a8c3f7027a 0x296c1b64c178812)) (q (w 0x164260cc3ed14b7 0x306e3088af795ee 0x167260ec5cb0921 0xf5c37c4c1f8ab6) (w 0x102456e43d787b2 0x2b761f683d9869e 0x215429488530c6d 0x308e3088af89843)))))) (q (q (q (q (q (w 0x186c2638a431081 0xf361e683fc9487 0x108a612c0a503b1 0x18dc42988550fda) (w 0x309e19e842290a7 0x163a614c8350b1d 0xe561ca8c2b966e 0x2a52616c3b90e05)) (q (w 0xffa617c6110316 0xeec37f4c3185f6 0x18c11f82991867 0x1bfa61ac73107a2) (w 0x1cc41e88c378766 0x30ee2e186fc9873 0x1cb428a8c1d0df9 0x2d6260ec431169e))) (q (q (w 0x1bf421885b70b96 0x30e461a831b00c6 0xf4634183d10e62 0xa625acc5c90df9) (w 0xc8c37f83b30776 0x3076031823f183a 0x1cb428a8b3f0df9 0x8fc14c8323169e)) (q (w 0x2cfe03186810862 0x1a743878b490ead 0xdba61cc23f186b 0x29bc1c94c3d949a) (w 0x171437e4c3f8842 0x1c9c28a84911883 0x1a0459f828b1872 0x310e03184310d06)))) (q (q (q (w 0x25dc4de8b5712c1 0x1c9c3048c4311a2 0x1a0423482711872 0x2cfc1458aaf00c6) (w 0x6c25abc68307a2 0x4dc505c3931416 0x25dc4b089b102ee 0x1c9a61cc62311fe)) (q (w 0x8fc1388c39186a 0x30d65a7840116a2 0x30d446885af0df9 0x2cfc557828b16ae) (w 0xf4434180630d02 0x12442568b4c967f 0x1cb43ab85150dfa 0xa541cb8b4f0e52))) (q (q (w 0x18c218823f167e 0x1bfa59fc6ff0d06 0x307459f4b4f875a 0x13c43354b3f8d06) (w 0x17246164b578cda 0xab45ad84a2983b 0x160a5adc081087a 0x2d8c2b54c35886e)) (q (w 0x6d261cc43d0e3a 0x1ea63d488810ef6 0x102447f4c43855a 0x2cfe3988b3e988b) (w 0x2162623c55b0afd 0x2d8c38c4c49913e 0x312e1fb813d144a 0x313636d84eb0da9))))) (q (q (q (q (w 0x2ebe0bb8baf1425 0x682627c0810559 0x19d2628c0170026 0x31562c78c538dca) (w 0x1c0262bc1311449 0x151425a4c598b5e 0x77c0f0878898b7 0x317e5d981ae98bb)) (q (w 0x1a22630c7370dfd 0x240d04c638caa 0x2ca42534c658016 0x2b2e565885c9653) (w 0x18742cd4c678e2e 0x158c2cf4c698ac2 0x66c4cf4c6b8336 0x168c31f859e98db))) (q (q (w 0x27d451f856c98df 0x20403d88b098e3 0x31d60bc88fa98e7 0x1c0a5dacbb5035d) (w 0x2e2438c4c778b8a 0x31e644a88669713 0x31ee03080630745 0x1a1a63ec6e50cf5)) (q (w 0x15c0eb4c7f8caa 0x289451f858e9903 0xe0a641c54f08de 0x32160ac81d90066) (w 0x1b9c42a886b0cf5 0xfdc555483b9076 0x20ec1ca4aab827a 0x14dc32743958b1e)))) (q (q (q (w 0x15c45b1871a9077 0x2176445885c990f 0x1972644c85510c1 0x7840fc4a9f953e) (w 0x323601380b89917 0x20a2434c88110d1 0x2ddc2b74c7998f2 0x1932647c4970a9e)) (q (w 0x18843264c918a66 0x30544324c938a66 0x325604d8ae2982b 0x198a64bc4690d19) (w 0x1f34555466398ce 0x220442f4aab905a 0x75c01881d290bf 0x326639b870498cf))) (q (q (w 0xe0c1c083cb1861 0x326e63e858e9863 0x270264ec5a5183d 0x20ca64fc9b50a9e) (w 0x10f42c786611892 0x2a42624c65308de 0x47c2b64a91863a 0x328e0ae857e9943)) (q (w 0xdfa652c6ed0e51 0x1bd41c14ca78dea 0x32ae2ad8ca29953 0x1a656c5430db5) (w 0x2d462e47498e92 0x1682657c1f903fa 0x188c2d04cb18c3a 0x32d623783949967)))))))) (q (q (q (q (q (q (q (w 0x7e265bc8670ced 0x20d43c3858b042a 0x20a441588951116 0x20ae2098aa89053) (w 0xe0a445c2dd07fd 0x1acc3944aa984d2 0x227c413856a9973 0x153c21e858d1066)) (q (w 0x32ee193839e9067 0xd6c4f883230745 0x32fe3298676997b 0x16725d0cba10705) (w 0x240d34cc18c46 0x290420f4cc38016 0x33161e786f89483 0x1fba663c64503b1))) (q (q (w 0x332620f87ef8fe2 0x3f2665c82b13e1 0x194c33d4ccd8a92 0x11bc2514ccf88de) (w 0x3226644877c99a3 0x68a669cc5f0ae5 0x128a0d1c1a50022 0x5a20d2c8651812)) (q (w 0xe7a432c0110012 0x113c3344c0980be 0x19543424cd58d52 0x31c62a78c7099af) (w 0x1e4a66cc0350afd 0x121c53647938fe2 0x33761f98c2699b7 0x1d5a470c3f311c1)))) (q (q (q (w 0x337e396872b0d82 0x238a473c3f311cd 0x10043954ce187e6 0x338e3718707071e) (w 0x19ba672c7ef0841 0xd7c0d34ce78dda 0xbf413641a786b6 0x16c5964ce9806e)) (q (w 0x33a611e8ce8965b 0x124a24ac4310929 0x10d432b44938862 0x124621884908caf) (w 0x119a2b3c4330acd 0x10bc2304467885e 0x118e217846288c3 0x28a2232c42f08c9))) (q (q (w 0x8fc14c4a298b5a 0xa7611f829c8533 0x1ac214dc23f0535 0x8f413646b18d2e) (w 0x9ae11e826a84db 0x32aa137c23d04dd 0x8f45484cab8b56 0x1a9e34786a69523)) (q (w 0xa12140c2370501 0x8dc1414285846e 0xd6611c83588507 0x1122225c4270895) (w 0x10a423d4449884e 0x11e6214847888f7 0x1ada128c23504a1 0x109c22346b78d22))))) (q (q (q (q (w 0x94e11a8252888f 0x2f4212ac23504a9 0x10bc55f4ceb8316 0x2d2616d8b48957f) (w 0x1a3a2c745000d 0x1d0c003473d8e7a 0x1463aa8050800f 0xb4a085c7670215)) (q (w 0x1ec416947438f5e 0xb4e3da82d28eab 0xd6218cc7bb0631 0x1f7c1e443598f8a) (w 0x1d9e40784c68793 0x131a3d7c811098d 0x205c26347b1902a 0x131e40c84c68f6b))) (q (q (w 0x177a285c81b0a15 0x221437545df907e 0x1bae44386ea8f77 0x1423c6c89f0f19) (w 0x227c0854051913e 0x142e44f850a8217 0x1eea2efc8950bbd 0x220418c47bb912a)) (q (w 0x1df642a877c8633 0x1e2a3c8c8550f21 0x1fc41e4478b8fe2 0x1d0e44687428793) (w 0x1cf23b3c88d0ecd 0x223c3aa473d911e 0x1ebe44787ae8eab 0x1e7a3cbc8890f2d)))) (q (q (q (w 0x22243fa479f9112 0x1f7e44487fc8f8b 0xb4a003c87b000d 0x21ec3d842d390f6) (w 0x1d76423875c8f63 0x1db23b1c8470ec5 0x211c3c1476d908e 0x1fc642387f68f07)) (q (w 0x208a3fac8470ffd 0x211c42247f7908e 0x1d1642387448ffb 0x1e6a3dac8470f69) (w 0x1f8c3af479b8fc6 0x133e267801a8ebf 0x6a219c4330035 0x266c00d442f885e))) (q (q (w 0x1096212801a8fc7 0x6a218c4310035 0x132c00d4435886a 0x135626a801a8997) (w 0x6a3ffc9430035 0x260c00d480f9326 0x20564c3801a9023 0x6a40bc98b0035)) (q (w 0x265c00d481992de 0x208e464801a9037 0x6a41fc98f0035 0x22bc00d484592b2) (w 0x6600c84d68037 0x135a423c91b09ad 0x5426b400f801e 0x135e49b8846802b)))))) (q (q (q (q (q (w 0x1f8a32bc2430cad 0x246421247e3926a 0x10d61218434884b 0x203a3ffc90d0ffd) (w 0x247c408480f925e 0x205649188149023 0x206240bc927102d 0x24cc40d4819922a)) (q (w 0x208e45f88229037 0x211241fc92b107d 0x229400d48459222 0x1c7434f866e8037) (w 0x288c5378418908f 0x2a1c1b648558812 0x23c66d487b849a 0xd4c1a887d09103))) (q (q (w 0x221e22984bc910b 0x27e443d48898a86 0x644cf487b9526 0x22364f0800f002a) (w 0x223e2a184570979 0x22560ca8191085d 0x227e0ca8191133d 0x2296204818b071d)) (q (w 0xe7a457c7dd071d 0x1aac1ff48c99862 0xe1c1c1866b06ba 0x320a48cc25f1952) (w 0x4f41fb8b411052 0x1b4a414c46f0a9e 0x5248dc6a90a7a 0xe02495c61f0c4a)))) (q (q (q (w 0x1bc43888ba107fe 0x250e41583a0926f 0x25660a5815b0ffd 0x1a3c17784e10f11) (w 0x25924b7c65f0cc2 0x1b524c1c95b08de 0x11c43e549878d72 0x262e2c685910aae)) (q (w 0xe0a4c7c34f1149 0x237a4c9c35b04ba 0x10ca46fc3ed07e6 0x191a4cbcab7051a) (w 0x10ba4cdc6250a66 0x10244b84a6f8abe 0x2cc5314a8791f2 0x104454840b3888a))) (q (q (w 0x285416382c5073e 0x2852676c28f0d72 0xfac42a4cef8d72 0xd3c61e8a2290ab) (w 0x1a1a678c409187b 0x33ce32a86b9051e 0xaa267ac1771211 0x147407e4cf795ca)) (q (w 0x33ee01d837e99f3 0x2c4a67ec7f3088d 0x15ca67fc5530aa2 0x2ecc2b94d018262) (w 0x129a682c1b71a07 0xf143c44b839706 0x10842a882490622 0x15b415782ad0846))))) (q (q (q (q (w 0x1de45288bb90fd2 0x341e0db87770ef6 0x1b941c382450cc1 0x27e42b9856b023e) (w 0x2e143a74d0994a2 0x2e162d487008e9f 0x342e13a827b0fa1 0x792686c1710f95)) (q (w 0x9e465f41e5820e 0x344630686309a1f 0x344e0da838b0559 0x345635986090e4d) (w 0xaa268bc3550fa1 0x344a68cc237046a 0x1dc2689c7ad0efe 0x12c3b8c18f000e))) (q (q (w 0x6d41568135024a 0x1eb468c877f036e 0x4940bd87489a37 0x34760db81b5026a) (w 0x347e0b881250361 0x347403a806d0e91 0xd5c1c74d219a3e 0x1d22692c1711a47)) (q (w 0x346c09a812502ea 0x346e3bf81b7036a 0x6c2693c02d0ae5 0x2232694c12502de) (w 0x1ba41c74d2b8c4e 0x2944504856d1a5b 0x5dc0d887770eea 0x47c12283849a5f)))) (q (q (q (w 0x34ce20489089a63 0x1de40db8d31055d 0x1c3b54d31962e 0x5c409081b08ed7) (w 0x344c39f87b29a6b 0xfbc2108403080e 0x1eb468c87ef0846 0x19ea39fc77f1a6a)) (q (w 0x34e63298d3784f2 0x26b269dc4810969 0x15f269ecd130102 0x11f45024d3f82c6) (w 0x350e0b2857c9a83 0x3f26a2c1210e89 0x10f42534d478176 0x9dc1c84d498102))) (q (q (w 0x2ec04b80fc9a97 0x1b40ba81b49a9b 0x34360bd8d0c9a9f 0x1c5a6a8c0810369) (w 0xa126a9c68f0d2a 0x1a5438a4d558ca6 0x58c2d3857c9aaf 0x356e38587189ab3)) (q (w 0x17f444643e787ce 0x169c2be8d410bea 0x23a26aec1630ab6 0x6746364d5f87e6) (w 0x10ac213856a98db 0x358e0ba8b129ac3 0x20726b2c7430f79 0x16726b3c52b0ece))))))) (q (q (q (q (q (q (w 0x6da6b4c55b0b4e 0x109c5ba4d6b8056 0x1a4c32f4d6d8852 0x35c6373867a9adf) (w 0xe4a6b1cd631485 0xaaa6b9c30b0612 0xc2c1c64d75849e 0x355e3478d569aef)) (q (w 0x35e611b82350555 0x1a8c6bdc2eb0e39 0x1a84221885a9afb 0x356e1f18d5a9aff) (w 0x1a8426d8b8b0e29 0x1dae3b581449b03 0x35561558d550cc1 0x32fa6c1c04d0cf5))) (q (q (w 0x6da187c30f0612 0x33fa6c2c075026a 0x35842b685730886 0x362628486749b0f) (w 0x1d46b54d8b8a0a 0x360e0258d829ad7 0x1b6a3e0c7cb0f81 0x194c32e4d8d8d72)) (q (w 0x7a60f482209b1f 0x88626184c10a55 0x1ae46c8c4830d09 0x36562ad85809b27) (w 0x35ba6cbc547096d 0x156c6ac4d6f8d1e 0x2e2e5c587169ab3 0x1daa6ccc51f0949)))) (q (q (q (w 0xfc2174d9b8202 0x367e32988829b3b 0x36861f184050839 0x86a0f4c30d03d1) (w 0x129a10dc30b061a 0x5dc480430d8a52 0x2f360368bcc9b47 0x15b26d2c0290555)) (q (w 0x203a084c1250212 0x369e0078019002a 0x1cba6bdc2ef1af5 0x1d41574da98d72) (w 0x12c6cd4dab849e 0x346415681b5036e 0x36be3be81b09b5b 0x6dc6d8cbbb055d))) (q (q (w 0x36d635c868a9b67 0x36b26cec23d1b39 0x1f2c4104db79b56 0x1ec6c3852b024a) (w 0x216a410cd6100da 0x1c526dcc4db09ba 0x204c2b585db0cb6 0x42402587cb19fe)) (q (w 0x20840da82af055a 0x13fc6b08d851aae 0x176e20584208213 0xc443d9876f031d) (w 0x1fbc2108d5b1a26 0xab40258d571a32 0x6d40db81010f5a 0x1d7c412476f8efe))))) (q (q (q (q (w 0x1d7e26f80b90a56 0x346634786930cb9 0x180a6ddc1770721 0x10c26dec57f09de) (w 0x13744fb4dbf8032 0x34a45894dc189b6 0x370e6c28d111a9e 0x37163da88730d4d)) (q (w 0x36146a78d290fa1 0xcc43f7877f1b42 0x13fc3c44dc7866e 0x18c46888d5b1b82) (w 0x20c442b889d0c6e 0x371e19b83311b8e 0x34a420583f10fa1 0x108c6d08d851a9e))) (q (q (w 0x215c3f7877f0842 0x27ac0da4dc98c62 0xcc419b87b69b97 0x1af414a86869b9b) (w 0x18d458384a69b9f 0x1de458b8db6960f 0x24226dbc4230fd2 0x24e46ae89bb1b8e)) (q (w 0x5126e8c99d13be 0x6d40db8d6b0202 0x26b40408d491706 0x1dfc1b381f71ba2) (w 0x1db4427880710ae 0x21345078d5b1b9a 0x374e49c89df0c6e 0x1c2420786130f11)))) (q (q (q (w 0x1c7438c841d0d42 0x1f846e988e907e6 0x1fbc5078d5b05a6 0x24e431b8857109a) (w 0xcdc198899d13be 0x356c56f8da09bab 0x375e3c48a4315bf 0x375c6ecc60d1211)) (q (w 0x26b46eec5251bb7 0x26744ef89391ba2 0x13fc19b8331138e 0x277c49c8dda9bbf) (w 0x1ff46e64de1933a 0x7ec10b83c70c36 0x22743f7878b083a 0x130435084df0e3a))) (q (q (w 0x37843fec3f309fe 0x375427f8ddf11d2 0x277c49c8331066e 0x37864ec8ddf938e) (w 0x1834309840b0f11 0x35744dd8d7f1212 0x271c4ce89df1272 0x21345078d5b0842)) (q (w 0x108c1f988e907e2 0x36b26f1c8570fde 0x378c4d680811a92 0x201c2118dab07e6) (w 0x213c3f7877f0f5a 0x26741b3863710ae 0xfc42058dd69bcb 0x1de43f484230842)))))) (q (q (q (q (q (w 0x1d526e1ca431b86 0x298440f88971ab6 0x1d403d88210a56 0x29863f0840e9043) (w 0x277c49c8dd91b85 0x378c6f284ff133a 0x271c4d68d5d1376 0x34a420587d09bb3)) (q (w 0xf8c1f889091a9e 0x1ddc21184211b0a 0x26ec6ec8d7f0fce 0x26744ef89391aba) (w 0x31b26ecc9ad138e 0x156c2d38d69145a 0x2c5c6c081091376 0x29444fc8a0f0ef2))) (q (q (w 0xfcc21187e70fd2 0x24e44d68dd911d2 0x25fc6f28609138e 0x1e243f485da9bb3) (w 0x36dc1f183f11a62 0x26744ef893906ce 0x370c68d88569b6f 0x242430684c71b6e)) (q (w 0x26744ef893903ee 0x25fc6f284ff06b6 0x108c69887e89a37 0x149468d88e907e6) (w 0x37846f28dd90102 0x346e4bf835b13b2 0x34c64e38dd51bc9 0x36ac38481011ac5)))) (q (q (q (w 0x2c5c38c81b5036e 0x1f9c3f48a0f0ef2 0x376421180810a4a 0xf7469884ff1bbe) (w 0x26744ef89391a36 0x150436b4d1b93b2 0x1ae43978627111a 0x13ec2ad86f90cae)) (q (w 0x1a846e387891376 0x1c24200840f0d3e 0x2c7420e871d0e0e 0x25fc1ad899d13c2) (w 0x22dc19788570fde 0xcc416987e1067a 0x18c44268a0f1ab6 0xcdc49c89df13b2))) (q (q (w 0x42a88144881f 0x4040f1818f0bbe 0x93c6b58d548003 0x46e38d4f028a) (w 0x6dc3da81010e12 0x3604040851f036a 0x23a46e88dd3135a 0x1e0c3ce840f07e6)) (q (w 0x37343aa876d0e8e 0x24e41b38331066e 0x1dfc4e3899d13be 0x356c4fc88570f5a) (w 0x346c318884d141e 0x3724484400193b2 0x277c49c8d5d1376 0xfcc47489c7133a))))) (q (q (q (q (w 0x18c442b87ef0846 0x1dbc6e48dac828b 0xfc40a289ad0102 0x42118dab07e6) (w 0x1fbc3bf87ad141e 0x346c3188857109a 0x26744ef893906ce 0x2b94156400193b2)) (q (w 0x4b40fc41458842 0x1c243c1874503d6 0x34d46ad87191b9a 0x1e2c50789e3179a) (w 0x215c42687ef0efe 0xd541e4418f87e6 0x1c643aa889d0806 0x14ac38485dd103e))) (q (q (w 0x18dc27f87fd1bae 0x374447483f3031e 0x26744ef8939135a 0xcdc198833d138e) (w 0x374c0c788e8881f 0x26744ef89390c6e 0x1ecc6ba87ca8e8f 0x6d420181710716)) (q (w 0x1dfc3d6841d179a 0x1db638c889d0fde 0x103c3a384ff1bb9 0x277c49c8331066e) (w 0x27644e38001133a 0x26ec68f8744881f 0x101c1f88d5d0f6e 0x2f346d588e91ab6)))) (q (q (q (w 0x1cfc50784210846 0x21343f7877f0f5a 0x26744ef893910ae 0x290c1398dba8edf) (w 0x1b8c38486a31bae 0x283c6c087190e3a 0x1f943f38a0913f2 0x186a3f0c4ff0846)) (q (w 0x108469084091092 0x370c6bf87e70eee 0x2f323fec63709fe 0xe1c3e582451b62) (w 0x341c08f8125026a 0x422410c7b31042 0x29445078779162e 0x101c21087e70fd2))) (q (q (w 0x26ec3fe84c11042 0xfcc1f888e91aba 0x13fc3f083dd07c6 0x24e44d6876f0c6e) (w 0x4264e3899d13be 0x1dfc3d6873f1b59 0x2e0c42b8441087a 0x51239fc0810c6e)) (q (w 0x376c410c273080e 0x13fc29287e107e2 0x103c08480810e7e 0x26744ef893906ce) (w 0x41c483bf13b2 0x177a084c1a9053e 0x78c1278d6b149e 0x5dc0b887090f96))))))))) (q (q (q (q (q (q (q (q (w 0x20428f81b50f6a 0x1e0c4748dd1135a 0x37340c787b31b02 0x24e419883370e8e) (w 0x2f344fc899d13be 0x283c6ad88570efe 0x10820c7c631109a 0x1fbc0c7876f1a7a)) (q (w 0x2764084863110ae 0x1cba000c001138e 0x151c45b41098dda 0x12140ce859e831f) (w 0x14e422684b483c7 0x167c3138055111a 0x12142ad8d410b36 0x1cfe3f7841c881f))) (q (q (w 0x18da3a3c55b0b45 0x15442b5476f9612 0x1de43f4841c8fc3 0x2c265e781b69093) (w 0x341e3bd8809094d 0xaaa68dc4410945 0x194c13c8661173a 0x34c660a82aa9a43)) (q (w 0x19ea69ac1351a09 0x9e43298d0f0a0e 0x355606e80fa9a7b 0x22326aec4830975) (w 0x37226b1c5310a72 0x1cc45a74d6b9b8e 0x15fc27784629aeb 0x2c0a88d818afa)))) (q (q (q (w 0x166c030819f1b57 0x36b62ad85a90b3a 0x204c67186a10e29 0x1cc43e58a09141e) (w 0x184c09287e50fce 0x35ac69784210c1a 0x26044d5891d1b8e 0xa7c5ff8a8702ee)) (q (w 0x2044b8806d00ea 0x36de27f86309b63 0x6a46d68db11341 0x36c604089a70002) (w 0x26826ddc73116a1 0xa7c5ff8dbb1ad6 0x2044c089ab123a 0x46ba8db10c12))) (q (q (w 0x36c66ba897097ff 0x372620e8b910fcd 0x6d2644cc89036d 0x2c242104dd193da) (w 0x2eee5dd82aa9ba7 0x16742cd8061033d 0x184c29287b49bab 0x35ac3db8b830c1a)) (q (w 0x10142058cdf05ce 0x25b448a89130802 0x295c6e14dd792fa 0x183430985250fda) (w 0x371c6b58b830842 0x375c4be896d1226 0x46ba88f30e62 0x34a46c287ca9b87))))) (q (q (q (q (w 0x2de46e14d4f9a9e 0x35d40d48dad12e6 0x2de60008bff1b62 0x9241f886a30cc5) (w 0x13bc00784628cc7 0x35aa231c57d0afe 0x25f44b689130c12 0x35d46dd897311e6)) (q (w 0x36b25bcc00116f2 0x1a1a6d6c1a90712 0x1ae43938db18dda 0x9e44da8dc38e62) (w 0x1dd4504839304e2 0x375e2048177036a 0xf4439386ed0d09 0x37663988dc30d72))) (q (q (w 0x1f4a6edc7dd10d9 0x375c47d47d387e6 0x2d2e5a5841c9baf 0x375a410c3311041) (w 0x2de45ff80011b5a 0x21b420b8d129b5b 0x1c1c1738cbf0eda 0x1cb43958cdf0d66)) (q (w 0x26ac48e8401080e 0x375e13c8981123e 0x375c5d8817711f1 0x1cc46ec89a904f2) (w 0x131c38486629baf 0x4d43a287490f6e 0x341428f8525024a 0x6d2331c43d1706)))) (q (q (q (w 0x29442b74ddd9a1a 0x101c20186629bbf 0x14943f087b49bc3 0xab46a48dcd0a3e) (w 0x1dec5288bb91012 0x37826f1c43d0eee 0x37862018de3179a 0x344c44c84171aa5)) (q (w 0x226668c886310be 0x8d46908dd91261 0x265435986789a27 0x1cc46ec872d1566) (w 0x10a42168d6d1006 0x100444c8d131bc2 0x1c2c3b64679887a 0x1db6410866307c6))) (q (q (w 0x2ec40bd8145066e 0x344e53b87a29133 0xab46f0cae50831 0x226633c88989bcb) (w 0x35b44028a511ac1 0x200465f847a9bcf 0x2acc4058d1d0946 0x218c42c88610efe)) (q (w 0x226426286911a32 0x19e45d8817b087a 0x2e7433044c59bce 0x19e611a823b1af2) (w 0x1d546e68249055d 0x147c23d87fb0fea 0x2ee44048d490946 0x100c1c581b50ef6)))))) (q (q (q (q (q (w 0x9cc13c843d0cf2 0xb343b6438b84ee 0x198e21e86790cc6 0x19e4262827704e6) (w 0xa8433047f5887a 0x20143f789f90842 0x1fd42168d6d101a 0x10f433c84c50716)) (q (w 0xe2c6e189da8717 0x19e4262827104f2 0x6d21c5cdd7087a 0x1e5c68682551776) (w 0x131421f8d34898b 0x1cc466f82e70f66 0x275449784010806 0x2ec2262c991125a))) (q (q (w 0xd9c41084c51b46 0x37644e944c5934e 0x41c584c504f2 0xe2e5bc8bff1b5a) (w 0x1024262cdbb11f5 0x2ec40bb84c48feb 0x36d2262c0010fea 0x36ec4da87311672)) (q (w 0x4262827904e2 0x13161c58b7917fe 0x20143fac9f91a31 0x11ec5ad8b751b9a) (w 0x361468e87451002 0x10f433c8bcd1a3e 0x1ddc3fa8de28ff7 0x1fd621e86790ff6)))) (q (q (q (w 0x100c5d8817b0ed9 0x19e43fa82cd05a2 0x37743d942cd887a 0x19e621e86791bc6) (w 0x100c5d8817b0cc5 0x93c12489050cf2 0x208428f82cd1a42 0x23e421e8de7160e)) (q (w 0x10245d742cd8c12 0x18c2166c2cd0cf3 0x23d4331476d94b2 0x9dc13988f9120a) (w 0x1fd60bb8dd08cc7 0xb3630482cd0cc6 0x182416687f51201 0x2ffc5bc838b098a))) (q (q (w 0xe2e28b872e859b 0xdfa262c5270c6d 0x168a293c241047a 0x2e42331c16d08d2) (w 0x36fa3facd0907ba 0x1ff23fdc47d090a 0x183421087ed14ae 0x23fecd6b1b8e)) (q (w 0x28241c748218e62 0x107437188998fca 0x5dc1f987d3125b 0xfcc4f14b398812) (w 0x2de60a8843096b7 0x1c525cec55b1459 0x2e3c2114baf8e0e 0x12e25ddc3f3171f))))) (q (q (q (q (w 0x2eaa547ca8f08ce 0x151c25d4bab8ef2 0x1a6c32b4bff8116 0x12ec01a84b28caf) (w 0x32fe23384b28d37 0x15fa684c279187d 0xf7438e4d1982a2 0x18c4529856c9a3b)) (q (w 0x33ee67d838094a7 0xb342d988210df9 0x6742d042cd8002 0x158c2194821890a) (w 0x175c3b080d69a3f 0x18ac294851f0a4a 0x88c2348515094a 0x376435c86090d16))) (q (q (w 0x9dc3c688091382 0x1dec138827904e6 0x10240da8bb10eea 0x262431688fd02ee) (w 0x179a06bc0811386 0x35c4ba45d78d7e 0x44d18731169e 0x19e447e40d7859a)) (q (w 0x58c5c683808ec3 0xb346ba89749a43 0x10243fe4d358002 0x23f44e18989124a) (w 0x1cc437e85bf135e 0xb344df8d3501ae 0x16fc37e40018002 0xb36400847a81af)))) (q (q (q (w 0x18d2186c07d0619 0x1ff628f849f0a0a 0x15b269ac3350bb5 0xc3c2104d6b8262) (w 0x10ec350865c9adb 0x5dc204838e9b47 0x36fe33c89089b5b 0x19d26c5cd8b0c69)) (q (w 0x1fc44394dc38d6e 0x15aa6e3c6a70892 0x24226e8c861155a 0x36dc31b4dd79672) (w 0x5dc20482229b6f 0x35966b2833e9bbb 0x378e203827d0719 0x34346f3c27f0721))) (q (q (w 0x37a63db87b30e8a 0x140628084fd0ce9 0xcbc1634d8b9b16 0x1ada6f5c06704e2) (w 0xbc07c4ded90ee 0xcec2114def81f6 0x184c31a4df187e2 0x37d6143839e9be7)) (q (w 0x2d9a6fbc6270b35 0x18c26fcca51141e 0xbc41284dfb8432 0x37fe35c86849bfb) (w 0x15ca5e8c17717a1 0x1a1a700c445026a 0x380e3428b3f967e 0x1242702c5170925))))))) (q (q (q (q (q (q (w 0x166603085150b32 0x1802703c5b70e01 0x1c12300c607099a 0x14a431a46078b7e) (w 0x3ec01780cc9c13 0x5541c0402f81f2 0x383606780fa9c17 0x321a707c5150929)) (q (w 0x15c2643c6df0dca 0x1b845504e11955a 0x2a86643871b0cba 0x1b72643c0590925) (w 0x172464c4e138d52 0x385e29488a69c2b 0x38661d1805703a9 0x29163188a450b19))) (q (q (w 0x167270dc46f15f1 0x138c0fe4e1d8332 0x387e3708b1c89c7 0x38860cc8ab70b3d) (w 0x2912711c08f0865 0x14542494e258c22 0x74c02a81d89c4f 0x38ae3708a449c53)) (q (w 0x32a43364e2d963a 0x38c628e84b69c5f 0x112639c87f30891 0x9b2508ca110e39) (w 0x2792719c3831742 0x9943354c7d98fa 0xf443434e358d56 0x184431a43d18d0a)))) (q (q (q (w 0x38e632a866a9c6f 0x32ea71dc6550cd1 0x156c2cf4cbb8652 0x38fe2d989449c7b) (w 0x1ffa720c271199d 0x1d02721c16502a2 0x3402604c35b1812 0x11bc2c84d01887a)) (q (w 0x391e02f829a9c8b 0x19d2724c65507a1 0x1e5c4094e4b9496 0x19ea727c2511c9b) (w 0x32ec3ab4e519496 0x394e415872d0e56 0x39562dc84530af5 0x31565038ab318a9))) (q (q (w 0x1b7272bc31b0535 0x57c5544e598a86 0x39760ce8e3c9cb7 0x197a72fc43d0ae5) (w 0x15545224e618ca6 0x35ec2114e638c16 0x345a732c3f11af7 0xe4c1c78d2504fa)) (q (w 0x399e2a1864c9a2f 0x17642b64e698b5a 0x8dc11c838c9cd7 0x39be0bf858e9cdb) (w 0xdba738c6550df1 0x36bc3e74e73869e 0x15ec01e857c9b5f 0x340e68181b09ceb))))) (q (q (q (q (w 0x2b8a73bca510ad5 0x4bc0d84ae38132 0x6d404089409cf3 0x108273ec3b71cf7) (w 0x10a47374e7f8812 0x62c7124e818856 0x3a162de8a3c9d07 0x3a1e2a185ad0c8d)) (q (w 0x3a260b084550b05 0x192a745c17711e9 0x11fc3424e8d8a92 0x97c1c34e8f8d86) (w 0x1ae43934e91876a 0x3a561f6841c9d27 0x1cb274bc0c703e1 0x3a6e35f8e998c4a))) (q (q (w 0x9aa74ec13d06dd 0x1b0c3464e9f85fe 0x10b42148d369d43 0x3a96229857e9d47) (w 0x23d265fc69b197d 0xeec3814ea79b5a 0x167428a859e9d53 0x3ab62d4859c9d57)) (q (w 0x3abe2be84ef0afd 0x26426decdbd0af9 0x217c3304eb18cc2 0x12245024eb38f9a) (w 0x3ab63148eac9d6b 0xfb444cc8990839 0x3ae61a784091d6f 0x128a75dc33d0841)))) (q (q (q (w 0x5fc73e4ebd9012 0x16bc2e289891302 0x3afe2fb85829cfb 0x23d2760c7330df9) (w 0x1842ce4ec397a2 0x122c2d04ec58b36 0x91412f8eb09d8f 0x3b262048ac49d63)) (q (w 0x102410f87910fb5 0x3b0210fc1771b5a 0x11843364ecb8b5e 0x3b3e02f859e9d9b) (w 0x1922768c0811615 0x28fc6b04ed3844e 0x172473e88c69dab 0x3a0441e877f0dfe))) (q (q (w 0x10ac09b856e9cfb 0x37445974ed7884e 0x374621684270856 0x2644724c6b91c91) (w 0x1bfc1dd89411ba2 0x170c2e48985131a 0x374603e81b49323 0x12f276cc5cb1d51)) (q (w 0x1bbc7624edb8a62 0x17ae2f58aba9dbb 0x14de29b844f0969 0x5241af85630239) (w 0x2ac400a4abb8326 0x188c3234ab19452 0x3b862af857c9dbf 0x3b1a771c6b90da5)))))) (q (q (q (q (q (w 0x26c4474ec7832e 0x121429b8ab0911f 0x3a9229bc08f032e 0x1c3c2f74ab18abe) (w 0x144439645ef8c3e 0x120c3454ee58a1e 0x3ba6760899c9dcf 0x2652106c0c30419)) (q (w 0x15847624eeb9d46 0x255c39b8e7c9ddb 0x39bc41a8a511dae 0x16bc4c484290856) (w 0x26142e488c712da 0x39f64ce8ee90b76 0x1c72774c3bb1c0d 0xfb41b64eef87da))) (q (q (w 0x358451f8e809de3 0x23d2779c985118e 0x226c7774ef58c22 0x297e2b18a5e9def) (w 0x3bca77cc5b3159d 0x26244b685cb0b7e 0x3baa779cacf1df2 0x358441389911566)) (q (w 0x2b3c39885c3130a 0x1bfc1dc895712da 0x30cc4a049918e62 0x3f24c8c7311322) (w 0x3a9a775c5410186 0x1cc45578957069e 0x231c740883d0fba 0x1dfc73d896d1322)))) (q (q (q (w 0x25b4740817f107a 0x3bcc4c08991118e 0x4dc62f8ed69cf7 0x3a8c724899498bf) (w 0x46b088271566 0x39f44c6896d1cf6 0x317a73ec991118e 0x261473e89571d16)) (q (w 0x20473d898916a2 0x26444638ef31302 0x262262fc73112da 0x6da73dce7b1b76) (w 0x3584418877f026e 0x26444638e7b130a 0x3a063988aae9cfb 0x317c4a08e7d12ae))) (q (q (w 0xedc75882c89cfb 0x20b442f842d084e 0x22b41a480671ac2 0x9c4761442d80fa) (w 0x255c53d82450586 0x1f44568349085a 0x1f743a98e7d00ce 0x39ec4c28d611062)) (q (w 0x26444638c5f1282 0x10b64b68ef31302 0x3592456c5310db5 0x267248bc999122e) (w 0x914338442d885a 0x264635f86da92db 0x18c24ccc08f03a1 0x124c2cd4a7b8c22))))) (q (q (q (q (w 0x5742d58a8498bf 0x358620083a6950b 0x28626b2c5610b39 0x3a7c3344e7b8d72) (w 0x3a2e3798e7d8cda 0x267274fc5430979 0x162a751c42d0766 0xa3c1624ea79dea)) (q (w 0x2ac60a58ab09d63 0x2672761c08f03ad 0x3862751cea30e06 0x10a47534e19832a) (w 0x26244c28ed50856 0x17242db85c3131a 0x1c02751cea3133a 0xcf41574ea78b86))) (q (q (w 0x3b5e14783a29dab 0x3882779c15d0705 0x303a77ac05700b2 0xcbc20d4efb8766) (w 0x5241c14efd8802 0x188c3934eff84be 0x3c0e3cf82849e03 0x3c162b281ef0239)) (q (w 0x2c92783c3a90701 0x19b2784c3a904be 0x14cc2eb45778aee 0xe422ebc7350992) (w 0x123c68f4f0b9442 0x82a68fc5a10b3a 0x1f42786c5fb0186 0x378c1c884030202)))) (q (q (q (w 0x16424a4f0f871a 0x3c4625984bd0a2e 0x15e601e857908cd 0x333c23782a30945) (w 0x3c4e2dd86fc8547 0x19d433d83130501 0x4ac09f87488503 0x5fc510838e9e2b)) (q (w 0xdba78bca071412 0x15846fb4885910a 0x6642d885a09bef 0x29a62fb8a689e33) (w 0x1e5c0c68d4b04a5 0x352e3db87b30e8a 0xfd41b682f10e39 0xff2178ca0f1526))) (q (q (w 0x11e216ec2d505ba 0x2f4447543fd89fa 0x8e47784f1b9412 0x2cd44fa4ef1846a) (w 0x3c76511818b0fb6 0x316278fca931de1 0x153c6244c598e6e 0x3c861f98b1c9893)) (q (w 0x27fa424c8490361 0xb22791c08108de 0xcf46e94f258062 0x81407b4dd380f6) (w 0x8dc39d420581f6 0x35d449c4235846a 0x2e762d38b9c8e77 0x198278cc6231e31)))))))) (q (q (q (q (q (q (q (w 0x5644c94f27887a 0xa5463f4f298752 0x152411580fa98ff 0x3cb632a8d929e57) (w 0xe0a797c07b036d 0x5fc1c84f318dee 0x3cd614f83be9e67 0x3cde2ad85a71d49)) (q (w 0x23ae736840911d5 0x381a79cc51d0c69 0x18243964e078772 0x19dc31884010d66) (w 0x28245598a571cda 0x2046bc87a30f56 0x2b3c37d85b3123a 0x1cec489823b046e))) (q (q (w 0x3b2c49483b71216 0x24c26bcc3b9117a 0x24a40008d791c92 0xee448588bd1d96) (w 0x11826bcc585076e 0x35e45934e4989e2 0x39b655986769af3 0x8ec11c854f0f75)) (q (w 0x1c9c35c89308477 0x1824737870708de 0x27d448e854f0476 0x1bf478985c51242) (w 0x1f6c59a87d50e66 0xee445e817f0722 0x244c6308d79124a 0x8ee11c82370e76)))) (q (q (q (w 0x3cca3ddc3b91d4d 0x38c2498c239046e 0x6d431b843700ce 0x1df452b84690ad6) (w 0x1f543ed8b5514a2 0x8e411b817f1262 0x3cee2e58ace9c63 0x16fc490854f1c61)) (q (w 0x244c79d88bd159e 0x24a46bc89250e76 0xee4593423b8476 0x204740890a9253) (w 0x24c43ed877d036a 0x247449488bd02fe 0x244c6bc89250476 0x18da11dc9390e76))) (q (q (w 0x2bfc35b473b8a52 0x1a1c28b84909263 0x8ec78f890e95ff 0x8ec778890e9af3) (w 0x3bc622985809c63 0x2472456c6bf1159 0x24e43d2823515e2 0xec448589211af2)) (q (w 0x3ccc48942359272 0x1f5411c8237046a 0x170c56742359af2 0x22f449089390473) (w 0x8d649c8b27046a 0x1f5278fc6b91c05 0xe7a475c8eb1af2 0x30dc49c4d7986c2))))) (q (q (q (q (w 0x24e2475c8eb1226 0x3182475c8eb0e62 0x2ab42b64c378762 0x4dc799c54f0f9e) (w 0x22f4718823b121e 0x3cf63998c409c63 0x8d611a88eb1c61 0x3a7a475c5c714f1)) (q (w 0x171c6124a798b8e 0x38c62e586fc984b 0x21b261ac11f1869 0x143c3274f3f8ea6) (w 0x244c78d87c69e83 0x1bfc45e83b11746 0x243c11b87311dd2 0x8de11a89250476))) (q (q (w 0x22f448e813716dd 0x8d449285b70b66 0x1df437e823b121e 0x8de11b890b0f9e) (w 0x22f4485c5b70df9 0x8d449282371746 0x8de398823b121e 0x249411b8dbb1241)) (q (w 0x64c52f4235846a 0x8ac2a4864c846f 0x22f60338b0a8477 0x231a11ac2351271) (w 0x13bc2bc48c79d46 0x243e1d68c088af3 0x8da489c5c11561 0x16e444442378b6a)))) (q (q (q (w 0x24761d489929113 0x266a440c5c71101 0x156c75649218e6a 0x223e2e3888e924b) (w 0x3bfa49cc2291e19 0xee46074993876a 0x14de2da85369337 0x103a269c4d30bad)) (q (w 0x4ec059440f8b4e 0x2b400480ae8167 0x2be1af8992815b 0x2a3a2ebc55f1b55) (w 0x22da4c9c4b9007a 0x267a52fc9530146 0x2cba547c9530122 0x4b46a24ab18ca6))) (q (q (w 0x2c444654ba3846a 0x360c3e84b1198e6 0xdb418583c50202 0x2cac1c882a906e2) (w 0xd3c3ee87ad0ea6 0xdb23e8c23504f2 0x1d4c3e882a905d6 0x1f4613c834f0f5a)) (q (w 0xc3c18b8d130551 0x1d1218bcd0f04f2 0xe440158d830202 0x27e450483710cc2) (w 0xd3c3d287a31526 0x9343298389085a 0xdc2604c23504f2 0xd3c3a987d10042)))))) (q (q (q (q (q (w 0x1baa3e8c389085a 0x1d1422387090aa6 0x25bc012849b09c2 0x1f4443186610cbe) (w 0x302415582a90092 0xe2421687b70fe2 0x194c13c867b1a7a 0x1a44126834f062e)) (q (w 0x1baa18bc2351a1e 0x1baa2acc70d0ab2 0x1f14385844719fe 0x111e11a84e11026) (w 0x1bac39c855119f9 0xc5c223870d0ab2 0x197c24d84e105de 0x10b43e888630cc2))) (q (q (w 0x343c3488d3d0712 0x19ec15580490552 0x111e11a865304f2 0xaaa24dcb290ad5) (w 0x11222acc27b00da 0x1cd47464449846a 0x1c361d886fe8dd7 0x333a3e2c3470db9)) (q (w 0xa8c33047d198f2 0x20b4559880910be 0x194c2a78b5f104e 0x1fc61d687008547) (w 0x25be5048a071e15 0x11bc2ab81730b1d 0x33f675983709813 0x192432585430ba1)))) (q (q (q (w 0x7fe0ff89f49a27 0x1ba45c44d458362 0x245c3e04b898dc6 0x19d23e0c235067e) (w 0x6ca48bc65308de 0x275c6d34d8382fe 0x150c2dc864693af 0x188c2d8823a9b4f)) (q (w 0x382e1da8e0a9b57 0x5aa746c1730b19 0x2c4a751c0110012 0x27d42c5817308ea) (w 0x210430c4b13846a 0x11bc2c746198f5e 0x333c6ed83909083 0x2de60b28b789d5b))) (q (q (w 0x2de42c084ab0af9 0x3ace2b085a28957 0xe42224c4490ad5 0x502774c18506ae) (w 0x50611a87390ed2 0x74a12ac2e904a9 0x192277fc1930292 0x188c2d14f0b9e82)) (q (w 0x14f42fd864a9e1b 0x3c1e1ad8f069e37 0x16827a0c3f10e31 0x31a27a1c05500b2) (w 0x18542c64c698906 0x200423c4f4582f2 0x3d2637985809e8f 0x31727a5c1790369))))) (q (q (q (q (w 0x8d46574c5d846a 0x342e11a8d0a995f 0x1a39cc2350e71 0x8d439e4007846a) (w 0x33fe11a8cfe8e7b 0x1f2a3a4c2350e91 0x8d43a247cb846a 0x1ede11a87b68e8b)) (q (w 0x1eca3dcc2350f71 0x8d43a147b3846a 0x1d5611a87548e87 0x262a169c23505a5) (w 0x8d46c3498b846a 0x1dc611a87709b0f 0x37323c4c2350f11 0x8d46a74dcd846a))) (q (q (w 0x1dae11a876a9a9f 0x34326cdc2351b35 0x8d46f44d0d846a 0x345e11a8d169bd3) (w 0x2212787c2351e1d 0x8d478a4885846a 0x8d611a8d4a9e2b 0x1b726a5c5e10c55)) (q (w 0x271a7a6c32f0a3a 0x233a7a7c8db0b56 0x3d3e7a785a90b86 0x3d46046828d058d) (w 0x3d4e4d785b71199 0x3d560a38153133d 0x3d5e3a287a10505 0x1e227acc7450f6d)))) (q (q (q (w 0x3d4a19dcd670676 0x28541d14f539e9e 0x26fc12689489eb7 0x3d7e373867e9ebb) (w 0x1b5a7b0cf15098d 0x1d6217ac2ff05ea 0x2160428f638e72 0x94e12987450f31)) (q (w 0x1f2c3db878103d1 0x5fc6a241e98e8a 0x3d9e3a484c69ecb 0x107421184031b99) (w 0x147c235849e9ed3 0xe4437386769ed7 0x16727b6c7dd1566 0xdc27b7c5630336))) (q (q (w 0xcc1604f71849a 0x1b8c3a84f73858e 0xeac65e4c4b9896 0x65c7a181d09eeb) (w 0x307e0cc8c1e9eef 0xdb41b7802904a5 0x3de6133867084a7 0x2dfa7bdc1791a89)) (q (w 0x16d456a4f7d8752 0x3dfe080814095ab 0x3e06307860b1025 0xe944a182871679) (w 0x2a4c09e8bfa967b 0xeac5544bfb941e 0x20ac3974f8382b2 0x1024764838e9f0b))))))) (q (q (q (q (q (q (w 0x3a761f58e9c9f0f 0x160a7c4c4391ecd 0x3e2e22a815b0b82 0x3e3637686f507b5) (w 0xe3a64bc271192d 0x2cba7c7c34f02fe 0x9341574f918dce 0x204c3ef84789f27)) (q (w 0x1f7e0cc83a288f3 0x284a7cac2791655 0x391c1d04a1384f2 0x10f41514e47873e) (w 0x3d1e3a48f468547 0x1a341d384691781 0xe443748e6e9783 0x3e660a981ce9f2f))) (q (q (w 0x32027cdc1850b19 0xf741c24c8180be 0x3e7e0cc81d69f3b 0x39ba7d0c5f90c95) (w 0x2adc2ce4d2d9a5a 0x1a6434e8f00956f 0x1fb452b8bc69e03 0x25a420083ed0836)) (q (w 0x1a7455787290e4e 0x2784398832f0d32 0x236409b8f7a9f47 0x10541d887050b92) (w 0x25a430489c5120e 0x1ca43938f011372 0x273c3998f13155e 0xb7c34c869d1f46)))) (q (q (q (w 0xffa171c9e105c6 0x10561bf838302aa 0x23661a883531a15 0x1e22483c0810289) (w 0x10f4558496987e2 0x27161978a889373 0x1a642a487350da5 0x11bc63e4a898d2e)) (q (w 0x3c067b1808298fb 0x326e23b818d1935 0x1004304851d1519 0x1cc439487270da6) (w 0xd2c54489cf13c2 0x1a6434e82db05c6 0xb6e197869705be 0xe3216fc7090e29))) (q (q (w 0x35c41c642e384f2 0x74234ec7dd1566 0x3b3a4e7c59f190e 0x2acc63e4a8980c6) (w 0x18c2494a8d940e 0xda61b4842298fb 0x1b52562cac51f1d 0xb6e34b869905b6)) (q (w 0xb6a34bc15d0701 0x281c42042db8e62 0xa043a287a08d33 0x321e2a7856a8503) (w 0x2e6632e8b99093d 0xe326b8c76d0845 0x2f3c7a54ecf869a 0x2d8c5af4f638842))))) (q (q (q (q (w 0xdb27bdc71516c7 0x2b941574fa3849a 0x124a7d2c42315cb 0x10f42b74fa780ba) (w 0x3eae0b881b09f53 0x37f63308dfd0cb9 0xe327d6c35106d9 0xac6cd4faf86aa)) (q (w 0x3ec630586309b37 0x1f82727c6a31c9d 0x1d0c4374fb3887a 0x3ed6685867a90df) (w 0x108a7dbc7451b99 0xcdc1574fb99b9a 0x11143304fbb8492 0x149431b4fbd849e))) (q (q (w 0x1bc39e87be9f7f 0x27827e0c33f00ee 0x1d43a242db85b6 0x3f0e04084a693c3) (w 0x3f163d982770f95 0x3f1e0b9817d0e91 0x127a7e4c2790725 0x11c7cb4fcb8876)) (q (w 0x1d227cbc17f0092 0x5845fe4fcd809e 0x19de36f867697fb 0x22927ccc0991f31) (w 0x3f3e308818b1442 0x1f2a7e8c4070841 0x9fc64d4fd3831a 0x34d429187889937)))) (q (q (q (w 0x293e21e8a4e9fab 0x4fc3e54fd796be 0x3f6e221856a9fb3 0x1a5416883591105) (w 0x2c4c23a8d8885a3 0x1c3e582d11026 0x1e5598a070a9e 0x12e425b85430b9d)) (q (w 0x5f403681b485a3 0x2c4e0bc88ee86b3 0xa126c4c6a30e2d 0x3f7615582af0612) (w 0xab27efc70b0e2d 0x106a12ac2ab04aa 0x1a545f64fe18622 0xfac1ba4fe38d1e))) (q (q (w 0x23c27f3c24d1fcb 0x11ac2634fe982f2 0x36261f88d889fd7 0x12ca689c7351a25) (w 0x373420c4fed8a86 0x3fc61d583a29fdf 0x3d9a7efc3e31fbd 0x1e227f9c43f08d6)) (q (w 0x1eca7fac47504ea 0xa5c3444f039e06 0x36960108da49fef 0x220a7fcc35b1fe1) (w 0x3f72349c6950d26 0xccc3d94fdd8f3a 0x91c1f483748667 0x3ff62e38fec9ff7)))))) (q (q (q (q (q (w 0x23aa7ffc6b919ad 0xce41995001844e 0xc2478082aa8667 0x231c3e587b30666) (w 0xce61f28fac8667 0xf96202840b0f65 0x231c68583330551 0x342e37187148667)) (q (w 0x3c0621c84711fe5 0x131c2c781891e29 0x4ac2a784391e02 0x3fce2e38e669f5b) (w 0x1a9a801c6b90e51 0x1a1a802c71d09c2 0x402632a90078d72 0x402e23880710945))) (q (q (w 0x348a806c2790cf9 0x40244b24d23830a 0xb6c172500f92c6 0x2afe16d8abe85cb) (w 0x2e325b6c2db16d9 0xb6c2f34b8d85b6 0x2a4616d8a908bcf 0x332a415c2db1055)) (q (w 0xb6c4a14ccb85b6 0x33b616d8cec9287 0x52007c2db001d 0xb6c00c401585b6) (w 0x24ae16d892a8033 0x3482231c2db08c5 0xb6c3fd4d2185b6 0x394e16d8e528ff7)))) (q (q (q (w 0x3e1229bc2db0a6d 0xb6c59e4f8585b6 0x1c2c1aa888285b7 0x2cf600788449107) (w 0x404646381891efd 0x2062809c4070f6d 0x1c9a80ac00f0032 0x29445af50178dda)) (q (w 0x406e51f8840a033 0x38ba80ec0a51d3d 0x1b046564e2f84be 0x40860338bb4a03f) (w 0x2cf600c80151679 0x96c811c6ab0cd5 0x90411e8382a04b 0x96c3558670a04f))) (q (q (w 0x32a41ee8846a053 0x34741c24847870e 0x19b433886f50d3e 0x118404c82c89a3b) (w 0x3c00c87fea057 0x10605d8040a05b 0xdb2094c1290e91 0x3f342c7502f8dc6)) (q (w 0x10240c58ceb1a46 0x106a30cc619098e 0xdb41298fcd85d2 0xf7c1f487b6a063) (w 0x40ce1f988dc87bf 0x2582612c2271849 0x1c6281ac8d1026e 0x294536502fa05e))))) (q (q (q (q (w 0x11c42c750378b8e 0x185c30a8618a073 0x40762e3901c8c33 0x230a81dc6530cc1) (w 0x40f65b088b9027a 0x37d281fc18d2071 0x37d61fd8b8d1056 0xa347f850419e0e)) (q (w 0x2942e381d49fe3 0x411603481b4a087 0xb92823c1790361 0x39e2824c341068a) (w 0x62481c4e7982f2 0x3df612f8f7ca073 0xb6a825c5170e4d 0x5442242db9056))) (q (q (w 0x8fc1d18914a09b 0x57c411504f8482 0x177a828c8b9029a 0x15415f45df8e12) (w 0x41561748422a0a7 0x4052816c0152059 0xd6c76b5015802a 0x4166122866ca0af)) (q (w 0x348c188c3110505 0x171c4cc4ee99dd2 0x3e2621f8f889333 0x416e09281350e91) (w 0x3f6a82ec2910589 0x14cc3254fdb94a2 0x30960aa8c24a0bf 0xd6c46450618346)))) (q (q (q (w 0x24445c0893a9193 0x2bfc3445063847a 0x23a409888da95ff 0x41061ad9040a0cb) (w 0x25aa525ca4b1081 0xbdc4154c37986e 0x2422833c39f057e 0x3ca444f50698c22)) (q (w 0x41ae5d082da9e53 0x4194836c89f1995 0x47c1ad8ba1123a 0x1be408c8432923b) (w 0xe7c147906f8cae 0x24dc665882b121e 0x24745c08ba104ba 0x47c1ad8f092082))) (q (q (w 0x41c6593896a923b 0x247608f9063123a 0x20ac5c6825706fd 0x267c146839f0826) (w 0xd6c820814d02be 0x3ca483550739276 0x267a794c93b06b6 0x5640a4889f1fe2)) (q (w 0x1a794c35b1e52 0x774272801f08ee 0x7e40fe858f0e3a 0x18543c58a071136) (w 0x31c44188827155a 0x1e2a7856d176a 0xe244ee86531212 0x5b478489d9133a)))))))))) (q (q (q (q (q (q (w 0x95c81090669fe3 0x3fc4147839f1056 0x24ec1ad854f02da 0x24ec1ad906b07ba) (w 0x5a2783c8e91e0e 0x16142b4810d18ca 0x2ab436f8a649fe3 0x153c1ee856d000e)) (q (w 0x24241bf8179133a 0xb6c82b825713ba 0x3ca446d8f071fe2 0xe2449d907311d2) (w 0x37d2003c35b123a 0xd6c0aa8e0b20c6 0xc7482981a086ff 0xd6c5c68287073e))) (q (q (w 0x37d6328868894cb 0x2992783d0632081 0x243a532c14d06fa 0x2ea412b81a11056) (w 0x31440a6858514ca 0x95c6654a658b0a 0x8fc5c68c519752 0x3c1c5328cbd0746)) (q (w 0xdfe003835b06fe 0xa1c1478a7320dd 0xd6c1c08f091192 0xb1a464cb8104ba) (w 0xa3402a83cb1522 0x2e041c088c9121e 0x419a464c35b20c6 0x6841be835b0376)))) (q (q (q (w 0x95c41541bb821a 0xd6c1cf81bb1752 0x3b6464188108377 0x29962b481691036) (w 0x5b4532815918c9 0x23240dd828f021a 0x1614003837f123a 0x240ca81688377)) (q (w 0xffc2934169821a 0x5a40dd82d705c2 0xdfc00385691192 0xb2425885cc82d3) (w 0x6ee63086710e06 0x195c37c871f169d 0x15a40a481130376 0x367a0ddc35b0b0a))) (q (q (w 0x275c5c488270e0e 0x206c2b6866f0df2 0x135426584cf085e 0x8fc2a78997086a) (w 0x6ec79283a3051a 0xf2c17282f70606 0x30c482b83dd06fa 0x1d0465e83a3047e)) (q (w 0xe8c11f8c5106b6 0x2474003837f02d2 0x31844b0400786b6 0x184461b896082d3) (w 0x24740b68c7111e2 0x18440b441bb800e 0x5a6478896b18e2 0x260c70a8c2312c1))))) (q (q (q (q (w 0x5a40bc88c31db2 0x5a6478896b0a9e 0x5a450a87230e19 0x25ac48e83a3074a) (w 0x323a0b4c1bb000e 0x2d921bec9630fa2 0x2acc33d86df0ca2 0xdf412d856d104e)) (q (w 0x25942a7895b1306 0x213453d88f086fb 0x31dc4b0856d14a2 0x9c414782db06fa) (w 0x24742a781bb02d2 0x1e003896b1222 0x25aa0b4c7310e19 0x1c0ddc3b10752))) (q (q (w 0xdf635e8686800f 0x14cc1bfc5f31119 0xea632686491e36 0xe1c162814d151d) (w 0xea2258c9f3053e 0xd045b643a98e6a 0x19643e8c7350d82 0x24ec5c683fb1193)) (q (w 0xac42cc868a923b 0x1ae43ab8b6d1d26 0x196449d87351192 0x5b41228c4913ba) (w 0x24741c38257135a 0x68e2c281a302aa 0x344c78d84d306fd 0x41840d142b18e6a)))) (q (q (q (w 0x382a0d1c0070b0a 0x2344cf835f123a 0x55411381cf0132 0x15bc09a86188b33) (w 0x29446bf8a09140e 0x28747a587770eea 0x5fc21e854f00fa 0x187c2fd888c9193)) (q (w 0xea4327891d8c4a 0xea611487350a92 0x15bc4cbcbb3142d 0xea445b49d78a9e) (w 0xea62e889091192 0x15a44d6859911b6 0x18622ccc62d0b0a 0x28245038f171afe))) (q (q (w 0x21243f287e7026a 0x10240bf854f13c6 0x34418c87ea8c33 0xcbc3598d3504fa) (w 0x1a8472c86d30f12 0xc662a184090d3e 0x2a3c031843705a1 0x47c0a6829d13ae)) (q (w 0x16142b483870962 0x27cc46d897f053e 0x9fc03987ca85a3 0x33ac6918f4b0f66) (w 0x1fbc3ee877f1a6a 0xb44122865f10c6 0x10b44ee86530632 0x309446d897f0812)))))) (q (q (q (q (w 0x3a4c5a6875680e7 0x8a445b80730d72 0x182430b86150562 0x24ec32c85850ad2) (w 0x1ce2a18735184a 0x10847a58deb19d5 0x20f43f287750fba 0x10240bf89f51e2e)) (q (w 0x1cc16a87d08563 0x236c32c897f0562 0xf741f183f1184a 0x309446d89090c32) (w 0x10b431681a30b32 0x39ba039c00712fe 0x389448441a39ca2 0xb4674189088563))) (q (q (w 0x12c64bf83198a9e 0x1c039859993a2 0x1f464cb856c80e7 0x23262a7906511b6) (w 0x1cd4197898713b9 0x1f9c41a841f1082 0x10f461c87f50d3e 0x1fd461449878a9e)) (q (w 0x4074536843708d2 0x26b451c80a50a9e 0x24240c58409130e 0x18b447483f31192) (w 0x1ce039800712fe 0x1cc4e880070961 0x261e2a4864e80e7 0x236c4cbd0651789)))) (q (w 0x153c80d8b5e93e7 0x13c41a0902a94cb 0x32a47178b8d0cd6 0x97c6128155070e) (w 0x14db 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,824251646380515380),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(23,515044718053547161499015979150),(32,59243416400319521383055493),(40,124824173590529663033212935),(57,5030493198350200099576056858189876),(66,178283314408939000453610389508),(86,900812294652559497),(87,1031423831812808851),(89,30528513261090074024615941),(107,140754200207561),(132,130857119236286),(133,124824616366432827151122451),(135,102265387180181),(148,123615801299341883471872004),(160,163423802254450952530827460612),(162,279249567927812104),(180,16711606441),(199,136353469243408),(209,255045269985471697525504524313),(210,1616832403098599432),(211,963869838073323654),(221,101717107875892),(241,7969961829224622252167),(242,10404368998033204142103),(244,214020291254243630300654520572190951052600703864324100),(248,66498963579883003948712076),(255,1265563178176782358),(258,62870636581021727692275848),(262,66498484090639526938230929),(269,10551758312384208519190),(271,3468235611326772363289),(272,1513259508011958288),(282,28317776298909169624835092882556359134184931999748),(283,1040449724912705683),(284,16711852185),(285,9445746397715736240273),(296,10773132750418941878276),(297,51177306242105847302383458256748167174),(298,732948758531360015135107252228),(309,810742502202318980),(310,1026915284316102788),(311,1026919682631049348),(320,59485042142221567771490256506192969732),(321,10847144907794660253702),(322,10847144912193109417990),(332,819750800968704134),(333,1035923583082487942),(334,1035927981531652230),(337,3800484190580992712745),(344,1116946039740973078),(358,15053002578593220976646),(360,1116946039740973111),(361,1806001728584532012),(365,6789226072426266509462),(366,12685050031),(367,25502253147),(369,11437445230550093021225),(370,102266259734690),(376,229251731570733),(378,130855843766437),(390,12101501001654058819601),(391,1612345298225864751),(392,10847144917140509089798),(395,886396201694690895436865437737),(396,1116946039740997687),(409,3300654586221377625692393813007578311145078788),(412,169328750534692),(413,17614096561584327188257083268694155310),(428,1261055727171215367),(436,1441181021038223381),(437,18135842874291025357209612),(446,127008761045158),(447,9150598491985956929693),(453,1126021966526472382),(458,255041945254946268964603609110),(468,12455149249147132461477976570346752955824372904155682896797721),(484,130870721258093759498174490),(486,103915929829531),(488,1121527164602957921),(491,124258908332187),(492,270246217769074719),(495,1819512527668027438),(498,1783483730783207455),(499,25501851677),(510,12027736547755672788998),(519,1117010919383703687),(522,56221839829148782371831961),(530,80273342496835),(534,1491011),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(547,59488956659663841706005026728650768388),(548,56494218272293882227500336080090087428),(549,11953940565911115702276),(560,954875284611965060),(561,564566552341255224669725327508),(562,1026937276696404100),(563,1026937276964839556),(572,2150187984958800258232302042628102),(573,12027736550504854511622),(584,963883583378350214),(585,1035941177416278150),(586,1035945575865442438),(589,3136315831685432770568),(592,12101951365465422479368),(597,544758000333999643855835906182),(600,1116992769656283221),(610,193520556679185),(611,15053020595190753755202),(613,923326993851793540),(615,932334193106534532),(617,15302664399),(618,986377388634980484),(619,119860593524899),(625,10478097448975510773780),(640,1612345298024800335),(645,124825649582289029129879566),(659,103366442524835),(667,8449622213886123122823),(684,10920936384940078211079),(691,981902380739747986),(699,8449626718586067517589),(700,125359158239381),(716,1117015865104719957),(747,8412688192242479177875),(749,175925082054687),(751,1878052727767580698),(755,1153052361793077452),(757,9445746396066468855963),(759,1013430877135978650),(768,123160135106716),(771,1153058408100339896),(780,17614319705230888950301656281346465817),(811,15436906723),(817,999917328869679127),(819,8781681617762845589669),(827,1612356293946564646),(828,247718872306884616),(832,833265998501306502),(841,227056332455986),(843,7859159753297432559769),(844,15237474523479968129046),(845,972891882211819653),(846,130881457447797740938911782),(851,1639370194458083372),(856,130307430383788),(859,201218077605934),(885,1013431976714305681),(902,140754199961769),(924,1751936540138848260),(925,193520556646417),(926,1769950938648330244),(927,29058646076),(928,1121500773102297238),(929,1751958533056086060),(930,1823994134176776196),(931,999917329072046230),(932,1842008532686258180),(933,7748447747163028619411),(934,229252201357332),(935,46733271146516),(936,46732801359901),(937,3547445),(938,1769972931565568044),(939,138000387637410),(942,3318029),(943,24483625863555102978187268),(944,7895593803354762059784),(945,3318031),(947,14352044320389790793794),(949,207993875794555023565875363844),(950,21542740062),(951,436893149219569672),(952,212945636025492529259076435972),(953,3514653),(956,3449113),(958,3514649),(959,3547417),(961,3318043),(962,3416349),(964,262470492037476332793191841836),(965,3547421),(966,3383583),(968,3514655),(969,3547423),(971,3252517),(973,3350821),(975,3252519),(979,29319144566484843733590024),(980,163279154626568),(982,3547433),(983,14499618272979467206722),(984,14794766178158820032578),(985,1783483730447679532),(986,14942340130748496445506),(987,1819512527466643500),(988,1842030525603495980),(989,1153058408100176025),(992,1176501089039917271056484411686916),(994,1153051260938985617),(996,34088551882790),(997,1787965337157812228),(1000,3210116319877456404500),(1001,8187789341),(1003,3449143),(1006,3547447),(1007,7932928714643804045465),(1008,186923084324932),(1009,80273342496875),(1015,3547457),(1016,1153058408301519029),(1018,15385413319317783224388),(1019,3318097),(1021,65894390187793823386845316),(1022,12987985061900918005828),(1023,756685010740740136),(1027,3449161),(1028,3481929),(1029,3514697),(1031,1026900988382969956),(1032,900800198816596040),(1033,14610298737421724516418),(1034,954843394345042004),(1035,963850593599782998),(1036,819735405523927094),(1037,1035908187637710950),(1040,8191327264457543311495),(1041,684627416702812184),(1044,31133049971391630768594973),(1045,105015642783906),(1047,228700096462856),(1049,3726665689088762912790),(1051,3449175),(1053,77379554481080115515695264),(1055,1008886589873487968),(1056,12618036865013211799574),(1058,810728206269186100),(1059,114856402354982224754147476),(1060,279256163923705876),(1065,53331683147824),(1066,3209981195945246973981),(1069,1878060425020088388),(1070,3449189),(1071,3481957),(1074,954848893111279751),(1076,3481959),(1079,1643872141999194156),(1085,15385039458423552778281),(1088,1040455222470844551),(1089,1860040527677186103),(1090,51177427936563469212387987540404125700),(1091,8449581680390435315848),(1092,1031448024021803144),(1093,103915594285212),(1094,136354073264332),(1095,1031448023216103557),(1097,2213848007114865426452),(1098,7268841412844082880644),(1100,279256165937201174),(1103,1116993323170717828),(1106,1396163716932059167),(1110,140751381536944),(1111,1950092727203282966),(1118,5054844777042687893574),(1123,548888),(1124,9150287705670530277431),(1132,2150190453584401461496005454520324),(1135,12080873533),(1136,100066027610166),(1139,126454307012669),(1141,9445746396615218036889),(1147,80273342496798),(1155,2693503884329522348057),(1157,140754200223897),(1159,1121500773102297223),(1161,1031441426146336915),(1163,13208364209366677250121),(1164,8449437547607555801236),(1165,1153052361860325581),(1166,1117016417613095069),(1168,123709823844559),(1170,1121514519011123350),(1172,16711590041),(1173,123710025072775),(1174,553976843054014486),(1176,33551602609416438540681262),(1179,1130504673687732372),(1180,8301958157414907936913),(1185,6789226075725002719382),(1196,7859069664260307075112),(1204,262470492037476332793393266734),(1206,129757741613093),(1207,15237433991081509568534),(1217,8486403092793753395252),(1219,9445746396616224669841),(1221,983027757818548728225922727940),(1223,1396163716932083743),(1224,140751448694960),(1225,68916741666347340694462600),(1227,74959156884851884319514646),(1228,68009493665100585403318407),(1229,136903493329049),(1231,136349240836228),(1244,107598198429891477224464425),(1250,21476401329),(1255,38219686411668413205998678092641648788),(1259,3210116312180875010068),(1264,122406174390860263425384454),(1265,175925887426591),(1266,12618036868861838114889),(1267,12618036870511105556559),(1268,1950085029682266120),(1269,2892057),(1270,18858385502),(1271,828761848849604741),(1272,855785096552554646),(1273,9150287705670396035094),(1274,1540282755446382614),(1275,1711554782625964100),(1276,3416421),(1277,1265563178176659478),(1278,3468379737509561810952),(1279,3579060201952221798408),(1280,436896997308620825),(1281,11363577188362450542617),(1282,972895731106570438),(1283,3383639),(1284,3383607),(1285,2287643984011888607252),(1286,3136225745947647483926),(1287,3416445),(1288,59380138115132),(1289,93695551328666361425813529),(1290,130857387319462),(1291,1261055728110739476),(1292,140753462083795),(1293,1265563178176757782),(1294,28412966863747914364272657),(1295,1116976829422428209),(1296,1540282755446104086),(1297,11437373172956055117855),(1298,186922815889428),(1299,12617964806318856790047),(1300,1013428127551529110),(1301,7969952822025367224453),(1302,7969952822025367494789),(1303,1387137825643929625),(1304,1387154318519672857),(1305,1612349146651205702),(1306,977380080823631924),(1307,119302649348120),(1308,119307280056392),(1309,119303454654488),(1310,8117540287063797440665),(1311,2810197),(1312,187470893776944),(1313,262472003637517751443241058334),(1314,436900846740586518),(1315,101715093651496),(1316,3449141),(1317,13245226163519336554518),(1318,2548021),(1319,13134536690778379984932),(1320,3416405),(1321,436900846606368788),(1322,1040455773166575782),(1323,3514721),(1324,2892097),(1325,279256165802983460),(1326,228704928907344),(1327,1117003217700716560),(1328,14757679017633627095070),(1329,25692699239116720285319180),(1330,3800484190580992712726),(1331,1540282755446382662),(1332,8302007727800893153481),(1333,8191327264457543041159),(1334,4645228936333768604846548684349593),(1335,7859263343234412232836),(1336,2287666510257906286612),(1338,8117540287063462060180),(1339,1860020734655873062),(1340,1013420430231543944),(1341,193520556761119),(1342,6198795141428650868776),(1343,131404123177122),(1344,959370087072440467),(1345,7933005284632488460420),(1346,990910129817165977),(1347,109963377180735),(1348,972895731106242695),(1349,23689936944),(1350,15237474527328594370598),(1351,9150490364358582894632),(1352,105015844151461),(1353,3416373),(1354,3579091736498750930966),(1355,2793781),(1356,25692699239112873404039188),(1357,119310501748822),(1358,119307279974472),(1359,1535786853340037188),(1360,114851937815019989032730644),(1361,30528992889958886600376340),(1362,436895898468384788),(1363,7969952819276588228755),(1364,8449437547608159715461),(1365,15643221817860978671645),(1366,3514709),(1367,140754199945385),(1368,13134545706772720951337),(1369,3383655),(1370,2941285),(1371,67103352950426848959185046),(1372,1607841698397339686),(1373,968373436022988947),(1374,1153052360450875589),(1375,77379554463061318557016224),(1376,9224371956933029240979),(1377,1153052358303129765),(1378,3210012724991399206937),(1379,1860016886029533206),(1380,20737638460),(1381,3121509),(1382,549472143445098516),(1383,2040024),(1384,1017935026519163058),(1385,7969952819276588228756),(1386,64987179116064012466552977),(1387,9187433413538822389784),(1388,1121498015665127448),(1389,27649359932),(1390,30240126844959),(1391,483359),(1392,25568985148),(1393,65288783422205409042309253),(1394,1445681871416754184),(1395,116553870204983),(1396,1031448573777617060),(1397,1017933926403367090),(1398,972890232944361608),(1399,972894631259349128),(1400,16711852233),(1401,1387154318989631508),(1402,93700975464149376611794982),(1403,436900846740488214),(1404,436900846740586566),(1405,684600476050317336),(1406,83567112019992),(1407,8523413693230765883526),(1408,23689936956),(1409,53332622688316),(1410,21475229725),(1411,3579091732649990455304),(1412,176473294143496),(1413,3579091732649990471688),(1414,279256165802983444),(1415,684594975807307799),(1416,900803498021822473),(1417,756652568838610967),(1418,25503309946),(1419,3449129),(1420,208923115077692),(1421,27985395772),(1422,67076719624252),(1423,67076719509564),(1424,1387141674270367780),(1425,1603349094557589540),(1426,828762948898160788),(1427,2039992),(1428,1535771458297954312),(1429,1396149973036736550),(1430,13825794191),(1431,13134536697924198768681),(1432,124259512238227),(1433,1126024165750956215),(1434,3514711),(1435,2810167),(1436,30238650376217),(1437,10920927384338698674214),(1438,981897982156111924),(1439,1121527164602958023),(1440,1531270608053510173),(1441,140753461969005),(1442,34088551882772),(1443,169328347856916),(1444,9445804942310728138925),(1445,67077457559612),(1446,140753461969069),(1447,140754199961781),(1448,140754200223957),(1449,1400671166997774358),(1450,26297162157928486757777430),(1451,125909249663140),(1452,140754200305817),(1453,175925551685661),(1454,12101424440460527869977),(1455,1531279404348096585),(1456,810733700538114069),(1457,1715926989070286921),(1459,1711554781082255380),(1460,436900842579329032),(1461,5704687641),(1462,1153052361792815276),(1463,1261048030589820948),(1464,1261030437330010129),(1465,1017933926738911410),(1466,12101392913613734617113),(1467,8412616116498780954676),(1468,7859209291242790887558),(1469,21476286526),(1470,186926976639044),(1471,846777897297813668),(1472,1121496924677243028),(1473,436893149219553288),(1474,1153058408234655928),(1475,810740297608003609),(1476,46733271130132),(1477,14021128836867009577020),(1478,851279847053607069),(1479,7248248880),(1480,229253879201852),(1481,436893149219569732),(1482,105015575691437),(1483,2531609),(1484,32644723813294625893433412),(1485,7379400237759766667285),(1486,968391031363379333),(1487,7379454324941129851014),(1488,828761849185280148),(1489,14942159953224739758086),(1490,180871340670984),(1491,810678172986318871),(1492,1121499673590669476),(1493,18858098736),(1494,18858385488),(1495,25503424620),(1496,2287643984011888607240),(1497,2793753),(1498,3136315801445440061448),(1499,27917778992),(1500,3481897),(1501,7248150557),(1502,1265559329550417942),(1503,3210116313280386637844),(1504,56829324605287432133439569433671221335),(1505,15975263202941212065817),(1506,382851049981132820),(1507,23624147041),(1508,25502367773),(1509,186930197864530),(1510,1261038134985170951),(1511,2629913),(1512,1396146123605008409),(1513,391859898503315476),(1514,117651435364375),(1515,819702964561322007),(1516,1265540635704983572),(1517,1955580071587468181512),(1518,1261048029516038149),(1519,1396146124611698710),(1520,1031448573777313925),(1521,1540278906014556182),(1522,55009703852667581214433288),(1523,2693494877130267500566),(1524,10331131490581531009032),(1525,27985395820),(1526,208915397443637),(1527,1261037034399662085),(1528,10920927384338228887560),(1529,900767759061950487),(1530,62870636653085369849487502),(1531,819708464871432246),(1532,25501859891),(1533,1878047777884643357),(1534,8449599696438547423365),(1535,972888033719361671),(1536,89464237222577360865640473),(1537,1126024165952250003),(1538,235299515310100),(1539,21542740048),(1540,12618036865012607426579),(1541,136903627571353),(1542,136903627563161),(1543,136903493353625),(1544,136902688047257),(1545,136902688039065),(1546,2941225),(1547,1396146124611698719),(1548,34088417640484),(1549,436896997308620822),(1550,136904298635417),(1551,8191327264458348617881),(1552,235851754315793),(1553,436896998114246687),(1555,175925887311889),(1557,1400667318371532822),(1558,136903694655641),(1559,3579060207452397428767),(1560,7047484998006233858196),(1561,140754199847065),(1562,990910679572062229),(1564,3984951630218375274556),(1565,140754200207513),(1566,26296424243129542303277076),(1567,279253416688271382),(1568,140754200305865),(1569,1771072099553237975048),(1570,123151745278007),(1571,972895731307806868),(1573,47834460495901),(1574,140753461944496),(1575,10920801280799883444249),(1577,1612349146651058246),(1578,15237506057473788264470),(1579,1531271707766267929),(1580,136904298913976),(1581,68010047252095123510665352),(1582,2150128559605231334346751075393563),(1583,569519521424225367597751271558),(1584,16711950520),(1585,127008962560166),(1586,117657945956485),(1587,7969822190145161576581),(1588,8523409192380991725769),(1589,972895730301067411),(1590,1117010917370028164),(1591,8302003222551192674454),(1592,423386199433068564),(1593,900799093062967305),(1594,954810955395702807),(1595,136904298799288),(1596,2941269),(1597,896317493198864519),(1598,1035941177416278183),(1599,1071983720276615343),(1600,7969822193993922060423),(1601,3800421139085892173844),(1602,65288783476258500376731781),(1603,186922815889476),(1604,196264503443464),(1605,10478160494420545478676),(1606,9887797135016103903245),(1608,9445746397715736682656),(1609,9445746394417134690464),(1610,65289410679057909577621637),(1611,1071983720074371111),(1612,136904298922168),(1613,13209409044479287418887),(1614,1013431976379195542),(1615,1035945576267300947),(1616,186926976639058),(1617,7969952822025031950489),(1618,140753462124734),(1619,1022420481855627428),(1620,1022418282630906004),(1621,968391031027835033),(1622,1153052361591693488),(1623,386578382675346380550001040468561434411025),(1624,8302021240249378193558),(1625,1013428677844189334),(1626,255041945254959779763485720598),(1627,1873557925038669862),(1628,140754267127919),(1629,1076461478293684399),(1630,828762948898250902),(1631,68916741666351189388239046),(1632,1013428677844287638),(1633,117659959222405),(1634,1017928977191755954),(1635,636369190424472543453699539080),(1636,238048428654640),(1637,6789226077374270161046),(1638,8301827554674377588872),(1639,13208332683068834390054),(1640,12101528030948740333576),(1641,3136252751050656874504),(1642,125909249663177),(1643,130857387729094),(1644,7969952822021810364549),(1645,8523409190730717003911),(1646,175924612145169),(1647,1153043563149623458),(1648,109961632350269),(1649,11438134369258574372886),(1650,29058646064),(1651,1130533264211607716),(1652,125355601207437),(1653,1396163716931960863),(1654,1040432681274646664),(1655,15503614118),(1656,3210003715043230998548),(1657,127008962437289),(1658,136343133036567),(1659,1445681871416770596),(1660,6493974569610130817105),(1661,846777897163571333),(1662,30528992813381748808515604),(1663,262468981064678267941168398340),(1664,12544240880419002884121),(1665,382843353399738388),(1666,382843353399721992),(1667,1265555480655724552),(1668,3800308532600855928854),(1669,25502253107),(1670,14647012062339038109700),(1671,13208364209366676987945),(1672,193520556793887),(1674,140754266480735),(1675,421967749342159460831587756568784098344964),(1676,7969952822025031950483),(1677,12101519016052702380037),(1678,14020556928098214641812),(1679,69823657410009289765077124),(1680,64382089111547529435299997),(1681,1396163717401862163),(1682,1396149973036507155),(1683,1531270605033340933),(1684,1261054626988498963),(1685,1117015317564473548),(1686,846844681832268996679970267158),(1687,3136225745946171088916),(1688,1616814808764809224),(1689,16643514423),(1690,175925014814737),(1691,13208332681418425950249),(1692,13208332683067693391913),(1693,65289669037080275546341511),(1694,13208332683068297371689),(1695,8117540287063797440669),(1696,972895731106570441),(1697,8117540287063797440645),(1698,3468379745755899019284),(1699,62870636594536924620849285),(1700,99135643833552435346219033),(1701,1008928926910300366),(1702,62871559003799854209179781),(1703,119996218156275477900419097),(1704,1261048030589820950),(1705,25502244924),(1706,62871780364736985262334088),(1707,3113067),(1708,8117535783463566090397),(1709,3113019),(1710,8523368657784785150088),(1711,16644276285),(1712,824256599484973119),(1713,136354073288905),(1714,999919528296767638),(1715,262470492148165809933201719312),(1716,999917329072070806),(1717,1531270608053313561),(1718,13209309965288424849455),(1719,195720251220004),(1720,53332622671920),(1721,1396146124343336982),(1722,16711606453),(1723,11437229051170506792998),(1724,855786745887121574),(1725,208928684605485),(1726,208913987674157),(1727,229254953082957),(1728,68916741670855888258367620),(1729,10330568524683177787400),(1730,1261054627659587589),(1731,841831266974903526344485814276),(1732,208915397386285),(1733,13209454080476299665487),(1734,140752992207024),(1735,1603340847884836932),(1736,1071983720075550921),(1737,127008761372873),(1738,990910129817288852),(1739,905332389907144840),(1740,12101501004952929615880),(1741,207994783005536658841307095046),(1742,108312969494662),(1744,21475319839),(1745,1603336999258398793),(1746,1333088032240345093),(1747,9445746397716005167305),(1748,137454457438398),(1749,1153045214094631057),(1750,1396146124410314777),(1751,169876224393236),(1752,138004683088038),(1753,1771072098453726330888),(1754,15503769766),(1755,23623114831),(1756,1878056575655616589),(1757,16711868629),(1758,67707889651730002742575252),(1759,1116922946707988488),(1760,1711554781082427469),(1761,110629920827419988448559150),(1762,269902968788186869195566759980),(1763,32946918275626545650696196),(1764,46733808091196),(1765,194065480204296),(1766,1819512527466668073),(1767,127008761110703),(1768,1261048029516054545),(1769,279245718563225617),(1770,67103352950441142543122578),(1771,136343133069337),(1772,136904701624417),(1773,2941239),(1774,10551960978765486694414),(1775,1878047779361161236),(1776,163281637965872),(1777,1396172513025081391),(1778,2287666507508657471496),(1779,11437445226701466550279),(1780,3456759802610970293228846808983953707041439748),(1782,215511728767022),(1783,7674638256168252850309),(1784,21475205137),(1785,1585320400517718047),(1786,127006881923171),(1787,120411020517574),(1788,229253879136276),(1789,1585320399376474135),(1790,881501563282706316697627066372),(1791,15503999174),(1792,1531279404347629573),(1793,136905171460322),(1794,1076486768202145926),(1795,1153058408234393753),(1796,1585320401457192977),(1798,7674638256168252801039),(1799,1035950524204638342),(1800,1932090974889607188),(1801,1153047412648550576),(1802,136904298659993),(1803,6198754580444501057576),(1804,65288783485265699161669767),(1805,3800466180030908219465),(1806,8191327264458147291289),(1807,53332622860348),(1808,65289927250955564112724121),(1809,63778253305456582278062212),(1810,436896998113927190),(1811,1035950523265114246),(1812,7969822190145161560199),(1813,553996086789464086),(1814,436900846740406294),(1816,140754200109209),(1817,68915560935102388437680260),(1818,125909249466541),(1819,1585320400987488287),(1820,129757876101284),(1821,129757876101316),(1822,972895731307823254),(1823,9187455948035270967336),(1824,13208620914545437368393),(1825,7859128219301800099880),(1826,12618036868861838041110),(1827,69520245219352135872135336),(1828,1067469673342738564),(1829,1544795152240623686),(1830,10810269458237556883522),(1831,148380726297219542958095070402592029057028),(1832,1544791303614152742),(1833,77379443638467942919012514),(1834,8449622216635707965641),(1835,1035925232349929606),(1836,1153051262080065712),(1837,8449437547608159789189),(1838,7969961830873688367239),(1839,1531279404348022804),(1840,1603340847884836900),(1841,53332421566486),(1842,25503989805),(1843,9445746397715736633504),(1844,9445746397715669524640),(1845,1531276106215890964),(1846,1860047126156558374),(1847,12617964804669589348377),(1848,1126026915805282482),(1849,1387141674270367764),(1850,990910679573217413),(1851,229253879316548),(1852,10330568523584068886553),(1853,140752992321747),(1854,8449626707038980866180),(1855,175925551824927),(1856,16711590057),(1857,436896998114123807),(1858,8302025742199402438809),(1859,9445746397716005183689),(1860,8117540287063193264261),(1861,8449559153044570308740),(1862,12617996332616565071891),(1863,127008761307337),(1864,8449455562006065258644),(1865,140754267463902),(1866,21475344437),(1867,544759511306622050728527675525),(1868,1153052361591742654),(1869,140752589545662),(1870,1387155418031472669),(1871,1013428676904648840),(1872,1040455772629680294),(1873,954862087519248519),(1874,8449581680390569533588),(1875,1153058408100200601),(1876,136903694557337),(1877,972895731106570390),(1878,255046176679795867854066466838),(1879,972894631594926228),(1880,8523224525001905701000),(1881,999919528229519510),(1882,1040450275608510671),(1883,279253417023914006),(1884,30240126787606),(1885,175926021529617),(1886,1914069978505052168),(1887,8302007727800557535380),(1888,16711950552),(1889,65289410679057909309161607),(1890,999917878962176135),(1891,8191327264457945718919),(1892,170978085101599),(1893,16711950551),(1894,69219342056134121580953732),(1895,1396214294936739878),(1896,29319919473868721944338457),(1897,77379554490089514531528857),(1898,1333088032106094600),(1899,8523224525002509721750),(1901,972891332455989384),(1902,1130525566757953671),(1903,9445746396616225120464),(1904,990910679572709523),(1905,140753327939792),(1906,140751515803838),(1907,1071983719337238694),(1908,767611684168205080125381959686),(1909,7563957791726800871560),(1910,999919528296767623),(1911,25502253109),(1912,8449599694789079015572),(1913,7859141737249454194841),(1914,65289927187904617560219783),(1915,28723478581),(1916,16711868617),(1917,136903493345433),(1918,175934679687228),(1919,65289927187903518518485139),(1920,2150158273491421285300415744196626),(1921,262474118076966323544475885574),(1922,8080475631340185878675),(1925,9445746396616225054880),(1926,1013428127752831126),(1927,421967749342159458715783104809592705564676),(1928,72241804197143180798927044),(1929,140754200305877),(1930,15089819494550180372486),(1931,15237433991081979469849),(1932,1013428126947401881),(1933,9445746397714998100125),(1934,28412966877252667945951263),(1935,16711999714),(1936,67076719624221),(1937,31133418915280303409061913),(1939,13134536697925339783204),(1941,8301827550826086908040),(1942,127008962699465),(1943,1261030437329993745),(1944,950360688592978068),(1945,169880385658900),(1946,1116994424628510761),(1947,1031442526463664276),(1948,193528073035870),(1949,16711753881),(1950,16711950537),(1951,2941237),(1952,25502367789),(1953,999917878961578119),(1954,12617982821817683009561),(1955,252563344724350999821138575364),(1956,1022438075987951764),(1957,1261055726500126728),(1958,140753326710833),(1959,119311306506264),(1960,6789226074625289691271),(1961,1121515609998917656),(1962,1116979029519540358),(1963,252559716987521837668862312452),(1964,262463237744553761983627837444),(1965,8781690611767021191318),(1966,8412679160296561352741),(1967,13208364209364596580390),(1968,2150158272886700134584118252052486),(1969,3210012718392718598152),(1970,3468379745757912309780),(1971,262470492037476332790507159556),(1972,14906410421716219519017),(1973,12101501009351378804804),(1974,130881457479341079802462230),(1975,999917878961954963),(1976,11363649242107862130708),(1977,828759099802173573),(1978,824258249356419222),(1979,67103352950413652806238343),(1980,1062975419295572101),(1981,4501491998275928735817),(1982,1031427681043259561),(1983,163423802254450953630540414980),(1984,119687567288493311217205314),(1985,8449433044008532385925),(1986,9224444015624163000482),(1987,270246217567690774),(1988,2150158272886700121074969509773318),(1989,990909029500002437),(1990,1022421581635739802),(1991,11437373172956055117849),(1992,13134536681430517702697),(1993,10920927384338698674184),(1994,11437445230550093045801),(1995,103374594950219900188172295),(1996,55616823422432118175875205),(1997,12617996332616565317651),(1998,815249400095998013),(1999,65289927187904618030112904),(2000,77379554490085665703985309),(2001,11363649245956354228265),(2002,270242368673054728),(2003,1035941177416278159),(2004,12544240880419607224340),(2005,1261038133911388179),(2006,3813571723627890767800320986483685151341797397),(2007,1396149973305188390),(2008,193520556793943),(2009,1531279404750774345),(2010,487301963791058876397327476192998517260292),(2011,262463237744567271133242507268),(2012,14906410421716219543593),(2013,1333121018059104264),(2014,13134536697925339521029),(2015,193520556679241),(2016,12130544221903226470881691335905116169),(2017,12101424440460393652249),(2018,17613609726801645310645872814238875652),(2019,15089828501747556081668),(2020,11437445230550092947478),(2021,12101519019901463371846),(2022,1441185969645920293),(2023,12618969115633971027999),(2024,175925551824943),(2025,119989097627488584571437060),(2026,435579043897361968613270922093486078681105),(2027,13135613059885548773412),(2028,119989023840511190087385094),(2029,1878056575655624781),(2030,970634455073768626038872539142),(2031,25502253115),(2032,1441184869329002535),(2033,25502244917),(2034,1387137824704405524),(2035,11363649242107258052628),(2036,810695765172363287),(2037,1010191111911895880212456988738),(2038,1013428676904665284),(2039,122113314174700370147098665),(2041,9445746397714729664665),(2042,144296839210555928168030771995941166981159),(2043,1040455772025577607),(2044,824258248752439446),(2045,1387137825308483604),(2046,1013420430366113945),(2047,15504023750),(2048,9445746396615218012313),(2049,140754267463870),(2050,14021164861263834480684),(2051,15503999142),(2052,15504023718),(2053,12101455965657785245703),(2054,13208364209364596613161),(2055,810739199237718068),(2056,215417284015135404566960578564),(2057,14905446627756328017964),(2058,981897982156128310),(2059,140753462124766),(2060,1878056575655624777),(2062,1013420430231675033),(2063,1153045213155295407),(2065,125909249400996),(2066,125909249401001),(2067,101167217795220),(2068,125907236135081),(2070,981897982156013608),(2071,1711537187218432036),(2072,435612606965043339685143058709363996901382),(2073,92369446215720),(2074,8264952076524132671509),(2075,1013420430365892761),(2076,12617964804669790478343),(2077,1603338098971279396),(2078,810733705034899477),(2079,12617964804669790674951),(2081,68009493773195772754575508),(2082,1261021641035620359),(2083,1261055726500126740),(2084,102266461036706),(2085,1153058958460182727),(2086,65894058146388948185808948),(2087,101166009729078),(2088,6678405983748827086872),(2090,175925887344677),(2092,125909249589285),(2093,15089819494548301324294),(2094,8523224517304988532871),(2095,9445746397716005118112),(2098,1116978479696093205),(2100,136345952182359),(2102,614073876825574466371124928644),(2104,12349505588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ce3ea8a511449 0x26b25b2cdad1211 0x18c4ee846f206e 0x281c162905d0b1e) (w 0x32844cf8827011a 0x15a4536891902b2 0x2bc12f893b0a9e 0x10dc42340af93b2)) (q (w 0x1f9c08f8a0f1722 0x242420489e31092 0x25fc46d825f07ba 0x246608f8bc4908f) (w 0x2bc46d8847070e 0x27444ec825f0a9e 0x211e0c58908815f 0xac2057c97f015e))) (q (q (w 0xc640574a6d8a9e 0x1ce039800712fe 0x1c62057ca511795 0x2c9c0394b6396c6) (w 0x131c64d874880e7 0x18444804bcb93ce 0xe1a612c46f15f2 0x2402614c155171a)) (q (w 0x1cdc5574c379d06 0x314682d84c69893 0x22be41886e7115d 0x275a647c04f1e8d) (w 0xf472449d78262 0xe5264dc66d0cd6 0x6d21cac47704fe 0x17ec00c4ca19f2e)))) (q (q (q (w 0x1cc8384d138be6 0x2a7e54f856a80e7 0x16142b483a91359 0xea646d88c913a2) (w 0xe14304811f1ec9 0x33bc5c687571d26 0x2d3415b82b90682 0xedc49d86b9195a)) (q (w 0x35b2464c5430e6a 0x28243db88690fca 0x4d468b87450fb2 0xf8c1f88395024a) (w 0x242430c84091a5e 0x27441d488c913ba 0x276446d817f13e6 0x291c216854f076e))) (q (q (w 0xedc003897f053e 0x28fc81f439580e6 0x19821d4c54f16be 0x29b230cc56b115e) (w 0x291c46d897f02fe 0x1c03983b7053e 0x226c38a4395872a 0x15ac54f8aad0dbe)) (q (w 0x15ba457c6a10886 0x6d22b7c1b3004a 0x3e7420e48c99756 0x1fbc3ee838f069a) (w 0x15ac21b8d1c93e7 0x97c4f98831113a 0x236c0bf854f1232 0xedc4bf8d33076e))))) (q (q (q (q (w 0x1cc5238007072a 0xb2c1284395853e 0x1e841c986190506 0x1d143ee885f0f32) (w 0x2d7c1d48831105a 0x9462a7843d14ca 0x944141cf3d12b5 0x5fc2168125026a)) (q (w 0x255414f8a471186 0x2584039896b000e 0x5fc2a78bc5072a 0x255414f8a471186) (w 0xe544b18073000e 0x186668381b484a3 0x94448cc40911e1 0x9461ca800712aa))) (q (q (w 0x9c42348c631305 0x1f7450383931cde 0x27ce0bf8831104e 0x9c45038841201d) (w 0x1f40da8bb10eea 0x5fc2a48a3f9152 0x8a451f4a6d8cb2 0x29b43254a3f82fe)) (q (w 0x38344544a9f8e66 0x28746ee832f00ce 0x1dd43c984211e96 0x3c5c478883d0fca) (w 0x153c304863d13ea 0x392c4204a1d82fe 0x1c9c4b289830d66 0x125c37686510caa)))) (q (q (q (w 0x1afc689904c9757 0x19b415c82610db6 0x29b454f85f30bf6 0x27cc399856b086e) (w 0x196451f8a1d092e 0x28745d58ec10a9e 0x5fc2a7903d147e 0x196414f8a471186)) (q (w 0x15b44b58ec10e66 0x230c2a7849713e6 0x255414f8073148e 0x9441ca8961000e) (w 0xe544b589610506 0xe5400389551232 0x153c71288f084a3 0x291c461817f04a2))) (q (q (w 0x1c4aa829f00e6 0x5e44844007872a 0x94634c877480e7 0x2d7a141cab31465) (w 0x3a4c4ee42b9955a 0xdfe2fd837e872b 0x2466354844f0ce1 0x27ce30f86251119)) (q (w 0x25fa50ec5cb0e09 0x227c08f890919e2 0x89c57181d703b2 0x26b43168a39014a) (w 0x2d045568ef6947f 0x12f4286849494db 0x33244064a9f8972 0xdba571c4a50802)))))) (q (q (q (q (q (w 0x40e48184bab9442 0x28245498b350fca 0x102409587d50fb6 0xd3c2a78cf1114a) (w 0x3ccc5014c639212 0x3ac454f4a03826e 0x227c0ca826108ae 0xac2664c0a5075e)) (q (w 0x3dac26342b182da 0x2e443848f15100a 0x22bc21e8b630752 0x196c77743a98a9e) (w 0x2a4c5078b9106da 0xac2677c34f07da 0x333c4ee42b18a9e 0x2422683c271051e))) (q (q (w 0x345e4268d1394f6 0x358a68ec43d1722 0x1c8c37c82f50aca 0x267c1b183a10e3e) (w 0x3d44164865704b2 0x34744d680a519da 0x24ec1d782db068a 0x3ec45e5471f93b2)) (q (w 0x1c8e09f812b0a9e 0x27d41c88505191d 0x18ba5e5c54f0b1e 0x20047c08a6707fa) (w 0x2f2c0c68f150f96 0x4ac09f83a90e46 0x1f5441a884d10ce 0x25fc1a78cef0e9e)))) (q (q (q (w 0x276445782b10e3e 0x236c1f6899d0a9e 0x1cd44e8800716d6 0x201466889ac87fb) (w 0xb245c88067014a 0xd14814825b086e 0xebc67982db13ba 0xa7c631471f9276)) (q (w 0xb444bf4723933a 0xff4158871f05a3 0x27445b583ed11b6 0x1cc439a80070a9e) (w 0x22be63d843087fb 0xa7254bca971d39 0x3a0c45d429d8636 0x38dc546884a9797))) (q (q (w 0x102478e4a8d8c22 0x323e21b8dde98c7 0x32e2437c86f0d4d 0xe741a2867d0eae) (w 0xb141648271050e 0x21a453289d904c2 0x277423788411072 0x5b449d854f19da)) (q (w 0x19f644f8099075e 0x33b481b84d30929 0x19f451d89ad1992 0xebc4e883fd0b0a) (w 0x236c44f8099032a 0x51c7a8899e8cfb 0x23a41138f99039e 0xd1467689dd1052))))) (q (q (q (q (w 0x32e61d7893b05b6 0x69621e81a51a0d 0x40a436e853d08c1 0x11bc0d289d90d56) (w 0xd8c76b83a313ba 0x19c04c808d133e 0xb6c2b483451972 0x125c1d789091276)) (q (w 0x6961fe89d1000e 0x33b4456c8ad0929 0x2941d78345206e 0x26b451f90431d46) (w 0xebc33e82db034a 0xff41b385850ad2 0x274400383ed1276 0x3eb42b541a591b6))) (q (q (w 0x185c30a8a51166a 0x288c78e87d50fb6 0xfb42a78cf10812 0x1c51fc9090cfb) (w 0x2d0265cc97f133a 0x407254bc34f152e 0x26b42a19037157e 0x89c1fe8cb91476)) (q (w 0x6944bf8a9711d2 0x236c4e8854f000e 0x28fe4ce8a3e834b 0x2a5e68e871f13b1) (w 0x25fc3a783a90e45 0x1c1f6899d152e 0x1f2c1f243a98562 0xea61d488da8e47)))) (q (q (q (w 0x1b741b18b311ac5 0x3d4412c82ff133e 0x33b41a286570592 0x24ec1d782db0e3e) (w 0xff42a782d1014a 0xac44d6800707da 0x69646d81a50752 0x1c039813717a5)) (q (w 0x14f432741a5834a 0xb4629c86dc8563 0x385216dcb090839 0xff438643a98776) (w 0x28ec567471f834a 0x1c7c46288bb0cfa 0xea43168007118e 0x5e45e2467d834a))) (q (q (w 0x280c09b854f11e6 0x19f400383ed0e3e 0x289c59b88a48cfb 0x289e0bf8bd69407) (w 0x2872506c4091419 0xeec5934a1d8776 0x2342584c8d1152f 0x30cc4624b319866)) (q (w 0x30ce54b81a497af 0x30cc65cc5cd0df9 0xff40d285850ad2 0x30cc50e88ba9867) (w 0x153c5988bd71d06 0x1c5b581a507fa 0x3d9a0d2c71f0cfa 0x2d521fec47708ea))))))) (q (q (q (q (q (q (w 0x404a33ec27f08ee 0x1dd40d8471f8806 0x2cc60d48cb8943b 0x19f25ebcab3088d) (w 0x11c45aa467d831a 0x1eb45eb427784ee 0x93432f886310b2 0x2a8a5ebc34f0ca6)) (q (w 0x109c7c44c338dce 0x32e635d868a884f 0x33264bb85c512e1 0x267a668cb970365) (w 0x9a43364ced811e 0x3ef42234cef88ae 0x1f644fc8bb910d2 0xd3c12686530faa))) (q (q (w 0x7f405b8cae99e7 0x3c00a8810995f 0x2e5c1ba4d078032 0x32e623f8cb89a3b) (w 0x35b628e83490db9 0x2d341cb84ad1b69 0x1df48238908895b 0x37761ba8d9f8f9e)) (q (w 0x3e52676c09b19d9 0xecc2e64cf399e6 0x3ed26f5c6ff0dfa 0x382e373835306a2) (w 0x23ba706cdcf05c9 0x39263bf8e2fa08e 0x253c2378a0311dd 0x1c061d987009c97)))) (q (q (q (w 0x2eda758d04711fd 0xe5c3454bb790f6 0x3b662a78a529daf 0x3a7277bce8311e1) (w 0x17740f34f07869e 0x3c26123836c83cf 0xf6c08d85ed0acd 0x9da08dc3611666)) (q (w 0x16b46344277831a 0x31a63138eb28bdb 0x3e0a60fc5ab183d 0x1cd46d54eb386b6) (w 0x33fe2158cfe9b57 0x50278ec5551e89 0x231c7bf4141918e 0x3ca60bc90109e4b))) (q (q (w 0x3c0223cc42908f1 0x10a41fe4f018852 0x28360bb8a0c87fb 0x111a002c0051dd1) (w 0x10a47fa4447849a 0x112667f84489dd3 0x38925fdc3f717f5 0x10045204f3382f2)) (q (w 0x360e0408d829483 0x6927a2c50d0d09 0x11843384f4791ae 0x3dae03e81b69ea3) (w 0x111e5598bb9088d 0x209a7bfc08f0975 0x19ea34ec8310d3a 0x2b1c3ba4f839bb6))))) (q (q (q (q (w 0x68c3738b54958f 0x1ec46441a382fe 0x3e2643d87a49193 0x2b3a7cbc0791e49) (w 0x19c25b4f998b9a 0x2c3e0bf8b0e9f3b 0x38927d6c27911a9 0x3ccc4844fb18a9e)) (q (w 0x3acc5d0906c9fe3 0x3fd649d83ab06b6 0x20ca807c09303a1 0x1b0c70150118316) (w 0x2e6c4654e038caa 0x230409888dc9737 0x32d613c8cb4a027 0x108480dcf170fc9))) (q (q (w 0x281c3bc8ca0a03b 0x32863f287e91412 0x12a625484e708c1 0x401a810c1370361) (w 0x286a803c23f0486 0x269250dd04702f2 0x9345ed502b9e26 0x36bc1b84bdb8102)) (q (w 0x6c21a9c35302e6 0x27ac0d8437193f6 0x36be2a386da93f7 0x2f84818c03b0b05) (w 0x3734210503788be 0x410e32a8ae8a083 0xb047b982ff04dd 0xb4e1698a6084df)))) (q (q (q (w 0x3ca18ec31d05c9 0xfbc3db42038406 0x151425e43e187c2 0x29860a7899e8a8b) (w 0xfa61f4905506e9 0x10ba1b4c369055d 0x116426b80150032 0x10ac2c54f7388be)) (q (w 0x11c44fe44298852 0x1cf47ee504d80de 0x414e26d84a29fbb 0x8d2826c17d2099) (w 0xa9a11ac24d048e 0xd3c11a5055848e 0xda211ac389085a 0x18aa1b4c7ef0f5a))) (q (q (w 0x50a315c4c9099a 0x50e46387390ed2 0x1da63e581891315 0xdd27cdc5571f35) (w 0x3e8a43dc87b186a 0x2a4c5184c35869e 0x4bc73c8a1b0eee 0x6c45cb8e729437)) (q (w 0x2a4c5038baa9cf3 0x2eae0d887770eea 0x22927e5c5251f95 0x2d4e1a7818b16a6) (w 0x3f3e5048a071f9d 0x415e45b807d1359 0x87e1ab8103043d 0x3dc25cac2d51729)))))) (q (q (q (q (q (w 0x218c3d687531b4a 0xd3c1268bd71cc2 0x30545f84bd784f2 0x34740db4c15999e) (w 0x39861f5812f1a3b 0x287282ec7770369 0x2e94252496f92de 0xe443728f82943b)) (q (w 0x3c7c4994b5596aa 0x1ba45aa49338486 0x376c68741a38346 0x3e0e30f8e92974b) (w 0x26b4830c0811e95 0x419e13c8ccea0c7 0x41ae5048a1313b9 0x41b612784410cc1))) (q (q (w 0x3d62837c17f1cf1 0x5fc0d1507186aa 0x68a839c2790347 0x191a83ac27908de) (w 0x4340b3452f8a5e 0x3c5c3ba8f4aa0ef 0x41ee13c89caa0f3 0x360a83ec5c30e01)) (q (w 0x9347304bd997b2 0x41fe26b84329b07 0x34b2840c6e91081 0x1a2c5048a0708d2) (w 0x2ec40da82710eea 0x2d344154d2d82fe 0x149428f84c6a107 0x421e3da8dcca10b)))) (q (q (q (w 0x1082844c51f0f69 0x4236203908b8662 0x91476ac07f1da9 0x3dfe2e08f7ea11f) (w 0x3f3c848c84b14f5 0x3e4180802ea127 0x42567e7884a805f 0x23ba84bc34305c9)) (q (w 0x28425a509994f6 0x170405084bca137 0x149e2938910a13b 0x1da284fc5c11d49) (w 0x3f1a3b4c98b0306 0x1d45f750a180ea 0x429623a8a32a147 0x108a853c6e91f45))) (q (q (w 0x1fca1f7c3ef066e 0x149426347f38e72 0x3f4e0c28fd2a153 0x276a855c0470f95) (w 0x37b2856c691122e 0x245c66787af0626 0x48c3a44917a15a 0x114c25b4ded8266)) (q (w 0x3f3e7e78902a15b 0x2ba279ccf390db5 0x2dd2857c23d0486 0x3d2c47f50b188de) (w 0xf865d183e0a167 0x42d625e80590965 0x1ecc3a28fd31bcd 0x3a6f3c4030e3e))))) (q (q (q (q (w 0x346a85bc5310a72 0x155c7464d1b80ee 0x11bc60482809d1b 0x1cf45d18bdc8503) (w 0x50a5eec79d0f42 0x41d44d250b98202 0x281c5598280a177 0x1bc03b884b217b)) (q (w 0x42fe2378b0b0c6a 0x1ef619f87430f79 0x5f4036847713f9 0x430e8318908a183) (w 0x358271bd0951c6d 0x21544bf4d6184e2 0x42562f285fe90ab 0x2a8a862c2290c95))) (q (q (w 0x93421e8cfd0dd2 0x431e6fb90b69547 0x2fb2554c1651551 0x2c9c4ef50c9941e) (w 0x2dac5a889b6a197 0x277c1d689670e62 0x235c865897d1386 0x156c2d2859aa197)) (q (w 0x25f41d989dea19b 0x433c60589dea19f 0x335a605c9c32196 0x1a6c21750cb8d76) (w 0x4346579856ca19f 0x9345198ab51add 0x9cc7e24d6f8d22 0x1d4c11a836c9f8b)))) (q (q (q (w 0x1c72869c34f0fba 0x139405c50d5941e 0x139630888fa8173 0xe427b1c4091ec5) (w 0x48c0998fc51a1a 0x18c14c50d7869e 0x2a6286cc6870d0a 0x1be221fc24b087e)) (q (w 0xe9a86dc2410486 0x11f42cd50dd80c6 0x2fc418482aea1bf 0x14ba870c24d0102) (w 0x145c36c452f8c42 0x18842d690dea1c7 0x10bc3fd8feca1bf 0x16b400a8019001e))) (q (q (w 0x439e379859aa1cb 0x372a874c009033d 0x942b94dcb8102 0x215c3bf8135036e) (w 0x19c2875c84d14a2 0x122434250ed88a6 0x840d850ef8d86 0x11dc0d150f1836a)) (q (w 0xfc47d250f384fe 0x3a431a4fa5866e 0x3c5c3ba884b036a 0x42ac0da50f582fe) (w 0x1dfc692839321e2 0x131c26288570fba 0x1ecc3dc90f50c1e 0x10841f883e3066a)))))))) (q (q (q (q (q (q (q (w 0x42ae0bf8e63083a 0x6d426280471ecd 0x34941c9860f21e2 0x282478b877914ae) (w 0x42ac3f287e90fda 0x1eca7b3c17f1cc6 0x43d673290ab9ab6 0x43de2a3834701f9)) (q (w 0x6c40db80451b0d 0x18c8044d879c02 0xfd478450f99ffe 0x3c2637b8eae87eb) (w 0x15b4022802519fd 0x43ee0d881b70ae6 0x47287ec3351acd 0x43fe2b183630336))) (q (q (w 0xaba880c6111605 0x378619e807f1bc2 0x1c02881c3b3164d 0x1642882c5c90e6e) (w 0x34565038c551a2a 0x368c42085d9122d 0x13fc4fc8a071566 0x6d450e87770eea)) (q (w 0x11bc329867313fa 0x1c344a380810bb3 0x26cc88188cd130a 0x440c4668c750e66) (w 0x400c3768f1e98eb 0x1b6a884c733220f 0x22cc35c8549068e 0x100441583ed1bc2)))) (q (q (q (w 0x442412687331246 0x442e08681a0a213 0x251c8848d7512b9 0x1ccc63a89b50e1a) (w 0x125c6f54c759366 0x31d663a87310b0a 0x2a4c5038a311081 0x4bc0d887770eea)) (q (w 0x37ae00089489463 0x442655186e51f51 0x443611f82430d11 0x2cf2887c9270906) (w 0x433a888c6290c4e 0x8dc2da84b31512 0x93460c4a898906 0x16dc56750cf869e))) (q (q (w 0x90416b8414a227 0x419a20ac2e1047a 0x105288acf951bb6 0xa8c3ff44158772) (w 0x3a9c4088923034a 0x3400989351822 0xc5a491c731002e 0xfb43518b211e7e)) (q (w 0x2f5c1268cf30806 0x5c0068013108a 0x1e41f690d299e7 0x101c201886d030a) (w 0x44548338ead182a 0x33cc40a80d71022 0x1ffc40c834f04f2 0x1cc449183bb0766))))) (q (q (q (q (w 0x21148898927126a 0x5c0068013082a 0x118220ac93b1266 0x13c40068f3b0472) (w 0x90c11e866d0cd6 0x22fc49d8415125e 0x8fc0098afe882b 0x8f433548458486)) (q (w 0x389c2cf48bf8486 0x16ac2ad8199183e 0x249e236849e9247 0x3f62497c4030839) (w 0x124c2d149358256 0x33ce286849295ff 0x2d5a41dc5f71075 0x4422121c243047a))) (q (q (w 0x111c3e64b57826e 0x160a223c34f0f8e 0x188c64e4e278bf2 0xe0c0b183fe9d4f) (w 0x8f412082d70a4e 0x1922120c91105c2 0x1c7a16bc61d0be2 0xd3c75b42e187e2)) (q (w 0x3ab65b588148a4f 0x41c275bc4990cb9 0x43c4692838f00de 0x1f5e3bc87d7036a) (w 0x3cfe09281350e89 0x1be27ecc5a50af5 0x16ec64c507186b6 0x1c062e48700a1a7)))) (q (q (q (w 0x1b942c3817f217d 0x42fe2fc85808b0f 0x3b12713c5bd1c4d 0x187476251098c42) (w 0x4466370858ea22f 0x366e0da8d9b036d 0x446e6e6871f0841 0x1cf288ec15b0afd)) (q (w 0x3e3c3b5511f8246 0x44861c4842d1a46 0x40ba891c73701ad 0x21343a99125941e) (w 0x2fe47d1512790ae 0x4492894ca93141e 0x293c2b551259526 0xa02527ca5113f2))) (q (q (w 0x2acc4058e6f1a36 0x194c42c8861140e 0x1bc85e428188de 0x2eb40da50bd80ee) (w 0x1ea63d482aea257 0x3c4a865c4892195 0x9e45ef512d8e6e 0x2f661a78bd897bf)) (q (w 0x3a2a818c03f2061 0x144c079512f88a6 0x2e5c0da451381fa 0x19a25cbc17f1642) (w 0x44bc75251318d52 0x14a46038c26a25f 0x9e42378b54980f 0x183c28f8a9496ab)))))) (q (q (q (q (q (w 0x9fc56381b4a267 0x194c67e4ac780de 0x178428a8f7299fb 0x44d62ad8d1f0b3e) (w 0x12e037804b0369 0x44de2fe85f5001d 0x3f92158c5f70561 0x142435b4fe5825e)) (q (w 0x34662af8d188a13 0xcfa23cc50508f1 0x1d143df817d208a 0x107418587b70eaa) (w 0x13fc29545058846 0x37323aac6370c62 0xf3410850459746 0x136c225420b8416))) (q (q (w 0x112e1268cfc879b 0x30b267ec61d1ac9 0x120c7f651398b6e 0x447622a911c9fdb) (w 0x15f289dc6cd0df9 0x9e455c513d8bea 0x111a55cc6531562 0xd3c7d18ab90882)) (q (w 0x44fe22f80409573 0x15f2713c1571c4d 0x335a8a0c55f02a2 0x10c259fc655167e) (w 0x2c3266bc03b0222 0xd45375143869e 0x389c71481d90afa 0x363201ac2270bf2)))) (q (q (q (w 0xf948454a6f8e6a 0x36847328d4f0f66 0x21343f7877f141e 0x182431888f110ae) (w 0x22a26c6c96712ae 0x14a436e8cdf068e 0x1c5431b869f0a3a 0x1dfc3838a0f10ae)) (q (w 0xe646a8872b0eee 0x165c38686ff127a 0x3b2c4b0891102da 0x16dc46185b312b6) (w 0x37342ed4e298dfa 0x149428f87b50f12 0x356c73286371a22 0x1dfc50787ed10ae))) (q (q (w 0x1a9a2edc7770efa 0x3ecc38487151e82 0x21c4292851f1026 0x108238aca0f14a2) (w 0x1fbc732908b87ca 0x373438a863710ae 0x421238aca0f1ab6 0x1c5442686371a22)) (q (w 0x35440ba87450e92 0x176c6a78d291b0a 0x1c560bc8fb08bb7 0x176c4ad85b312be) (w 0x173c478896712ae 0x173e31685690352 0xb42842c96b0b66 0x134430142d18d5a))))) (q (q (q (q (w 0x11f400751458992 0x13a459e47fb8ff6 0x18d2287c5e10a1e 0x116475f46359b96) (w 0x2d6639b8b589b97 0x3a5e26685fb1d2d 0x2d2a195c32b01bd 0x1c4ae492d925a)) (q (w 0x451e003893c9d7f 0x1a324c3c22b130d 0x3c5c848468da02e 0x42462db83bca02f) (w 0x2d7a8a4c32905c9 0x1c344aa514b8dd2 0x453e52b8860a29b 0x3dae2948bad1ed5))) (q (q (w 0x59a754c5b71d51 0x14f459e51518012 0xcf415651538a66 0x1b6c1819148a2ab) (w 0x28ca8a4c3cb0dba 0x225c559885d1d6e 0x32da75bc6531122 0x1a7c137885b04e2)) (q (w 0x194c36d86dd0d66 0xf4665283d084df 0x216e44e8f6d1121 0x3eca652c3551f89) (w 0x11a46344cb794a2 0x455e29c8e129edb 0x1be28acc3650239 0x434088859d0bd2)))) (q (q (q (w 0x44d408b86f88bd3 0x17a42be857f0bc6 0x38ea08bc6550ab6 0x44d67b985e98d52) (w 0x124a08bc00b022d 0xcaa776cdf71dda 0x184c263432b8a36 0x1dc03787ca8a37)) (q (w 0x156c2d5859aa2b7 0x38762da8e1ca2bb 0x457e7ff90f90921 0x4586239846d084d) (w 0x257a8b1ca191409 0x446438c51659d96 0x14442869162a233 0x25843208ec0a2cf))) (q (q (w 0x1bf44b5464192d6 0x237c5808636a2d3 0x42148a348df8bea 0x18b44b385850b9a) (w 0x1f02580c8c312ba 0x35444aa81251ae6 0x31a40b68e290362 0x3d7a714c46908e6)) (q (w 0x1f027afcde30612 0x34947af87d702f6 0x255c49e870d12aa 0x38a45ae896b12ce) (w 0x152c6ec80e112ca 0x2c044af85b312b6 0x1c9c35988c321d6 0x1f74274862d09a2))))))) (q (q (q (q (q (q (w 0x201c4258ab30efe 0x39946ad8421109e 0x237c4ae884d141e 0x143c2f1872b0802) (w 0x147431b88570fde 0x3864b5864122d2 0x257c2a5d09311e1 0x3840d485b715b2)) (q (w 0x1bfc320896b22d2 0x152c4aa40e192d6 0x3842ff88c320fa 0x25ac27486410c5a) (w 0x1f062ad859a8a97 0x230c2e1854b12be 0x190431685ff0a1e 0x38459e850d12d6))) (q (q (w 0x16a43e0454b89d2 0xd646cd8fc28f83 0x100489048df8102 0x6d48788ee500de) (w 0x180c0fb817f0362 0x28d442b877f0fba 0x152c28e863722d2 0x2cf428687c112be)) (q (w 0x3842ff85690a1e 0x25ac27486410c5a 0x453446f893c9603 0x201c8b48a351602) (w 0x18dc42b884f0efe 0x7dc2a587c112be 0x17fc301850d0ad2 0x14744ab80e1167a)))) (q (q (q (w 0x190431684e90a1e 0x7a421040e192d6 0x143e2048fc883d3 0x3864b5873101c1) (w 0x16822a5d1111d25 0x26c71145ff8ff6 0x1f0621c856a8c83 0x127c253804908f5)) (q (w 0x18be28f862e91bf 0x2c0609a8cff0ad5 0xe8a59ec48f0b3d 0x42b26cdc3630336) (w 0x3362711c0910902 0x18343c44cd982b6 0x3b96567896a9c53 0x25527afc01122a1))) (q (q (w 0x117c6ca4ba7974e 0x346c3fe8e4e9b2b 0x215c6c7866116ea 0x1dec3bf89f91012) (w 0x25a2330c6530eee 0x368421084230816 0x37ce28f8df29c9f 0x2d0253fca7f1f09)) (q (w 0x215c3a9813d15e6 0xc72579c84d14a2 0x8940664b4187a6 0x2e2a066c0f701f6) (w 0x3a5a07dc9f9141e 0x2e2e113800b02a6 0x3f0e01c84f308c1 0x41227e4c133223d))))) (q (q (q (q (w 0x412636d87270e22 0xc761e582f70639 0xe2a48bc673122d 0x13e21c5c4910a2a) (w 0x1c8a05fc45b017e 0x1f2a842c16f02ea 0x1d0a856c16f02ea 0x3fda3a1c40b080a)) (q (w 0x1594568511f890e 0x2bae2b28aea95a3 0xd6c1c0839b0e95 0x31fc19483a68737) (w 0x33542484329852a 0x1a2428b91478032 0x15942b180110caa 0xf2c1cb8380a29b))) (q (q (w 0x3a3c00c515186b6 0x19ac278846122d3 0x46c4f883770cda 0x157c377800b0caa) (w 0x4662b281190ac6 0x4648a8914d0d0d 0x451a089c6550226 0x1a1c1d385170336)) (q (w 0xf5438980110d12 0x19541ad81130df2 0x19ac27891688233 0x27c41bd8c9b0cda) (w 0x4641cd8151021a 0xf5c1e7871307aa 0xd6c32a81130df2 0x4661f988e48227)))) (q (q (q (w 0x195414a8e3505c9 0x408a08dc113002e 0xca41d182e506f6 0x44c00b835b021a) (w 0xe12194c6550236 0xe6e132866b0606 0xca41cd837d05c9 0x195400b81130236)) (q (w 0x159c662411386b6 0x1aac268838505ca 0x33bc33584911936 0xa5c218800904d2) (w 0x1a1c3428c7f047e 0x1ae4089835b0caa 0x326c88f842e8237 0x9941cd866d007a))) (q (q (w 0xf6089835b0caa 0xca63628b4f133d 0x2d3c49d439b8cd2 0x42bc42243d78d8a) (w 0x3dcc89880148acb 0xe9c1ea86f90aba 0xd6c341849100c2 0x19546e78e3505ca)) (q (w 0xf5635d811b0aca 0x124614b8269133d 0x159e3368be1085d 0x159c3628b4f0921) (w 0x44c1ea8689052e 0x19a408d85650caa 0x1a2414b85671b3a 0x1594089865507aa)))))) (q (q (q (q (q (w 0x9a42b343d58236 0x1a1c34282970862 0x46c2b281130caa 0x33bc229839a8923) (w 0x46c24883d5223e 0x1a1208dc1130caa 0x367421886690652 0x1954089856704d2)) (q (w 0x22fc1eb86868737 0xe6e32a839b047e 0x3a1eac48f1fed 0xf5e217845d0d76) (w 0x19b433482690651 0xf41728b7307ae 0x1a24342910d052a 0xf541cd811306b6))) (q (q (w 0x3832194c6550236 0x19b422e800f16e6 0xd6c01e843104d2 0x19541ea839b0226) (w 0xf608d83290912 0x3411e82431d99 0xe6c1948483007a 0xf632a811b07aa)) (q (w 0x44e1ad8ba11285 0x46e3a8813d1711 0x23a2194cf730cd1 0xe6e4dd896b0ea2) (w 0xa5e14b848d1d41 0x15fc2bd85f51ebd 0x1ccc3f843d58aba 0x12362a885de87af)))) (q (q (q (w 0xe9c1d2835b0781 0x15961b08a908923 0x159e218842f0971 0x1c7418584dd0f11) (w 0x39946ad8423083a 0x1a0e2a490c48aff 0x1e22344c2290dd5 0xc441c846c59f7e)) (q (w 0x2c042b94311871e 0x106c17787168dd7 0x17dc44642ef87e2 0x30ac1c947138be2) (w 0x2e238bc54f02fe 0x8f466b40b985e6 0x22fe2dc8a688ea3 0x445a297c5ad0a5d))) (q (q (w 0x16b47f648e58ac2 0x2c06314916694d3 0x44fa5c4c00b1d2d 0xc748a44c2b82c2) (w 0x3316314916298ff 0x439208dc3f70235 0x8fc5444cd789ae 0x373e23591329513)) (q (w 0x44a527c43d149d 0x10a44c54113a04e 0x232619e88c89317 0x1da21a9c12306a5) (w 0x5fc4b744298852 0x25be1f991008ed3 0x405a167c2cf21f9 0x3aac4e74e0d8c22))))) (q (q (q (q (w 0x10fe09f843e939f 0x42f2563c17b158d 0xb3c19d4e978102 0xcee6ab90f4859f) (w 0x15fa215c42b0b0d 0xc7c06f457f9aae 0x12ea18fc0fd01ea 0x150c53745878b8e)) (q (w 0x449434f896c9d43 0xfb450784371dde 0x17a622785e892db 0x1b5c343831b21b1) (w 0x1cd43878f829d9b 0x3c161b18f049f07 0x35e27f6c82b19bd 0x10dc7ce4d799056))) (q (q (w 0x2af655e85e69f3b 0x1bb43ab831b0d0d 0x17b42278cd68637 0x222a2f6ca692196) (w 0x1c2438c488b85aa 0x6d40bd905a94d3 0x416c7d54cd7836e 0x335c03b806f0e92)) (q (w 0x3fde35684f899af 0x5fc52250178192 0x440cd8afea047 0x35de6bb82a895ff) (w 0x2952813c4570cd9 0x17cc7694a558caa 0x307660e895a9da7 0x341a85ec6231d89)))) (q (q (q (w 0x3b82862c5f10bee 0x12a47664ee1829e 0x1954342826904be 0x2f4a254ce3b1c72) (w 0x2f4e46581f71736 0x108223cc4790b19 0x3cfc6e68f6905c2 0x1dfc3f78359142e)) (q (w 0x353c78e881285c3 0x1f6c6bf877d166a 0x2a44396458d8faa 0x269c35f86db0cda) (w 0x136421b84431a0e 0x3c7440986090ad6 0x2cd42a48d4f13ea 0x11d45888a510efa))) (q (q (w 0x1c5c5d887d50fb6 0x3c7c4d482791426 0x26ac37687110e1e 0x6a42a787351302) (w 0x341a221c9ad02fe 0x1a2439385f30d7e 0x3c74409860909b2 0x1df459a8d4f13ea)) (q (w 0x2ec43ed84751622 0x26ac13c8a130e2e 0x5fc0d487351302 0x2d0408f89389d9b) (w 0x2d347b28d071622 0x189436d87291a5a 0x3a4c35c86090c7a 0x3b344d48f83159e))))))))) (q (q (q (q (q (q (q (q (w 0x25c447c8a870886 0x26b439a8945123e 0x4dc5e244438352 0x5e41d6895b1273) (w 0x26b42a788f9164e 0x5e45e944438886 0x110c47188f90352 0x12941e684a28887)) (q (w 0x1924274864c879b 0x341e2a78fa897a7 0x3b36204808120f1 0x3842701ce0322bd) (w 0x13bc65f4e118dca 0x6840894cbf8966 0x686719800b0012 0x2a8c41886e71785))) (q (q (w 0x2d5e09b824d16ae 0x44a3f9c7f30799 0x2afc74f4bc3875a 0x2a666198a989c67) (w 0x3952619c5f91d11 0x43da72ac55d0be2 0x12b44154f658182 0x111422344ad8d72)) (q (w 0x379e6f18de6888f 0x179a7d4d13b0965 0xcf40a250798c56 0x1cc435c83d0a1b3) (w 0x2acc4f38916a1cb 0x323c3bb50f5940e 0x15742f88e84991f 0x33640198f309d0b)))) (q (q (q (w 0x52445750f782ba 0x364287ec35b02b2 0x154c21346cb8d96 0x36462b9856d0aa2) (w 0x3b0e0cb85b51d85 0x3302880c35b0745 0x44362d881930ac6 0x33fa88bc49d1549)) (q (w 0xd6c0d0511f9f7a 0x68632c829f075a 0x3f166e68fc5189d 0x13042a8852d0935) (w 0x6d40bb81e50986 0x4c43bf843d067a 0x1f2c3c0905b104a 0x106c0408135024a))) (q (q (w 0x3f1438583550792 0x257c00089c30e3e 0x3eec3f7865916ae 0x4d409280810f5a) (w 0x271a0f2c9891e7e 0x7941e4c9750342 0x47c5ab895f0352 0xf8c7e283c883cb)) (q (w 0x270c4c48f3f03ca 0x3eec5ab895f0352 0x49408f80810f5a 0x2f344ba41e5826a) (w 0x47c0f289c70342 0x1dfc5ab895f0352 0x6863bf8081036e 0x10f40d088310ae5))))) (q (q (q (q (w 0x1b946d1911e83cb 0x2dd427e804d16be 0x203441888631a92 0xf2621e89c30342) (w 0x194c2398da318a1 0xb3682d82cc8837 0x126e6d186e516bd 0x207c296833d1885)) (q (w 0xb34027849b0f5e 0x2dd47d984fd0836 0x203441888631a92 0x7941e481a10002) (w 0x26240408b5712be 0x68621e86591386 0x18c42628d110a35 0x5d482d87ed14ae))) (q (q (w 0x7964648dd31d76 0x3b92166c08116d1 0x42840db43c98b9e 0x1a8c5c7441b8362) (w 0x1ac224dc33707e2 0x1292182c30509ee 0x21e43d7915b20a6 0x369a261c6b710ee)) (q (w 0x353c84544f78e6a 0x14b66a783e48a37 0x171451a83c912c1 0x1ca21e4c95b0b66) (w 0x3e0c37691532106 0x1cdc4888f1f0d72 0x1e0652886ea8b9f 0x2c9a5b4c46b1b31)))) (q (q (q (w 0x2e3e0d4829f077a 0x2262628c71511e1 0x32826ccc3e306aa 0x2f8c1c74ca182fe) (w 0x160a5f1ca09140e 0x32ec723445b88b6 0x369e21b90b09977 0x374e4b3912d1d7d)) (q (w 0x3d2a723c347212d 0x153c4788179177a 0x20439b8f1312ba 0x374c49e8b591186) (w 0x2e3c2e784971306 0x374c49e8b591186 0x230c1e486fc8b9f 0x2d646e98737127a))) (q (q (w 0x145c2f343c98b9e 0xf261e491648b9f 0x4725c7cf3f0f6d 0x30843f64bbd83b6) (w 0xcbc1a484211152 0x23c2610c3c912c2 0xcc5744dd38bb6 0x2582019c6f31d16)) (q (w 0x3afe2a783c91dee 0x34da429c3f310a5 0x2d5437386e91496 0x21343708b1a9497) (w 0x2c6e3088a7b15f2 0x2572772c51d1699 0x16dc4af85c31d7e 0x2b645934ebf959e)))))) (q (q (q (q (q (w 0x3efa75fc1a91d7e 0x11ac5854ef7909a 0x3b9431a446b8a3e 0x43943048fe91056) (w 0x24f43988dd90d72 0x2584461891102d2 0x3ce2488c95f0792 0x407478b832f1096)) (q (w 0x1ae487286090802 0x24444aa87311bb2 0xf244b088c312be 0x3134610893c9223) (w 0x43942a58d8d0802 0x25843988dd90d72 0x2b3c2d4895d0792 0x256c78f89110dda))) (q (q (w 0x3bda2a5cebf1186 0x35b445449119afe 0x213434f830d0c6e 0x20b45288f7b1012) (w 0x25843848fb30aa2 0xc3656786fb0792 0x1bee28f846d1725 0x341408084730ee1)) (q (w 0xe246c28d5116ea 0x1dfc40480810bb6 0x20c4416893d077a 0x255c4b38fb3061a) (w 0xc361e489611186 0x11cc82d91171a09 0x202442886309617 0x24f42ed8b750c36)))) (q (q (q (w 0x198466b89550762 0x131c3d888431616 0x2ddc48886fb061a 0x259c2c285a912ba) (w 0x3afc4618acf12ae 0x256c4b183c912c2 0x245a186c54b12ca 0xa0230dc8031566)) (q (w 0x1bc8ad8dfd0aae 0x186c85884a31a36 0x194c4ab89671026 0xa061e489610df6) (w 0x186e29286a11731 0x1986305855515f1 0x186c263879b0501 0x194c4ab89670df6))) (q (q (w 0xa061e489610cc2 0x5fc3b78e971095 0x183c6e7851f0c62 0x21a448b461b8ca6) (w 0x456c2ec479b9072 0x204c7e3879b1812 0x10ec220861b098e 0x255c4b386610502)) (q (w 0xa064c183c912c2 0x3afc461830d12be 0x152c4b2895b12c6 0x3afc14088c2861b) (w 0xa062a5896512b6 0x2e0c426806f0f01 0xd24137443b8c6e 0x186e6e9893c84df))))) (q (q (q (q (w 0x147429488a904de 0x244439886fb0876 0x257c2d4895d16ee 0x255c4b3830d0502) (w 0x258475f88c3159e 0x25944ad89630792 0x28044b0426f8a96 0x260c46188f10792)) (q (w 0x230a140c54b1d7e 0x1caa186cebf174e 0x1b7437684e72222 0x1aac8129029172a) (w 0x13b4119820a8877 0xf24709854101c2 0x338c7a087d681c3 0x1f7450784211ae6))) (q (q (w 0x215c426884f0fde 0x456c13f8bb08467 0x344428f88130f96 0x444411986371f7e) (w 0x4945b0843b01c2 0x3084697811f026a 0x1cc418688f10812 0x256c4ab896712aa)) (q (w 0xf244b08ebf1186 0x16a44ae854b12ca 0x9bc567828112be 0x1aac3e240e182d2) (w 0x259c070861a84df 0x3afc461895b12ae 0x16a44ae83c912c2 0x386567828112be)))) (q (q (q (w 0x21d426386a705bd 0x172c62888c28503 0x125c51a83c912c2 0x2b3c07085b312be) (w 0xb7e3048dd881c3 0x11ea070c0e112d5 0x128c253880109fa 0xf92186c1ab20b6)) (q (w 0x6d4694842122b6 0xb943ab8b328793 0x11ee19887b28877 0x6dc0da817520b5) (w 0x34a4263881322b6 0x152e6888fbf1be6 0x18da30dc153201d 0xb4a3c0c3f30afe))) (q (q (w 0x108c20e830b0432 0x359a3d8cd5b1cca 0x198c33d47c59b82 0x1ba42a686e50722) (w 0x1f5e788891a8cc7 0x1fea28cc5191f4d 0x1eb46bb44d789ae 0x3242421c2730fba)) (q (w 0x189482f48518c4a 0x239488480149153 0x239632a8e349187 0x18d216bc5a505ad) (w 0x15dc1c348f18c22 0x1acc5a64577994e 0x24f61d58112922f 0xa40c081870285))))))) (q (q (q (q (q (q (w 0xd3c60c8b0d1132 0x10248a149558812 0xf3e1e782e492af 0x116a4adc6291a55) (w 0x65c59e495d8bee 0x24de49b80e092bf 0x3bca4b0c3571949 0x112a4b1c35b0756)) (q (w 0x111e1a78f71088e 0x2cfa0b0c1611455 0x16474f444b8d72 0x25962a18abf1c1e) (w 0x1c3c3138ac11505 0x25ae2708dc692cf 0x2b224c1c6271ac9 0x17dc53a4a0187ee))) (q (q (w 0x28d62e3815d1457 0x361a53ac4810965 0x15c25a4abf9b6e 0x188c7f64ac180c6) (w 0x2c2e241869a9593 0x188429790cd0c09 0x14be26484d108fa 0x11442e3809b1d3d)) (q (w 0x15c02a83a49667 0x1ac616a86b0967b 0xcb2515c5b91455 0x23ca06dc29301b6) (w 0x2dac46242938bb6 0x2bae5758018865b 0x18c259fd1031199 0x31d44d04b61a24e)))) (q (q (q (w 0x2e4e7a588f296ef 0xef25cac53f0c9d 0xfcc86a4b9986ce 0x30861f887b8974f) (w 0x21ee1268a9310f5 0x2dd4628d05b1fd5 0x38ac7904c75a016 0x1b84790876a9923)) (q (w 0x291487881b113ea 0x281c74688570efe 0x2132652c6311096 0xfb4653c6312252) (w 0xae43e74d1b8c22 0x1f3442f8fd68573 0xf42695c7cf155a 0x373c40943d19dae))) (q (q (w 0x35b609181ab22b6 0x2d5c6bbc00101c1 0x23c60bc88f09b0b 0x2a6655186e51531) (w 0x20fa551ca4f14b9 0x22d45ff85470d36 0xdd454987e7184e 0x120c2d98c6b07da)) (q (w 0x9345ab8137134a 0x1a6c60688d08d37 0x1a6c6dd89b08d37 0x1a6e4bb844b1392) (w 0x25dc4d28c1311a1 0x1f3c3be8eb0981b 0xfb4606813706ea 0x93434d89bd1362))))) (q (q (q (q (w 0x2694578844b1392 0x2d5c88188d0981b 0x26f43bb90b296af 0x234412691250102) (w 0x2d5c4d883ed1df6 0x112c34d89771392 0x5a44a5469b981a 0x3820b4c9770d36)) (q (w 0x25dc0b4869b9aea 0x2d5e5bb89ae82d3 0x217c3e78e11165d 0xfdc09e8aab06ea) (w 0x150c7194aab849a 0x25f40d283bc96ef 0x1ca431e9082981b 0x3c7c35c86ed0e4e))) (q (q (w 0x3b02609c737159e 0x304c0b44d879476 0x5a2499c6731266 0x30344ba4c139e7a) (w 0x3c4c0d48ecb12e6 0x2c9c49981690e6e 0x2e4e0408b92981b 0x153c5c990190eed)) (q (w 0x2abc765893f12ea 0x25e46098971181a 0x3c4c49989730896 0x23125c9c1690e6e) (w 0x5a44998b9316b2 0x225c42e8b2e82d3 0x16dc6c288c490bb 0x231244bc97912ea)))) (q (q (q (w 0x24ce4ba91390002 0x2cba5c9cd2b06d9 0x6a44168ad910be 0x16142a785cd0ad6) (w 0x2b3c78f88970ca2 0x18b44b9843d164e 0x125c225897902d2 0x2b3c2e183bc912f)) (q (w 0x225c1b3829f164e 0x24ce49980e0981b 0xcbc1c28ac316d9 0x9c41918907171a) (w 0x58c5f284690d16 0x100435c8081122a 0x2b0c4708b029587 0x439430486f50802))) (q (q (w 0x1eec4628dd91e3e 0x38422588971266 0x303a3ddc169181a 0x1eea44bc8c515b2) (w 0x100458147bb8e62 0x5a46ec90e50c12 0x2c9c1db80e107da 0x40523ddc7bb127e)) (q (w 0x25d2470c5310a72 0x24ce3dd89711df2 0x1b5a561cdd902d1 0x2bc44b846b18d62) (w 0x1ae483c4b6d8f76 0x112c31688e10e62 0x16140b487bb12e2 0x22aa470cac31266)))))) (q (q (q (q (q (w 0x23cc49f854703ca 0x38455785e70802 0x2dac39886b921ca 0x25f421685cb118a) (w 0x5a43dd89710896 0x23842668b6d12e6 0x1eee38681e5959e 0x22ae21e824d1531)) (q (w 0x23861f691290eed 0x2045f8804b1fb9 0xc2c84282d29267 0x1fac19c8e950846) (w 0x24cc3d28bb91526 0x48c09988e11aa2 0xb4e0408fa51a3a 0x2dac4d780d71346))) (q (q (w 0x26fc4c48f5d07da 0x1eec22586731292 0x302c0f28b4f01c2 0x268412682d291c3) (w 0x2dac4d98985128e 0x23842d485b307da 0x1bf43dd844b0ce6 0x302c0f28b4f01c2)) (q (w 0x1b9c42e871885a7 0x10f46958fa30dc6 0x9342d983ed1196 0x23044698f53119e) (w 0x1bf43dd844b05a6 0x2d3c07086ff0766 0x29ec45d42d383ca 0x234c68d88ba90bb)))) (q (q (q (w 0x3840b4844b1182 0x1bfc1d987bb169e 0x3b42470c2d303ca 0x23e447784690a3a) (w 0x18241e884ad169a 0x376435c90e51056 0x1bf43dd8169200e 0x12b647081e50dfe)) (q (w 0x2d34234851d1529 0x1ae4872882b07a2 0x5e430886ff03ca 0x5a447084ad05a6) (w 0x44dc73a4169a00e 0x1aec244868a83cb 0x1bcc747913685a7 0x5a20b0c1611d12))) (q (q (w 0x1ed488d41698e62 0xe242168fbf1cca 0xd3c5a343d19ab6 0x12b684a82088913) (w 0x210c44183f50f6d 0x3c9c43188590ea6 0x1e023ddc24d069e 0x5441c2484394d2)) (q (w 0xf1c3c4485986be 0x14161748504878f 0x74430d80890865 0x18cc2048a8a9107) (w 0x7960f28d8091c3 0x116e007913708b5 0xdb46a985050845 0x2a4c507877d0fca))))) (q (q (q (q (w 0x48c3ea87db1412 0x4462282c3ed0266 0x1ddc3ba8a0f140e 0x3d5c023804f036a) (w 0x101c20185050722 0xe2421683ed158a 0x4cc091834f02fe 0x11e3398169053e)) (q (w 0x6c43bb8a930911 0x11e0b4817f008e 0x1df450787ed1af5 0x3662282c3f10eee) (w 0x3a0407049338806 0x22ea023c0471517 0x2b0e0b48a99a126 0x3d4c5674ac5952e))) (q (q (w 0x2552562cac5168f 0x5b44c1495587da 0x2c3408f8f871b7a 0x44b44684b6d8812) (w 0x2c9c1dd88cd158a 0x2f961d488ce958b 0x2f9456283a91e8d 0x11c47b043a99612)) (q (w 0x280c67886150c2e 0xd3c1c4842d18c6 0x233c56183a89613 0x5b444c43a9952e) (w 0x3841f68ae09587 0x3be44654ae19d02 0x38ec4698b5f17cb 0x1cfc418856b086e)))) (q (q (q (w 0x3bbc38c869f0dc2 0x3a0407083ed15c2 0x5a457e8ac50752 0x2e00590e88e7f) (w 0xea61d48ea90e7d 0x1c9c30490111175 0x233c78f86b90dda 0x1cdc76085af1476)) (q (w 0x234489688cd02d2 0xe4a39fc44b11a6 0xe24216838f12c2 0x1b0e3618e98958b) (w 0x1cfc0b48b591889 0x1f5421c8e7695c3 0x2bf62a7898f1612 0x252c7d18e031391))) (q (q (w 0x2722584c169069e 0x3c7c22586510f76 0x1f1c5048d230e8a 0xd3c21f82771612) (w 0x252c4e68389085a 0x26c44de854f02d2 0x2c2649480e08f77 0xfb458447bb8f76)) (q (w 0x172c51d85c30f76 0x2b8439f8acf0b6e 0x1cfe39f8b590752 0x179a3ddc55d2279) (w 0x22ec3158e370a3a 0x18b439886b91bb2 0x196446781690e7e 0x18ac22588d28c57)))))))) (q (q (q (q (q (q (q (w 0x62c2938b088c57 0x5a422589010812 0x112c4df4ae18c56 0x433c0704ae195c2) (w 0x2b8431584091252 0x30360b483a91292 0x1cfc609c40121c9 0x303660688fc98c7)) (q (w 0x18aa591cb2317d9 0x299c4a349299252 0x376423485c30c12 0x2cac1388db5159e) (w 0x9343f28a09140e 0xd3c1f68c19083a 0xea4631892901c2 0x3034570862b0e7e))) (q (q (w 0x2f1c6ec462b82d2 0x1cfe39f8929909a 0x47c1c286f51e3d 0x2e4472f824507ba) (w 0x10f439f8a51149e 0x2d1c315913917ca 0x2c9a39fc62b0b0a 0x5a41c48acf2122)) (q (w 0xea639f862b0752 0x112c56785b711a5 0x251a1d4c62b0752 0x30fa315c945087a) (w 0x2f8c3f2473f9b9a 0x2f1e007907e95c3 0x285a5f2d0070861 0x3b344804bed975a)))) (q (q (q (w 0x5948188f30981b 0x2f8c3ba4c639a86 0x37ac4de4cf19ba2 0x2724000894c9a37) (w 0x2d7c5d981b49a47 0x2e561148b949a87 0x6d45e6830d036d 0xe242168777100a)) (q (w 0x5dc0da430d8102 0x9c419789069aa7 0x165434f868b0daa 0x194420087270cba) (w 0x3c7c35c91070dda 0x16bc4d283a90e62 0x252c18689f90b66 0x269421e85850ce6))) (q (q (w 0x2b3c2d789c90b66 0x38474083a902d2 0x112c56785af1362 0x22d42a39078861b) (w 0x1bb420087271192 0x1cc478f86b9220e 0x5a41d489bd02fe 0x17344de80071296)) (q (w 0x2b3c1d481a9139a 0x110a003c30d0896 0x17140708c61076e 0x350a221c3a9159e) (w 0x153c0bf865d8102 0x179c35d902c8dab 0x15243258f1b0be6 0x2d0410649078452))))) (q (q (q (q (w 0x29bc5a685e718fe 0x241c31c86b9220e 0x83639b85490452 0x341c737903f18a1) (w 0x29446bf8a071f66 0xe2421687770eea 0x153c5af49078a9e 0xc443738dfc9683)) (q (w 0x3cfc3cc87a10daa 0x10f40bf8673026a 0x217c41887dd08e2 0x10b41d48b41105a) (w 0x241c50b81690712 0x1b560b483a90886 0xedc46e820d114d 0x20245ba8c61108a))) (q (q (w 0x374436a858f1072 0x2b3c2e280e1120e 0x10f44eb854f02fe 0x8360b483a90886) (w 0x83434786951ef5 0x2522106c54f0886 0x8344d181a11892 0x2b3c2e280e10752)) (q (w 0x110e62480e0841b 0x1bb439386091819 0xea40b48f1f0d72 0x2b3c2e289a70e6e) (w 0x8344df8443129a 0x1e186844b000e 0x4172106c401220d 0x2040b489af02fe)))) (q (q (q (w 0x2b3c4d885c51342 0x194478f44438752 0x1b5634f8ee28d2b 0x2b143ed877d17d1) (w 0x41b436a865f0492 0x2044d989b70d2a 0x83446488b30a92 0xea40b4817f0e6e)) (q (w 0x26c42e289a1135e 0x110e22189f9159e 0x26c42218c49128d 0x384225830d000e) (w 0xc3635c8d2c800f 0x8342df89a50102 0x5a42d489bd1296 0x2b3c00385bb0752))) (q (q (w 0x1e0708e810e62 0x23ba221ca091589 0x4394003465fa126 0x11a4304868c8d2b) (w 0x1dd41388be31e2e 0x2040bf8d511762 0x1f6c59a8f9a8d1b 0x15a40d891210ed6)) (q (w 0x41342e6877500ee 0x16140bf8f171a5a 0x125c0d48389085a 0x5dc1978c3e8dab) (w 0x40b44778271189a 0x165431386291b6a 0x2b3c07086d51a36 0x1a5420081f70c5a)))))) (q (q (q (q (q (w 0x1cc40b483a91516 0x376430486b90896 0x1a340004595800e 0x1cc422586b90b2a) (w 0x1a54200800701c2 0x2f1a2cac1690752 0xc340b4468d802a 0x204609830d8752)) (q (w 0x83234ac3a9000e 0x148ad830d0e62 0xe2421686731412 0x163cf81690752) (w 0x285c0da812122b5 0x10b440980050eea 0x5a41d4817f0712 0x162ca88dd12a2))) (q (q (w 0x2f7418882df1441 0x285c0da812100de 0x212c3ee877f140e 0x398c0028fbf10ae) (w 0x5fc34a88dd1b9e 0x5a41c4842d0ce6 0x1600383a90b2a 0xea40028e031bd5)) (q (w 0x1624b800701c2 0x142c2844b0001 0x83600380e10752 0x348c6808a511251) (w 0xea431680e10896 0x1c2ca88dd0b0a 0x142d4820d128e 0x36ba002ca8b159e)))) (q (q (q (w 0x3d9c80e88b3065e 0x1cc46ec84010c12 0xe2421686b921ca 0x26dc1d48169000e) (w 0x144d085b3135e 0x1b4652420d959e 0x376420086091a5a 0x268c0bf86b921ca)) (q (w 0x8342df85a9128a 0x1c0b48389085a 0x2b3c0028a8b0752 0x37ac0008e3e841b) (w 0x1c56780e10752 0xb7c8114001800a 0x8341d481690a9e 0x112c0004005800e))) (q (q (w 0x60708e81000a 0x162df85a91345 0x26aa003c4091a5d 0x2522106c9c30b66) (w 0x26ba16fc9450b66 0xc3600289a10b66 0x2baa188ca511b21 0x2dac4d7436586ca)) (q (w 0xea45b580008897 0x1a564fd86368b2b 0x1d4c42f889d1645 0x1b561f6836d0f9a) (w 0x1e660da812322b5 0x23ea3cfcae702d1 0x41a783a91b5a 0x3a543f28a0902d2))))) (q (q (q (q (w 0x16546dd879f0002 0x2f5475c88fc8b2b 0x16541d481690002 0x1e7e8ad81b48b2b) (w 0x155c085821703cd 0x2f6412582351316 0x1ecc3db90d70f06 0x3e3c5038389085a)) (q (w 0x5fc504839104e6 0xd3c51783f5069e 0x79e5b589a08217 0xef41d480470b29) (w 0xd9c0d48389164e 0x61d481690002 0x1812023c3b701c1 0x1324323864d044e))) (q (q (w 0x2d14070416989a2 0xe462fc8ee0846b 0xea61a780011c95 0x1cdc1d48701127d) (w 0xea45238c988753 0x392441e43a98b92 0x11bc2a78b130b1e 0x40b21dbc001129e)) (q (w 0x229c5cf831f0186 0x189430f863d0c7e 0x20ac7298dd1121e 0x1fc45c0835b1742) (w 0x47c09b80e1075a 0x163c41e877f076e 0x153c48687331626 0x44a7846f092e)))) (q (q (q (w 0x17ec5ca43b79182 0x165622a8a9e877b 0x37ba31ec2f91ef1 0x3dcc2bd463f9c8e) (w 0x1e862ad90de8e03 0x47c53e8a171181 0x21160ab8ad28fe3 0x2e3a459ccfb01c1)) (q (w 0x33ca483c27d04fe 0x3045fa80f300b2 0x152c47740f38a32 0x262e534857e9253) (w 0x23024ebc1771091 0x55411a49fb9a5e 0xbcc0138f58846b 0x378c0fe85710e3a))) (q (q (w 0x1e145288a0f0302 0x1f943f38f871412 0x107437186e10e16 0x5643ff80430fa6) (w 0x25444a080e10292 0x44a78409023e 0x450c46e903312a6 0x8d4204811f2066)) (q (w 0x10244fd8409023e 0x58c0704027823e 0xbce81983ed046b 0xbcc204811f13ad) (w 0x39ca4ebc027128e 0x23043f38a7d1526 0x251c17989d7083a 0x9e08f8409004e))))))) (q (q (q (q (q (w 0x5b44c18eab2059 0x156c2d58eaf071e 0x102401388a51292 0x275e4608a0917f2) (w 0x29444eb8b67128d 0x10743f287e7141e 0xbbc48349d78812 0x33ac82386e306aa)) (q (w 0x1f743f78a030812 0x20d4507883d0efe 0x23bc2a7846f1cde 0x44a789511282) (w 0x23024fdc949128e 0x280e4a38b6b1216 0x3ecc7008e4d1bf9 0x24a2517ca5113f2))) (q (q (w 0x28bc494c777109a 0x250431586530df6 0x2514000894f12a2 0x280c0708e071182) (w 0x1cc426c89471df2 0x25444a089288df7 0xf241848bd09253 0x1fbc3ee833b1cca)) (q (w 0x34a46a9885722b6 0x2504477854b02ee 0xf264948a0f12a2 0xa041978fd10f71) (w 0x18c428e84ff0dba 0x14143f688570c6e 0x356c1e4877d0efe 0xeb449f8929141e)))) (q (q (q (w 0x1bec4a68b270d52 0x280c0708e071182 0x25044a38ef9128a 0x2d4439884d912a2) (w 0x241c5e843c98e62 0x21237dc4091a5e 0x6dc0838045003e 0x1e2c0fe81f90362)) (q (w 0x1de471741078efe 0x18c23dcc9490fd2 0x14143c488570c1e 0x100c3f88e630efe) (w 0xc2c487893f02fe 0x1ee420e84230802 0xbcc53e8e431182 0x25244a88941023e))) (q (q (w 0x2b4a3dcc0e10ad2 0x35d449f47f18b7e 0x197e4a480e10cbe 0x5fc494cbc3127d) (w 0xf2432f4a0382da 0x28be23791188cbf 0x34743bd802d1d79 0x3f1c8ad813317de)) (q (w 0x25444a084c71026 0x10aa545c3ed09b2 0x28bc54589e70a3e 0x2514604846f07da) (w 0x10ae000894f0fe2 0x3f1c517d15b17dd 0x18ba575c4c71026 0x2bac3cf462f8c1e))))) (q (q (q (w 0x1dfc52b862f1026 0x3024215889d1136 0x198426c89511282 0x253c3f8894508de) (w 0x35b40da442b8002 0x5cc5454aeb8362 0x1dfc425862f15d6 0x1984215883d140e)) (q (w 0x25043f8894508de 0x44a784d912a2 0x3e0400f87ca8857 0x18c40fe817d02e6) (w 0x21343b981b1036e 0x4bc3a68c050eee 0xfb43a6877682e7 0x10ac08f8e2f02fb))) (q (q (w 0x25444a0817311ba 0xf1a215c3ed09b2 0xc2c305860f05da 0x108c31881fd03f2) (w 0x1f9c4268773083a 0xf1e1f6874d180a 0x23bc4eb8efb127d 0x18be21588c107da)) (q (w 0x18441128e171529 0x50c47781f10202 0x2514279804308de 0x116c3f885830ffe) (w 0x44a781f70bfa 0x157c2b484cd0992 0x23042e1811f1d5e 0x203))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,1121515618521759816),(3,382836206976835604),(5,100065759912069),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(19,756686654705827871),(23,515044718533180521813973803150),(25,567040921078029975302104744073),(26,557138307531822040482724389012),(30,127008962437301),(32,59243416400319521383055493),(35,136901614182452),(37,1261048030455603207),(40,124824173590529663033212935),(57,136345280520215),(66,178283314408939000453610389508),(86,900812294652559497),(87,229261395533906),(89,30528513261090074024615941),(92,1207024624592855044),(95,71334740884036637108084869),(102,4219246330294658315468693994274948),(107,140754200207561),(109,71938096854073946101915783),(112,1474612),(121,569512871704852527901645709457),(125,1878060425019949116),(128,338956632306952447050346977606227906961412),(131,8782461641696320201418901500887056),(132,130857119236286),(133,68627642527023791811712725483641970713),(135,102265387180181),(137,828762948898046100),(139,571997517233665424539738456211),(140,116558702215229),(141,5704687645),(148,123615801299341883471872004),(160,15717068780756244143063044),(161,25388475337673277540712452),(162,279249567927812104),(176,8523368656684803399813),(180,633893310382795286448174653593),(185,2150175604651639207699691780415513),(190,18858024980),(199,136353469243408),(208,64681257979041852273532953),(209,3800421130838347137049),(210,92915846799445),(211,963869838073323654),(221,101717107875892),(241,7969961829224622252167),(242,564565947767651439914572292244),(243,954873076997595161),(244,239478553784129880655393658358516410442643468823085060),(248,66498963579883003948712076),(255,1265563178176782358),(257,467994533489602041545992814728),(258,62870636581021727692275848),(261,66497561681378247422673036),(262,1121515611408220232),(269,10551758312384208519190),(271,3468235600881009205267),(272,1513259508011958288),(281,58657378160545364389959553185092935702),(282,117108525670452),(283,1040449724912705683),(284,16711852185),(285,9445746397715736240273),(288,117110337724468),(289,15369609379),(296,10367534088020646502422),(297,51177306242105847302383458256748167174),(298,732948758531360015135107252228),(309,810742502202318980),(310,1026915284316102788),(311,1153047412648288401),(315,26297162171439285639913479),(320,1010273923920893840564498743340),(321,1860047126156582982),(322,10847144912193109417990),(329,3691661020472519918723026764767257),(331,1040455772629557383),(332,819750800968704134),(333,1035923583082487942),(334,1035927981732978822),(337,3800484190580992712745),(344,9445746394417000456352),(348,1391667815899611209),(358,3579091728799551922196),(359,2150158271677774314972788484948017),(360,1153034218039017645),(361,127008023109798),(363,9445746396066402181280),(365,279256163923689480),(366,12685050031),(367,9187455922191244787752),(368,8782545827966774614567618529796121),(369,11437445230550093021225),(370,102266259734690),(375,1711543788449021997),(376,229251731570733),(377,959359089606369320),(378,130855843766437),(386,15906668685),(390,1121515609998917704),(391,1612345298225864751),(392,126034427787417572067147782),(395,886396201694690895436865437737),(396,1116946039740997687),(397,9261337508718981775522),(398,105016045478050),(399,62871743399174749788635270),(404,8707894651365021622478),(405,16040190086),(406,819738700769837109),(409,3300654586221377625692393813007578311145078788),(412,169328750534692),(413,217728806289454),(425,391842307055493139),(428,1261055727171215367),(434,1017926779175133331),(436,15975119085003753037832),(437,18135842874291025357209612),(440,3468379737509561810964),(446,127008761045158),(447,1117016417478754461),(453,9224335917139552092294),(456,1013428677709635731),(458,1153058960205135974),(461,1117009267901300786),(468,616562147840267807134698774568),(475,41376785364103163225811612043802386472),(478,9445746394416463192209),(483,262472607989702051720683823124),(484,9187446935338458292264),(486,812186592452325402544458235908),(487,1130507421997170850),(488,63145470000277654606856945556307501097),(490,66196658576715274691739783),(491,1121520016770392245),(492,270246217769074719),(495,1819512527668027438),(496,262463237855234218180017823750),(498,1783483730783207455),(499,25501851677),(500,1441321209106374676),(503,175924880678941),(506,1387137825644060713),(510,262474421489161483201370275844),(519,1117010919383703687),(522,1335320),(525,123622995624126564679229460),(530,80273342496835),(531,262470492295739760873408970758),(532,119998505593084561550729220),(533,5050847415729648305715480378015769),(534,1491011),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(541,8338874177855457427618),(543,25692699261630871540932613),(545,1022570511271587882051303555076),(547,31133566480215799031472148),(548,462801633311871894194208710472142482882564),(549,963886874261626905),(560,954875284611965060),(561,564566552341255224669725327508),(562,1026937276696404100),(563,1026937276964839556),(565,3579091736498683846664),(572,465523892287816603229916375061740881362950),(573,14610298719827592052777),(580,169328482099220),(582,1878052727767605274),(584,74960411403106120388247702),(585,1035941177416278150),(586,1035945575865442438),(589,6778363945),(592,12101951365465422479368),(596,71939794170730649035915445),(597,544758000333999643855835906182),(598,4543806984795933870967810870640780),(600,1116992769656283221),(609,446468910588871050542579481069623150059538),(610,193520556679185),(611,15053020595190753755202),(613,923326993851793540),(615,932334193106534532),(617,15302664399),(618,986377388634980484),(619,8043748803320638677191),(625,10478097448975510773780),(626,954816453692547156),(635,1013431976714739913),(640,1612345298024800335),(642,2301997),(644,201218077745198),(645,124825649582289029129879566),(647,11437445226700862644246),(649,7637744768020833730696),(652,126457260597391),(653,53174799168554637821224831493932834841),(659,34088551882774),(662,5679337158002905140103077129609241),(663,9445746393866841956508),(667,8449622213886123122823),(674,8302007721202883371144),(677,7140101458947501073167453675315225),(684,10920936384940078211079),(690,860288146155643045),(691,65289410579971019784634500),(695,841883854657747412419073966085),(699,69219010019235597269770404),(700,125359158239381),(703,114859759184965447629422652),(707,8301971692405998690440),(710,51675888521646776844721681179401773081),(714,569517707961699957207395778693),(716,1117015865104719957),(743,9445759900817433395399),(747,8412688192242479177875),(748,255046176679795873899702566920),(749,262472607915901564626158215193),(751,1878052727767580698),(755,1153052361793077452),(756,127008962617545),(757,9445746396066468855963),(758,1040457423105220809),(759,1013430877135978650),(767,549711271869839665271319838870),(768,123160135106716),(771,1153058408100339896),(780,2951807851951399550984),(781,65287897924442826694860933),(789,7822320299544079278120),(791,5050847415729648305715480378015764),(794,29319919473868719998050326),(798,1031432078687051909),(799,62871005538427247334113413),(800,7785431311701242953865),(811,15436906723),(814,30528513261097221655568406),(815,9187401878996454375464),(816,53332421566534),(817,886458768070675109866157563942),(819,8781681617762845589669),(827,1612356293946564646),(828,247718872306884616),(830,3800421137435417001991),(832,833265998501306502),(833,9445746397716004708497),(836,1013431976714281105),(838,981900731069595794),(841,227056332455986),(842,436893145997950996),(843,7859159753297432559769),(844,15237474523479968129046),(845,16711606324),(846,12581143367518601535526),(851,1639370194458083372),(856,8781677114163687981231),(859,201218077605934),(865,1153048513301045438),(866,58488181990141856815158426107096973356),(869,8523413693781125963953),(874,486444288650395684),(885,841831266384576189692098322438),(893,51509735027124817353774066241252876313),(896,69219120722233432773116110),(902,140754199961769),(905,1117016417478811854),(906,436896998315253785),(907,26297272838396777641328665),(911,1819512527802261548),(913,262463237929012188374643032068),(924,1751936540138848260),(925,193520556646417),(926,1769950938648330244),(927,1000287590564464553949315514390),(928,1121500773102297238),(929,1751958533391613983),(930,1823994134176776196),(931,999917329072046230),(932,1842008532686258180),(933,7748447747163028619411),(934,229252201357332),(935,46733271146516),(936,896314743211597958),(937,3547445),(938,12988021090697735634960),(939,138000387637410),(942,3318029),(943,24483625863555102978187268),(944,7895593803354762059784),(945,3318031),(947,14352044320389790793794),(948,3468379729264097042452),(949,207993875794555023565875363844),(950,21542740062),(951,436893149219569672),(952,212945636025492529259076435972),(953,3514653),(956,3449113),(958,3514649),(959,3547417),(960,940940827135368202111934808093),(961,3318043),(962,3416349),(964,262470492037476332793191841836),(965,3547421),(966,3383583),(968,3514655),(969,3547423),(971,3252517),(972,983009018693486863787871092757),(973,6957121540229313494809244426903618),(975,119996218102232281298157586),(976,1013428127954231497),(979,29319144566484843733590024),(980,1771072098453726347272),(982,3547433),(983,14499618272979467206722),(984,114859759257030737040687127),(985,1783483730447679532),(986,14942340130748496445506),(987,1819512527466643500),(988,5050849894027578749897968250683432),(989,986407079945412756),(990,32038674262801896899411984),(992,1531270608053706825),(994,63145226081519237826628251850025484304),(996,34088551882790),(997,1787965337157812228),(1000,3210116319877456404500),(1001,8187789341),(1003,42539961386370695857134147117394763972),(1006,3547447),(1007,7932928714643804045465),(1008,186923084324932),(1009,80273342496875),(1015,3547457),(1016,9187437928141418635412),(1017,54500376276137908035091755152999235588),(1018,15385413319317783224388),(1019,3318097),(1021,8043748802220925706402),(1022,12987985061900918005828),(1023,756685010740740136),(1027,3449161),(1028,3481929),(1029,3514697),(1031,1026900988382969956),(1032,900800198816596040),(1033,14610298737421724516418),(1034,954843394345042004),(1035,963850593599782998),(1036,819735405523927094),(1037,1035908187637710950),(1040,8191327264457543311495),(1041,684627416702812184),(1044,31133049971391630768594973),(1045,105015642783906),(1047,228700096462856),(1049,3726665689088762912790),(1051,3449175),(1053,77379554463064067738771616),(1055,1008886589873487968),(1056,12618036865013211799574),(1057,940940827135368195514059685917),(1058,7969952819276588228761),(1059,136345280765975),(1060,279256163923705876),(1064,1153045214162182304),(1065,53331683049501),(1066,74960115822792146969419805),(1068,959370086870974611),(1069,14056914436754229215254),(1070,1585350638228398104),(1071,3481957),(1074,954848893111279751),(1076,3481959),(1079,32947139744644019507281964),(1085,1032508491654038715962998825001),(1088,1040455222470844551),(1089,35893435875760034625076810092987433105),(1090,51177427936563469212387987540404125700),(1091,8449581680390435315848),(1092,1031448024021803144),(1093,12685009052),(1094,136354073264332),(1095,1031448023216103557),(1097,2213848007114865426452),(1098,7268841412844082880644),(1099,9187437915487169052696),(1100,279256165937201174),(1103,1116993323170717828),(1106,1396163716932059167),(1108,1153045214430617760),(1109,3726625148993387438100),(1110,77379738921491008106922118),(1111,60150848751903525773131908),(1113,846777896961876020),(1118,5054844777042687893574),(1119,1013427028241260745),(1121,8302007728900404772999),(1123,548888),(1124,279245718563242001),(1132,2150190453584401461496005454520324),(1135,812187196989031197201966637124),(1136,3579091732648782331935),(1138,127008962420909),(1139,126454307012669),(1141,9445746396615218036889),(1144,29319661219451688064376857),(1147,80273342496798),(1155,17614360242809067532637432951517421589),(1157,140754200223897),(1159,1121500773102297223),(1160,454916894383251529),(1161,1031441426146336915),(1163,140751448416367),(1164,125907840344228),(1165,1153052361860325581),(1166,1117016417613095069),(1168,123709823844559),(1169,69521167687169556727668870),(1170,1121514519011123350),(1171,12101528027100852330564),(1172,75262310749052559686025256),(1173,123710025072775),(1174,486422848643457046),(1175,175925887459383),(1176,33551602609416438540681262),(1177,3959873558),(1178,14647097636781151133702),(1179,1130504672009945140),(1180,382851051860205590),(1182,824258247879999636),(1185,6789226075725002719382),(1194,3099300731501848789016),(1195,270246217769017364),(1196,7859069664260307075112),(1197,136354408882380),(1198,8302007727800557142149),(1199,8523368657784918974599),(1200,262463237633895815541051154436),(1201,959367338091905177),(1202,5192866378963204477531896210317472),(1203,544759813907196506535418372228),(1204,262470492037476332793393266734),(1205,4021840607618468773892),(1206,229263542886453),(1207,436896996771749917),(1217,120411020517526),(1219,9445746396616224612497),(1221,14020966692435473743932),(1223,1396163716932083743),(1224,140751448694960),(1225,68916741666347340694462600),(1227,74959156884851884319514646),(1228,68009493665100585403318407),(1229,136903493329049),(1231,136349240836228),(1244,107598198429891477224464425),(1250,21476401329),(1255,4665489063924366819391797042790548),(1264,122406174390860263425384454),(1265,175925887426591),(1266,12618036868861838114889),(1267,12618036870511105556559),(1268,1950085029682266120),(1269,2892057),(1270,18858385502),(1271,828761848849604741),(1272,855785096552554646),(1273,136354543165644),(1274,1540282755446382614),(1275,1711554782625964100),(1276,3416421),(1277,616558824917644891686724501529),(1278,3468379737509561810952),(1279,3579060201952221798408),(1280,169882734207005),(1281,616548849656229528212619862039),(1282,972895731106570438),(1283,3383639),(1284,3383607),(1285,2287643984011888607252),(1286,382836208453279769),(1287,3416445),(1288,59380138115132),(1289,93695551328666361425813529),(1290,130857387319462),(1291,1261055728110739476),(1292,140753462083795),(1293,3468379728164115685401),(1294,2951807853050911178760),(1295,1116976829422428209),(1296,1540282755446104086),(1297,11437373172956055117855),(1298,186922815889428),(1299,100061396803607),(1300,1013428127551529110),(1301,1013427027905683604),(1302,7969952822025367494789),(1303,983009018693486863787871059973),(1304,31133049917337438513209366),(1305,1612349146651205702),(1306,8301994212603360354457),(1307,119302649348120),(1308,119307280056392),(1309,119303454654488),(1310,8117540287063797440665),(1311,74957311917710536981536821),(1312,187479550820400),(1313,262472003637517751443241058334),(1314,436900846740586518),(1315,101715093651496),(1316,3449141),(1317,31133049917346786107006998),(1318,2548021),(1319,1878056575655551012),(1320,3416405),(1321,436900846606368788),(1322,1040457422434017446),(1323,3514721),(1324,2892097),(1325,279256165802983460),(1326,228704928907344),(1327,1117003217700716560),(1328,9150544413602230616196),(1329,25692699239116720285319180),(1330,3800484190580992712726),(1331,1540282755446382662),(1332,25502113852),(1333,8191327264457543041159),(1334,486435494503555101),(1335,127008694206640),(1336,2287666510257906286612),(1337,170979897286676),(1338,7969930302377963323527),(1339,1860020734655873062),(1340,1013420430231543944),(1341,193520556761119),(1342,6198795141428650868776),(1343,9224371938238915772578),(1344,959370087072440467),(1345,7933005284632488460420),(1346,990910129817165977),(1347,109963377180735),(1348,69823399128566814393819289),(1350,31133418915284153847300127),(1351,9150490364358582894632),(1352,105015844151461),(1353,3416373),(1354,3579091736498750930966),(1355,16711491737),(1356,684600475513184280),(1357,119310501748822),(1358,119307279974472),(1359,69521204585161854402232454),(1360,114851937815019989032730644),(1361,30528956037004785900658724),(1362,436895898468384788),(1363,7969952819276588228755),(1364,8449568153646822473861),(1365,3726625146244608368669),(1366,3514709),(1367,140754199945385),(1368,13134545706772720951337),(1369,3383655),(1370,2941285),(1371,67103352950426848959185046),(1372,255046176163273525740431646761),(1373,968373436022988947),(1374,1153052361793077445),(1375,7140250064340820585500926894350356),(1376,7969930299079092658311),(1377,680077632620388402),(1378,767554863178799545422083964932),(1379,3800358072196891090951),(1380,9445746393865231106210),(1381,3121509),(1382,549472143445098516),(1383,2040024),(1384,1017935026518900883),(1385,7969952819276588228756),(1386,64987179116064012466552977),(1387,9187433413538822389784),(1388,1121498015665127448),(1389,27649359932),(1390,30240126844959),(1391,483359),(1392,11843201546976181542934),(1393,57729159694451596352421896),(1394,1445681871416754184),(1395,116553870204983),(1396,1031448573777617060),(1398,972890232944361608),(1399,972894631259349128),(1400,16711852233),(1401,1589817401732931613),(1402,93700975464149376611794982),(1403,436900846740488214),(1404,436900846740586566),(1405,684600476050317336),(1406,262469585601352524755626270751),(1407,569519521387309359252769267859),(1408,1153040266292764879),(1409,53332622688316),(1410,21475229725),(1411,3579091732649990455304),(1412,16711360564),(1413,8523368657784785150085),(1414,279256165802983444),(1415,83568722632727),(1416,900803498021822473),(1418,25503309946),(1419,3449129),(1420,208923115077692),(1421,436896997308858399),(1422,67076719624252),(1423,67076719509564),(1424,1387141674270367780),(1426,828762948898160788),(1427,2039992),(1428,1535771458297954312),(1429,1396149973036736550),(1430,13825794191),(1431,13134536697924198768681),(1432,77380439942808953041780761),(1433,1013422629590343813),(1434,3514711),(1435,2810167),(1436,30238650376217),(1437,10920927384338698674214),(1438,855785096552194183),(1439,1121512867729408024),(1441,140753461969005),(1443,136894969708568),(1444,9445804942310728138925),(1445,67077457559612),(1446,140753461969069),(1447,140754199961781),(1448,140754200223957),(1449,3468379737511575330847),(1450,31133049917338539434254358),(1451,75264044950195159594098772),(1452,16711950489),(1453,175925551685661),(1454,12101424440460527869977),(1455,1531279404348096585),(1456,436900844928409636),(1457,4501460464282242719804),(1458,1396252227618095129),(1459,1711554781082255380),(1460,12101501009351378804744),(1461,5704687641),(1462,304928894278292546707957948360504761532447),(1463,1261048030589820948),(1464,1261030437330010129),(1465,1017933926738911410),(1467,77379554463057470266015880),(1468,7859209291242790887558),(1469,21476286526),(1470,186926976639044),(1471,846777897297813668),(1473,436893149219553288),(1474,1153058408234655928),(1475,810740297608003609),(1476,8301958159064376705157),(1477,1013422626637553797),(1478,851279847053607069),(1480,229253879201852),(1481,30528513220557678989164580),(1483,26296350433634148675690504),(1484,833265997897203765),(1485,7379400274594278998037),(1486,968391031363379333),(1488,828761849185280148),(1489,14942159953224739758086),(1490,11474370266437979136041),(1491,27985281053),(1492,1121499673590669476),(1493,28412966764657727445843988),(1494,18858385488),(1495,25503424620),(1496,2287643984011888607240),(1497,2793753),(1498,3136315801445440061448),(1499,3726548580652896616489),(1500,3481897),(1501,7248150557),(1502,7748434234164989026331),(1503,3210116313280386637844),(1504,56829324605287432133439569433671221335),(1506,382851049981132820),(1508,25502367773),(1509,5608247095405817815064),(1510,1261038134985170951),(1511,2629913),(1512,1396146123605008409),(1513,9445746397715736666272),(1514,117651435364375),(1515,3984960646211910934569),(1517,30528070408622419048865812),(1519,11437445226701668032534),(1520,1031448573777313925),(1521,15237402456538739040278),(1522,1040440925128540292),(1523,2693494877130267500566),(1525,27985395820),(1526,3579060207451390550036),(1528,10920927384338228887560),(1529,900767759061950487),(1530,62870636653085369849487502),(1531,819708464871432246),(1532,25501859891),(1533,229253879078941),(1534,8449599696438547423365),(1535,972888033719361671),(1536,89464237222577360865640473),(1537,1126024165952250003),(1538,235299515310100),(1539,436889300056219665),(1540,12618036865012607426579),(1541,7181353014),(1543,136903493353625),(1544,136902688047257),(1546,255046176679795866753950859272),(1547,1396146124611698719),(1548,34088417640484),(1549,436896997308620822),(1550,9187491968584946090036),(1551,999917329071923353),(1552,1842030525804920878),(1553,436896998114246687),(1554,68912572197726342016024649),(1555,175925887311889),(1556,55617266207344130883035289),(1557,69218862224589580804358277),(1558,136903694655641),(1559,3579060207452397428767),(1560,7047484998006233858196),(1561,8302007727800288780421),(1562,11363649245956488470569),(1563,8412165710906445676599),(1564,3984951630218375274556),(1565,140754200207513),(1566,26296424243129542303277076),(1567,279253416688271382),(1568,140754200305865),(1569,1771072099553237975048),(1570,123151745278007),(1571,972895731307806868),(1573,47834460495901),(1574,140753461944496),(1575,10920801280799883444249),(1577,1612349146651058246),(1578,15237506057473788264470),(1579,1531271707766267929),(1580,136904298913976),(1581,68010047252095123510665352),(1582,2150128559605231334346751075393563),(1583,569519521424225367597751271558),(1585,8117540287062052610181),(1586,117657945956485),(1587,7969822190145161576581),(1588,120410953269398),(1589,972895730301067411),(1590,1117010917370028164),(1591,8302003222551192674454),(1592,423386199433068564),(1593,900799093062967305),(1594,3657466507238176405808966495660835705779855381),(1595,136904298799288),(1596,2941269),(1597,896317493198864519),(1598,1035941177416278183),(1599,1153035866635477154),(1600,7969822193993922060423),(1601,3800421139085892173844),(1602,65288783476258500376731781),(1603,186922815889476),(1604,196264503443464),(1605,10478160494420545478676),(1606,9887797135016103903245),(1607,1265619802891370516),(1608,436900846740152342),(1609,9445746394417134690464),(1610,65289410679057909577621637),(1611,1071983720074371111),(1612,136904298922168),(1613,8449626715836416032917),(1614,1013431976379195542),(1615,1035945576267300947),(1616,1445703312832929799),(1617,7969952822025031950489),(1618,240188780588155452105884352518),(1619,3726679203734257836073),(1620,1022418282630906004),(1621,968391031027835033),(1622,1153052361591693488),(1623,47189743978921096183509524786616369169),(1624,8302021240249378193558),(1625,1013428677844189334),(1626,255041945254959779763485745174),(1627,1878056576058302537),(1628,127007486189734),(1629,72241804080033096134967464),(1630,828762948898250902),(1631,68916926151808524284928198),(1632,1013428677844287638),(1633,117659959222405),(1634,9445804941212290506950),(1635,636369190424472543453699539080),(1636,9187455929888497270838),(1637,6789226077374270161046),(1638,8301827554674377588872),(1639,13208332683068834390054),(1640,1391626030229389320),(1641,3136252751050656874504),(1642,125909249663177),(1643,123622995615123215393153049),(1644,7969952822022145908869),(1645,8523409190730717003911),(1646,175924612145169),(1647,1153043563149623458),(1648,109961632350269),(1649,11438134369258574372886),(1650,29058646064),(1651,1130533264211607716),(1652,125355601207437),(1653,1396163716931960863),(1654,1117003218775326857),(1655,1031448572972146821),(1656,215423632314687558549367865361),(1657,1035942826683719814),(1658,136343133036567),(1659,1445681871416770596),(1660,6493974569610130817105),(1662,1013430327178879126),(1663,32039670540121858879045636),(1664,12544240880419002884121),(1665,382843353399738388),(1666,382843353399721992),(1667,12544240881519320178708),(1668,3800308532600855928854),(1669,25502253107),(1670,14647012062339038109700),(1671,13208364209366676987945),(1672,193520556793887),(1673,193530690281559),(1674,124831036734132739109339158),(1675,228715062370391),(1676,972894630655205523),(1678,2213847999418284015624),(1679,69823657410009289765077124),(1680,64382089111547529435299997),(1682,1396149973036507155),(1683,1531270605033340933),(1684,1261054626988498963),(1685,1391667815899537444),(1687,3136225745946171088916),(1688,1616814808764809224),(1689,16643514423),(1690,175925014814737),(1691,13208332681418425950249),(1692,13208332683067693391913),(1693,65289669037080275546341511),(1694,13208332683068297371689),(1695,8117540287063797440669),(1696,972895731106570441),(1698,3468379745755899019284),(1699,62870636594536924620849285),(1700,99135643833552435346219033),(1701,1008928926910300366),(1702,62871559003799854209179781),(1703,119996218156275477900419097),(1704,1261048030589820950),(1705,1261038134314082312),(1706,62871780364736985262334088),(1707,3113067),(1708,8117535783463566090397),(1709,3113019),(1710,8523368657784785150088),(1711,16644276285),(1712,824256598410518567),(1713,136354073288905),(1714,999919528296767638),(1715,262470492148165809933201719312),(1716,999917329072070806),(1717,1531270608053313561),(1719,3948067158065498464297),(1720,53332622671920),(1721,1396146124343336982),(1723,8412152194057900466201),(1724,6899911046515666501794),(1726,208913987674157),(1727,229254953082957),(1728,68916741670855888258367620),(1729,3726481016211514793992),(1731,1121520008716419096),(1732,208915397386285),(1733,13209454080476299665487),(1735,1603340847884836932),(1736,102762605759835960454053894),(1737,127008761372873),(1738,8449599695888791535749),(1739,905332389907144840),(1740,34088820334614),(1741,968375087236694163),(1742,108312969494662),(1743,1391748630138003476),(1744,21475319839),(1745,1603336999258398793),(1746,1333088032240345093),(1747,99139185689483229163495449),(1748,137454457438398),(1749,123709487784081),(1750,1396146124410314777),(1752,138004683088038),(1753,1771072098453726330888),(1754,15503769766),(1756,1878056575655616589),(1757,16711868629),(1758,67707889651730002742575252),(1759,1116922946707988488),(1760,1711554781082427469),(1761,110629920827419988448559150),(1762,269902968788186869195566759980),(1764,46733808091196),(1765,8449622214436684669076),(1766,1819512527466668073),(1767,436896997912944662),(1768,1261048029516054545),(1770,67103352950441142543122578),(1771,136343133069337),(1773,2941239),(1774,74956610819820951410253844),(1775,1878047779361161236),(1776,2693503890926592098321),(1777,1396172513025081391),(1778,2287666507508657471496),(1779,421967749342211455522458759613479662010372),(1780,3456759802610970293228846808983953707041439748),(1782,15089733919008555704326),(1784,21475205137),(1785,1585320400450560031),(1786,127006881923171),(1787,120411020517574),(1788,229253879136276),(1789,1585320399376474135),(1790,881501563282706316697627066372),(1791,15503999174),(1794,1076486768202145926),(1795,1153058408234393753),(1796,1585320401457192977),(1797,59485103001829779119350833546369769476),(1798,3579060197555785949209),(1799,1035950524204638342),(1802,136904298659993),(1804,65288783485265699161669767),(1805,3800466180030908219465),(1806,8191322758109136871577),(1807,53332622860348),(1808,65289927250955564112724121),(1809,69218862422775455957721223),(1810,436896998113927190),(1811,1013427027301343385),(1812,17614238573113873849913672600012554271),(1814,436900846740406294),(1816,140754200109209),(1818,125909249466541),(1820,129757876101284),(1822,972895731307823254),(1824,13208620914545437368393),(1826,12618036868861838041110),(1827,102266460979345),(1831,792313664997628419433094840351),(1832,1544791303614152742),(1833,77379443638467942919012514),(1834,1031448024424554697),(1835,1035925232349929606),(1836,1153051262080065712),(1837,8449437547608159789189),(1838,7969961830873688367239),(1840,238710573406298120),(1841,53332421566486),(1842,25503989805),(1843,9445746397715736633504),(1844,9445746397715669524640),(1845,1531276106215890964),(1846,1860047126156558374),(1847,12617964804669589348377),(1848,1126026915805282482),(1849,1387141674270367764),(1850,990910679573217413),(1852,2213857015963387609108),(1853,140752992321747),(1854,8449626707038980866180),(1855,175925551824927),(1857,436896998114123807),(1858,1013430326977274009),(1859,9445746397716005183689),(1860,8117540287063193264261),(1861,8449559153044570308740),(1863,127008761307337),(1864,8449455562006065258644),(1865,140754267463902),(1866,21475344437),(1867,8376890211578125316253144548843529),(1869,140752589545662),(1870,1387155418031472669),(1871,1013428676904648840),(1872,127008694149296),(1873,954862087519248519),(1874,8449581680390569533588),(1875,123709488275606),(1877,972895731106570390),(1878,7822077086474583842841),(1879,972894631594926228),(1881,1031424932129742981),(1882,1040450275608510671),(1883,115154243088435036375621705),(1884,30240126787606),(1885,175926021529617),(1888,16711950552),(1889,7933005276386017091719),(1890,999917878962176135),(1891,8191327264457945718919),(1892,170978085101599),(1893,16711950551),(1894,28412966823205623187103769),(1895,1396214294936739878),(1897,77379554490088964775714969),(1898,1333105624627838993),(1900,436900846740611092),(1901,972891332455989384),(1902,1130525566757953671),(1903,9445746396616225120464),(1904,990910679572783251),(1907,1071983719337238694),(1908,17614360255194815450199064448174727207),(1909,7563957791726800871560),(1910,69521425968616984666554568),(1911,25502253109),(1912,8449599694789079015572),(1913,7859141737249454194841),(1914,65289927187904617560219783),(1916,16711868617),(1917,136903493345433),(1918,175934679687228),(1919,65289927187903518518485139),(1920,262470492369558262365773406226),(1921,262474118076966323544475885574),(1922,8080498149338322731155),(1923,1387155418165714973),(1924,972894631259168916),(1925,9445746396616225054880),(1926,1013428127752831126),(1927,421967749342159458715783104809592705564676),(1928,72241804197143180798927044),(1929,140754200305877),(1930,15089819494550180372486),(1931,15237433991081979469849),(1932,1013428126947401881),(1933,9445746397714998100125),(1934,1540281106178498585),(1936,67076719624221),(1937,31133418915280303409061913),(1938,15717068780757343856017412),(1939,13134536697925339783204),(1940,26296055177628833498177540),(1941,8301827550826086908040),(1942,127008962699465),(1943,1261030437329993745),(1945,436896998113927193),(1946,1116994424628510761),(1947,1031442526463664276),(1949,16711753881),(1950,16711950537),(1951,14942245541958624911366),(1953,999917878961578119),(1954,1071983720075501775),(1956,1022438075987951764),(1957,1261055726500126728),(1958,140753326710833),(1959,119311306506264),(1960,71335072920924164893999236),(1961,1121515609998917656),(1962,1116979029519540358),(1964,262463237744553761983627837444),(1965,8781690611767021191318),(1966,8412679160296561352741),(1967,810733705035423879),(1969,3209981193195327004680),(1970,7416370328338242347144),(1972,14906410421716219519017),(1973,436889297707237393),(1974,120410952876103),(1975,999917878961954963),(1977,1031444175731146949),(1978,824258249356419222),(1979,67103352950413652806238343),(1980,1062975419295572101),(1982,1031427681043259561),(1983,7859249834636969451655),(1984,119687567288493311217205314),(1985,15503991003),(1986,9224444015624163000482),(1987,270246217567690774),(1988,10957820880733260390441),(1989,990909029500002437),(1990,1022421581635739802),(1991,11437373172956055117849),(1992,13134536681430517702697),(1993,10920927384338698674184),(1994,11437445230550093045801),(1995,1480744659223180397313852478398470),(1996,9187487472685860585624),(1998,936859236699774985),(1999,65289927187904618030112904),(2000,77379554490085665703985309),(2001,11363649245956354228265),(2002,24741763383304),(2004,9187546020579789816004),(2005,1261038133911388179),(2006,8486186851289075605528),(2007,1396149973305188390),(2008,436896998315253782),(2009,1531279404750774345),(2010,487301963791058876397327476192998517260292),(2011,262463237744567271133242507268),(2012,14906410421716219543593),(2013,1333121018059104264),(2014,13134536697925339521029),(2015,193520556679241),(2016,12130544221903226470881691335905116169),(2017,116561655931021),(2019,15089828501747556081668),(2020,14499438108649850052614),(2021,12101519029247312207942),(2022,1441185969645920293),(2023,15238046488879988138039),(2025,14647106643980540108804),(2026,435579043897361968613270922093486078681105),(2028,8302025743299115630788),(2029,1878056575655624781),(2031,25502253115),(2032,1441184869329002535),(2033,25502244917),(2034,1387137824704405529),(2035,11363649242107258052628),(2038,1153043562679861410),(2039,122113314174700370147098665),(2040,1116946039740973081),(2041,9445746397714729664665),(2042,9150616485492067344532),(2043,8117504253867792375948),(2044,824258248752439446),(2045,1387137825308483604),(2046,1013420430366113945),(2047,15504023750),(2048,9445746396615218012313),(2049,140754267463870),(2050,14021164861263834480684),(2051,1892515),(2052,15504023718),(2053,12101455965657785245703),(2054,13208364209364596613161),(2057,6198808653876867432469),(2059,8117504253867792375965),(2061,11843233081519421972505),(2063,1153045213155295407),(2064,1261054628464893974),(2067,1031448572972007557),(2069,9445854479157916598344),(2070,981897982156013608),(2071,1711537187218432036),(2072,990910679572848773),(2073,92369446215720),(2074,8264952076524132671509),(2075,8449626720235536687237),(2076,12617964804669790478343),(2077,1603338098971279396),(2078,810733705034899477),(2080,14906410421716353761321),(2081,1040457422299799716),(2082,2150098843603495085129571208699910),(2083,1261055726500126740),(2084,9445804944510355316898),(2085,1153058958460182727),(2087,101166009729078),(2088,6678405983748827086872),(2090,89462466222551896017911816),(2091,1117002668414541833),(2092,125909249589285),(2093,15089819494548301324294),(2096,10330568534579856269337),(2097,84633957858852359148658713),(2098,1116978479696093205),(2099,108202661339699891323461673),(2100,136345952182359),(2101,1022613434336321741398120587289),(2102,13134536697924534214661),(2103,3210003715043230949396),(2104,1126024165750923445),(2105,3800421130838347161625),(2106,3800421132487614603289),(2107,6641530511650326749316),(2109,8486511133003174191143),(2110,1153058408100192409),(2112,12618036865012607639574),(2114,262463237929012188375112933380),(2115,262470492037476332793191866409),(2116,1002763471934451529142858489922),(2118,175925551816745),(2119,1333156204310241297),(2121,53332152868895),(2124,1585359434321420328),(2125,65289669010057028514816145),(2126,7859249834636835233937),(2127,8449568167941815607444),(2129,1261037035473543173),(2130,13208364209366677250127),(2131,11363649258601207734313),(2132,1010191112170163810792387452994),(2133,1783634366761910316),(2134,14647012049144898576388),(2135,125908377215139),(2136,99135717629532080812924953),(2138,972891882211803271),(2139,119860794826885),(2140,25388475337674377253666820),(2141,554657587691292767194385293337),(2142,1013428677844287623),(2143,8301994215351803682964),(2144,3800452665380647936007),(2145,10331293683941938372633),(2146,8302030245798761529416),(2147,7969961828674866561157),(2148,229256362557493),(2149,127008962699471),(2150,1013431976379195590),(2152,12545173125540996358164),(2153,136904298897592),(2154,27985281084),(2156,279245719435616264),(2157,16778936483),(2158,7342659925882862485639),(2159,1013428127752904905),(2160,89464237222577361268318233),(2161,9445795929614452318384),(2163,1022439175701061830),(2165,194069506760709),(2166,1062975420436652196),(2167,127008761372879),(2168,153933305790469),(2169,463918594066161671),(2170,68623484620678665768290967861343100994),(2171,65289853400927223210385541),(2172,15504023687),(2173,841883855432524203454439301140),(2174,60150848751905175040630933),(2175,968374535534575763),(2176,828762948898177174),(2177,16711606425),(2178,136904298651801),(2181,963853893275656326),(2182,123709487784083),(2183,127007083225174),(2185,16711868569),(2186,255046176679795871702692831273),(2189,122113314174698170788184105),(2190,7969952822025367265413),(2192,51509349614293674749765282574907785220),(2193,136904298897609),(2194,229252201357348),(2196,1878056573977665577),(2197,436893145997950984),(2198,16711950549),(2199,567041827846181653771925487748),(2202,8523427206229543993549),(2203,995412629462950021),(2204,136903627546777),(2208,990910679572979859),(2210,123160135065756),(2213,1531279404348022835),(2215,2924897),(2218,1333088032240312328),(2219,1153047412447191216),(2220,7748474768760792842387),(2221,14647043593583743614985),(2222,999917329072046233),(2223,1040457422366949576),(2224,262474421489152474352848510994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6457c846f010d 0x21e3e587391f02 0x1fbc507884b0f01 0x183c41e8835140e) (w 0x1143308af90b1e 0x2374093808708ee 0x84757854d0202 0x25444a0862f023e)) (q (w 0x170c000894f09b2 0x23ba043c42b1182 0x3c82080c3ed1636 0x4041fe87090c16) (w 0x253c4a881270272 0x43d440141018002 0x11bc4a686610946 0x160c4a2843708b2))) (q (q (w 0x40446e85fd0fe2 0x250408f8eaf0a9a 0x170c000894f09b2 0x18bc043842b1182) (w 0x21e1e4865f1292 0x3a0c0b68113127d 0x291c47781019c4a 0x21c4a3854f01c2)) (q (w 0xff2215c3c91292 0x184458d8b1d0e12 0x1d3c095813f11de 0x13644a8842b07da) (w 0x21c4a38001129e 0x14aa215c3c91292 0x6d431b915b00d2 0x281c40f877f1096)))) (q (q (q (w 0x1f2c2c787af107a 0x4941fe860f1f02 0x2f147318a45026a 0x10ac4608b871406) (w 0x253c26c89511282 0x21c4a3854f0002 0x4262034c3c91292 0x25245128a51109a)) (q (w 0x116e0aa80e08857 0x1d3a279c11f0855 0x13cc034452b87da 0x1a61e48087128e) (w 0x55446e90331085 0x226c4f3852b01c2 0x2ab43f78a07109a 0x2894418882714a2))) (q (q (w 0x44a789410a9e 0x137c0fe4087823e 0x301442687730c6e 0x55c46e83c70e9a) (w 0x21c4a38a7d05e6 0x21e08f89511282 0x65c75586272059 0x251c2ad89591d8a)) (q (w 0x40b43148ec682ab 0x5243ff81971306 0x55429580e102b2 0x1a404389490b6e) (w 0x1d040704087823e 0x212449f8bab0802 0x25240bc80270c22 0x47c215894705e6))))) (q (q (q (q (w 0x1314083889c82ab 0x1f9c42687811f7e 0x41e0b9874d0982 0x1ee20aac15511dd) (w 0x41c0fe863709be 0xbcc4a489511282 0x1e1408f842b128e 0x23743bf88570eee)) (q (w 0x3843dc8163097e 0x47c215894702fa 0x6c40b68154820f 0x1dc2083c11f020e) (w 0xf8c3f7879303d2 0x43ac2a9855107e2 0x18c45298b0310ae 0x1fbc5bd820482ab))) (q (q (w 0x15b481688310a6a 0x18242d1854d0ac2 0x15c02d81f702aa 0xa6c021886518f6) (w 0xd6c2009101197a 0x25041c48741075a 0x161408f800112a2 0x23044a38b87020e)) (q (w 0x9c477415582da 0x3dac4538155127e 0x16a42c282df023e 0x21c4608107159e) (w 0x37145f5402780d2 0x18ac28f87770a0a 0x1a540d886e10aa2 0x25040138bc51a06)))) (q (q (q (w 0xb7c2d9811f12a2 0x2b3c2d489470b0a 0x9e04388c1020e 0x9c21c85251549) (w 0x2b3c2d482df128e 0x21c46081070b0a 0x44e40704027823e 0x21e61680e080d3)) (q (w 0xeb41ad8ba11fd9 0x282437d41078e62 0x152c0aac7750a0a 0x24fc49984090466) (w 0x25040b68597020e 0x1cc45c3890d12a2 0x552083c001129e 0x5560bb84091b32))) (q (q (w 0x1f745078e650df5 0x152c42b884d0fde 0x10240bb8d9902aa 0x2b3c083892902ab) (w 0x44a789511282 0x23044778947170e 0x3be401389452226 0x13443138eec820f)) (q (w 0x41e6dd810682c7 0x3820b9c99b01c1 0x387c57c417d86be 0x8165238c0e83d3) (w 0xf92119c7091639 0x2c0c6b88b6105d2 0x38940c4893507da 0x2b6216fc52b0a9e)))))) (q (q (q (q (q (w 0x153c38a81011d06 0x8144a3410181c2 0x11dc65241018202 0x2304501861115ee) (w 0x253c4a080e10202 0x387c79941018002 0xbce30883ed040b 0x251c17982391181)) (q (w 0x23bc308810105be 0x41c4a4894112a2 0x1b8c5864027804e 0x2572080c3eb0fa6) (w 0x2d52083c5bd02b6 0xdec16342df8316 0x22745b342f38586 0x1e2c0fe435f9062))) (q (q (w 0xfec07043c786be 0x98e13180e08793 0x38212bc25701c1 0xe0c07043b98772) (w 0xfee4f780e08707 0x382215c9f101c1 0xeb407043818702 0x5760ae80e0875b)) (q (w 0x3821c2c38501c1 0xd9c0b34387870e 0x57e0af80e082cf 0x3820b5c36702d5) (w 0x524070414d829a 0x5460a880e08293 0x3820acc15901c1 0x594070437986f2)))) (q (q (q (w 0xdee1bd80e082cb 0x3821dac3b501c1 0xeac070425d84ba 0xd6e1ad80e08757) (w 0x3821aec35d01c1 0x97c07043f987f2 0x99613280e084bf 0xf02134c26901c1)) (q (w 0xd9c13543c186ce 0xdde1bb80e084d7 0x38225fca3d01c1 0x2dfc07044c1955e) (w 0x165e5d480e089e7 0x382315cb8d01c1 0x328c070462f969e 0x1a5665580e08cbf))) (q (q (w 0x38237dcba101c1 0x332c07047419862 0x1d6664280e08e9f 0x3823b8cca901c1) (w 0x175c07041a7834e 0x1e0651680e08baf 0x3823c9cd2101c1 0x356407047b9921e)) (q (w 0x1ffe74880e08fe3 0x38240fcabb01c1 0x381c07048439cb6 0x229e77980e090cb) (w 0x38216ec36705b9 0xd9c745474b8e96 0x24365ce80e091df 0x382487cb2501c1))))) (q (q (q (q (w 0x12ac0704929950a 0x250677f80e08957 0x3a8a4a6cb7901c1 0x3dd4070495986ce) (w 0x266e75980e092bb 0x40d24ebcff901c1 0xd9c81e49ef86ce 0x280e82880e093e3)) (q (w 0x382516cf7d01c1 0x3fd40704a3d9852 0x29f667780e0948b 0x41da542c3671cf9) (w 0x1a5c0704a8b86ce 0x2a968a080e08d2f 0x382105c3670415 0x34640704aafa0e2))) (q (q (w 0x2a0654080e09577 0xe6a1ebc3d701c1 0x44c070439b86ce 0x2bae71a80e08227) (w 0x3d7a1eac36707a9 0x2aa40704af786ce 0xf601e80e09553 0x382589ce8501c1)) (q (w 0x440407044a98952 0xce1b380329647 0x382592d0fd01c1 0x258c0704b41a1ee) (w 0x24f649e80e092c7 0x3822bbc57701c1 0xd9c897485990b2 0x28d651a80e086cf)))) (q (q (q (w 0x382472c8e501c1 0x318c07047f58fea 0x2d3e69f80e0968b 0x26d2070c2f301c1) (w 0x58a179c9bb0002 0x62c75c4b678b62 0x2de632a902696eb 0x2dee061844f09f1)) (q (w 0x19c2020c1530081 0x54e35486dd09ce 0x1be6388835d0df1 0xe125bfc5ad1ab9) (w 0x1ce21fcc35d07f2 0x7ca5c0c79503ba 0xfdc61e41f38bca 0x188c73445e5827a))) (q (q (w 0x16942ad8700970f 0x2e363b8866c8e03 0x25fc13c8d311a6d 0xd62de8034971f) (w 0x30825b7cb6f1359 0x3a245304b9587c6 0x187c2f9868894c3 0x363c5658aa0973b)) (q (w 0x156c2d38d409543 0x2e7e1d5842a9597 0x3c825d0c1791921 0x2e844844ba98dc2) (w 0x16b43118f6e9743 0x2f1e2ad88be9787 0x2f662ad85ad1ce9 0x2f645eececb133d))))))) (q (q (q (q (q (q (w 0x2f0c2d6855b03c6 0x33f426b859e83c7 0x16b486f88c3033e 0x28a4658801489af) (w 0x135a461c4850b5a 0x78e5e381e30ab6 0x4345148cfd0031 0x4360f18bc70b5a)) (q (w 0x15ec21781971185 0x6a47c5814b082a 0x4345e3855b0b5a 0x4362ad85ad0afa) (w 0x43476587a10e25 0xe343738d36821b 0x189c39341e39566 0x1cdc43244d78e1e))) (q (q (w 0x21960cc893c8f43 0x230e5498a5121a1 0x132426886051e15 0xd3c1f588989453) (w 0x125c1868ace9787 0x2f6612f8670978f 0x18c4292860d0f69 0x42dc25e4be98c6e)) (q (w 0x2fbe60b88fc97d7 0x2fba555c43d1555 0x2a5c4e34bef8faa 0x30365f48dcc952f) (w 0x452a607d10312e9 0x34ac430836d155a 0x26bc4d189b91827 0x27041d9907d1822)))) (q (q (q (w 0x1cc454b89490002 0x100c18b4c17938e 0x1f1c5048ab31656 0x9e45eb8c350d46) (w 0x3d7460b8975062f 0x271c00089c1137e 0x2cae54b83ed1292 0x25b61f6896d1721)) (q (w 0x6a45678f5317de 0x2a5c4a482791656 0x303c4e380011382 0x2c244e34a97938e) (w 0x5f41c04a97952e 0x2f5e22d81d89657 0x221a5f7c157213d 0x244c85786410b82))) (q (q (w 0x303e2748602910f 0x1a3260bc3f70e99 0x19a425c84eb0a1a 0x157437985c108a6) (w 0x221c48990af0c82 0x305c3088a5c89d7 0x19064e888e91212 0x12f4259808f0861)) (q (w 0x12e40528a84910f 0x244c8578431086a 0x13ac88e84530cbe 0x17045674a5d8b82) (w 0x2a5c08f8640950b 0x23c25c8485150a 0x3a945f7865f14ba 0x447444385430a3a))))) (q (q (q (q (w 0x114c48985c109d6 0x1b3439344eba15e 0xfdc5cb46418d8e 0xe8c46d88e912fe) (w 0x91415e82b50e06 0x19c275864121da 0x15a45e389c68c83 0x4442d086410cbf)) (q (w 0xc40b380a71516 0x15742f085e31d4a 0x13a42a185470c06 0x13ac22984b90966) (w 0x193407886da8223 0xc40198ea489d3 0x135a019c453013a 0x12f433886c70d9a))) (q (q (w 0x114c018803b17d6 0x2a2c2ce403b9e6e 0x156c79b84eb0076 0x190610981ac8077) (w 0x1e1c3be81f90202 0x24247f28a490f9e 0x91479b811f159e 0x12f403386031232)) (q (w 0x114c08685e1181e 0x2b3c46d88e907ee 0x125201dc4eb0076 0x3bba3c3c4c90bd2) (w 0x1d4c36b889d0d3e 0xbd41358fe50576 0x125425780330a2e 0xec0888453153e)))) (q (q (q (w 0x91447484eb11b6 0x3a943a88e708577 0x1c4c301855d0bc6 0x4443c382bb08fe) (w 0x1b3c82442bb8076 0x1cd436d84e9014e 0x12bc01991450a2e 0x19c454f8e0f092a)) (q (w 0x114c85782bb2086 0xaee01d811109d6 0x424a91232289 0xee088803b0576) (w 0x24466a88890c05 0xf5475283670de6 0x114c01d800915ee 0x40dc0b3403b89d6))) (q (q (w 0x15ec2c186f30abe 0xee27584530076 0x33540488edb0029 0x1bcc2ae88ef0866) (w 0x42bc2bd8bfd1dc2 0x388a088c03b08a6 0x1a3447784330a62 0x59e22990af0abe)) (q (w 0xaee00a853114e9 0x29c15e8607133d 0x2ba433485470d9a 0x10c421a84b90966) (w 0x42bc0b38ea5029e 0x17f42fa82bb09d6 0x53e229803b0222 0x17d40a7803317d5)))))) (q (q (q (q (q (w 0xce229803b0222 0x1a3415d8a7d099d 0x2b4c75287bb0de6 0xcc55d90af046a) (w 0x150c301403b88a6 0x132c21984b30af6 0xcc55d90af0862 0x42d201dc03b08a6)) (q (w 0x1e02088c2bb0a72 0xea0a7ca7d0de6 0xcc0a784530222 0x17842f187268077) (w 0xec2ae84530af6 0x1dd4559867e8223 0x254c4bf8a1704f2 0x13ac32f88db13ba))) (q (q (w 0xdec45781110d66 0x1bd4752811f0ce2 0x135476286550ca2 0x178455d90af029e) (w 0x157422980330af6 0x1c9a088c4690076 0x42d42f181110d8e 0x2aec857814f09aa)) (q (w 0x114c019857b0bc2 0x25fa088c03b0aba 0x197c46d89d117da 0x2f544ba416789d6) (w 0x22bc0b342bb944e 0x444366867106f6 0x1474752811f1caa 0x135476286f5216a)))) (q (q (q (w 0x178455d90af029e 0x157422980330af6 0xdec33841118076 0x59e37e87030d9a) (w 0x4445ec86d101c1 0x42d40b3805900c6 0x2aec857814f09aa 0xcc01d855d1d4a)) (q (w 0x2eb479740e188a6 0x236c4e888b70223 0x59c07084b9151e 0x3a9408f8e5509d6) (w 0x42d42a3851d0aba 0x42bc0a7803b09aa 0x38622980331576 0x22dc4a9811111b5))) (q (q (w 0x1b34303811193a2 0x2ba4334825f06f6 0x42d428e854701c2 0x157426a8ea5023e) (w 0x2aec0a7803b1caa 0x13ac22990af0066 0x157c2ae868c8067 0x15c02a83a68077)) (q (w 0x18486e40e1896e 0x1aac1328670829f 0xaf611a8f4882cf 0xbd670786bf0211) (w 0x1252070c14f01c1 0x20ac07042f585ea 0x1bd42298167215e 0x3834484436795d2))))) (q (q (q (q (w 0x25fc2dc89d10802 0x28dc2d385bf138e 0xf562b484970066 0xf740d890d50eed) (w 0x1a7c5c68577023e 0x306c48444af8ce2 0xefc04884b708d2 0xd9c4bf817f095e)) (q (w 0x15a424b8a3709d6 0x16fc4e385b913a2 0xd9e22980330b4e 0xefe44d8a571a25) (w 0x2164257c3dd0e3a 0x12bc1c244cb933e 0x169c4e384cb02ca 0xd9c338869f0dea))) (q (q (w 0xcc2dc85bf13a2 0x1ca21b3cae908a6 0x1b3436386ed07aa 0x114c57483670ce2) (w 0xf54415872887ab 0x1bb41b386c70d9a 0x59c8578ae90ce2 0x17d415e436788a6)) (q (w 0x3e143648fec857b 0xf543048ba087ab 0x42bc37682bd11d2 0x27442b48497146e) (w 0x271c22981670b72 0xcc2df8d630b4e 0x44608f8110857b 0x23a431b8ba71099)))) (q (q (q (w 0x1a7c0888ef10bea 0x358c01d82bd0cd2 0x14742a385390a62 0x16fc2dc89d109d6) (w 0xd9c12f84530066 0x283c5d78aae8223 0x344c4e342bd909a 0x16e42df89d10b4e)) (q (w 0x157c15e43d58066 0xf5441580e1133e 0x444334869f06b6 0x114c0b3836704d2) (w 0xaf601985bf215e 0x32ec1cf8e570dad 0x23a4077820887ab 0x2e8405380f1022a))) (q (q (w 0x395c30484b70922 0x42bc36b8f8505ea 0x274451b84eb08a6 0x1bb42d389c70b72) (w 0x16fc4cf84970ad2 0x4547c640ef8066 0x395c17280f18922 0xa6c07842098642)) (q (w 0x1b7439086c114fe 0xf541bb80ef0412 0x13ac070899f02a2 0x114c0b380330b7e) (w 0x1bb41ad803d04d2 0x97c08882bd0cca 0x42bc41590af06ce 0x2422070c45302ce)))))))) (q (q (q (q (q (q (q (w 0x271c070897f2126 0x16fc2dc89d10b4e 0x40244ee40e18066 0x3bba077c27104f2) (w 0x114c338869f077e 0x169c4e385b913a2 0x3c607080330b7e 0x9141f6906916c1)) (q (w 0x271c2dc89d101e2 0x38401985a70b7e 0x38683489c68067 0x30fa078c0731755) (w 0x37b2088c2791a66 0x1562104c41b06b2 0x8243a4877b1772 0xaf601389528413))) (q (q (w 0x15f217ac7351d35 0x98c1c243218076 0x9941c242638792 0x10240c58bc286cf) (w 0x9c789894a877f 0x9c4a5873712a6 0x3b2c4a943d592a6 0x254a20dc2bd1296)) (q (w 0xea61ea89470752 0xede1db89fb127d 0xea44608d6b11ba 0x11bc2c5883514a2) (w 0x254c3998c41128a 0x252c20d89490a9e 0xaf61ea8947057a 0xaf44a7800112a5)))) (q (q (q (w 0xba61748b20857b 0x114e0448197039d 0x124621c8525093d 0x2efc3f7889b0f61) (w 0x315c5e2835f155a 0x254446e90132066 0x23041ea89470a9e 0x11bc1d488c1076e)) (q (w 0xaf43998c41128a 0x44a789471292 0x106c4a980271296 0x13bc256402787aa) (w 0x364215ec6011f86 0x136c87d43a9926a 0xfb44c543b78ae6 0x2df41c243d589fe))) (q (q (w 0x2e4432d91248837 0x12b650783ed1dde 0x12be3fd86bf1989 0x1f42074c0e90845) (w 0x3a7225bc54f0262 0x15c437486e11402 0x271a265cc05155a 0x2682267c9ad1c8a)) (q (w 0x187444644d5a0ea 0x14462888f448a2f 0x15662048ae113c5 0x24f21b8c17f06e1) (w 0x5748188583112a 0x1034511457792c6 0x26b454e8a6a881b 0x9a2dfc1970b0a))))) (q (q (q (q (w 0x37cc71445e1945a 0x1fc86c46018c62 0x8402481408c0f 0x1ce2010c4a7093e) (w 0x842024c17102f6 0x283c4fb4141857a 0x230c417417194a2 0x4cc03a8d1c857b)) (q (w 0x13e02784a28cbf 0x23aa265c13d0995 0xb2401346658456 0x19fe37a83808593) (w 0xe0212fc25f004d 0x5f41c1468d8dee 0x443c2b346c78292 0x1b266ed8d368acf))) (q (q (w 0x16d47618941133d 0x1b460a48b2a8d9b 0x1b5e0c98197133d 0x167a1edc35d07b5) (w 0x65c0ea80590d1a 0x1a3629488e08b3f 0x22dc30489ad1212 0x2247a1808f143e)) (q (w 0x1c862cf83ab12fe 0x25fc523833d0d19 0x2c0a346c9090756 0x894474473387e6) (w 0x10243468733116e 0x1a361d5897f1212 0x83c3f78b5b11d1 0xb6481d81f510c6)))) (q (q (q (w 0x33a4136843709de 0x335425a89dd13b2 0x1a344d68d631b26 0x1684304895b1212) (w 0xed44c180090022 0x7442cf83ab12fe 0x7d612281970e42 0x109c0c089330e7d)) (q (w 0x183434e87b50ad6 0x1a3448484090c26 0x26b44ee84d904f2 0x122c541848f111a) (w 0x1bcc1c281f508d2 0x6a420a88c70a9a 0x10c004801113be 0xeac4bf8a471306))) (q (q (w 0x65c39081d10b3e 0x89475d88b683eb 0x1ccc42b88e90fde 0x7d2107c4090c62) (w 0x83c48441f58dee 0x7440fa859d0c12 0x25fc52381970e42 0x7d654b859f0756)) (q (w 0x156c757895b0b39 0x1e8c3738a76896b 0x1fc20482a9171e 0x22dc4848245067a) (w 0x2774115838504f2 0x16fc7bb86f708d2 0x188c85e8cb31a3e 0x65c00481a9082a)))))) (q (q (q (q (q (w 0x167c1d5897f148e 0x167c0fa89d08b3f 0x2a5c0cb84b51376 0x287c77588b683eb) (w 0x1fbc73f8ebb065e 0x18c4399885711d2 0x25fa107c409041e 0x18240cb820f127a)) (q (w 0x2132107c90912b6 0x27641228631149e 0x9c52387ff070e 0x293a107c609041e) (w 0x1ffc1c389d9048a 0x3e5c52943b5876a 0x1ccc33183930556 0x27744bf82790812))) (q (q (w 0x293c4ec90f9148a 0x1f7442680430352 0x212c55988570f5a 0x369469344b58c62) (w 0xa841c981810e8a 0x25fc2048e7f1b9a 0x12d412283870756 0x283c6ad83b5004e)) (q (w 0x1fbc3ee87ad14a2 0x231c3188857109a 0xa8602189df0352 0x4a225ac1971279) (w 0xfcc05883c70276 0x89472388e901ee 0x1cec263851d116e 0x6a44638fbf0c6e)))) (q (q (q (w 0xb8c013412993be 0x215c42687dd076a 0x1744ee81cf0252 0xd742d1848f00b2) (w 0x10c1c0834d0dee 0x1f941e84129832e 0x1f6c5048a0f14ae 0xa4153413b8faa)) (q (w 0xe4c0c087cb00f2 0x43e424d89d8854f 0x9e413989dd0f6e 0x37343f48b17054e) (w 0x3efc5f483d11026 0x29446c8813b0812 0x283c6ad804313be 0x10e408280208277))) (q (q (w 0xfcc3da8dc10f82 0x201c73f841d1b9a 0x4ec42b884f0fde 0x29445078d911ab6) (w 0x277c2048043118e 0x36846068e7e8043 0x291c01087e7109a 0x184c30684090252)) (q (w 0x6a420a88c70542 0x242425a897f13be 0x27442d589bb041e 0x2a5c0fa8a9d0b62) (w 0x41637883808043 0x386a094c4e51361 0x27a4418413b8c22 0x9a0faca2500fe))))) (q (q (q (q (w 0x55c01a408d811a 0x83e1fb871c806b 0x159a139c2c5004d 0xa862da8585046e) (w 0xa9e6c9848321cd 0xb1639489c51899 0x1d3a171c6bd1dcd 0x42e21dac1990756)) (q (w 0x44e043d18052 0x13962dc8c32896b 0xe422b3c3ad21a5 0x6844d143918b72) (w 0x32429e8ff68343 0x167e2a3909a8193 0x267a2dfc7351dbd 0x31e4643468d959e))) (q (q (w 0x9c40c88171a1e 0x2dac260862f1df2 0x105421b86d30d66 0x1cc421780011036) (w 0x119429c8815101e 0x119e4cf846709e2 0x10bc40b893b1b76 0x13c620a842e8983)) (q (w 0x119c2178af11275 0x2ac41d682408a73 0x41d4402891513f2 0x10dc000881b2162) (w 0x1304233880f085e 0x14e4408899f09e2 0x1f4578891e8a73 0x19c16183490036)))) (q (q (q (w 0x119c278823f1b3a 0x10bc49d8539004e 0x20640bf85d88037 0x1cc406b870d1022) (w 0x13c4260880f084a 0x206c29c802708ce 0x6c217893b0002 0xec436782c08037)) (q (w 0xb82233c9150e1a 0x2dd447644c19fbe 0x119c2178dbb102e 0x6c335842f047e) (w 0x201211fcd9d086a 0x436c85887072192 0x2b3c5a88575102e 0x206c20a84370e62))) (q (q (w 0x10d4335869f0002 0x10bc85788111b3a 0x8fe11f80270036 0x20640d18279004d) (w 0x1054120862f008e 0x206c6dd881708de 0x10bc85788110002 0x8fe11f87310036)) (q (w 0x18bc44d84c11031 0x2dac4188aad004e 0x1cc440b8c87034a 0x8fc40a84611df2) (w 0x1054121866b0d3e 0x10dc21284350fc6 0x267c00d842f1b3a 0x696112861a8037))))))) (q (q (q (q (q (q (w 0x44d211fc7351151 0x16e441d42418992 0x10604980408487 0x2c9220ac56315fd) (w 0x1cd4564442f8756 0x119e006863e88c3 0x3712260c68f10dd 0x183c23544f18d1e)) (q (w 0x14e6112888288d7 0x132a274c54909d1 0x413c4a144cb87ee 0x186e1ad85758712) (w 0x1bc437d83cf0209 0xeee1dd8026820b 0xd1401343cf8e0a 0x96612c8026868b))) (q (q (w 0x9a12bc257004d 0xd2401343b18762 0xd061a080268693 0x9a15bc2b7004d) (w 0x28c013409f813e 0x29605280268147 0x9a04cc099004d 0x2440134095812a)) (q (w 0x97612e80268123 0x9a1d7c3af004d 0xa1c01341bb8376 0xa261448026850f) (w 0x9a145c28b004d 0xa3c01342918522 0x96e12d8026851f 0x9a130c261004d)))) (q (q (q (w 0xacc013409d813a 0xad615a80268567 0x9a146c28d004d 0xb040134047808e) (w 0xafe15f80268583 0x9a163c2c7004d 0xa7c14c40278586 0xa6e14f829a8533)) (q (w 0x9aa136c29f04d9 0xa7c056426b853e 0xb0e14f834a815b 0x2aa053c29f014d) (w 0xa7c1e040ab853e 0xa7e14f8b988697 0x130a098c131157d 0xd547db43c18d22))) (q (q (w 0x10241c9838d0302 0x18fe68888128987 0x3ea2347c25f0cd9 0x36ec4cf45b38b66) (w 0x208c034899e8d3b 0x1f8c34e88150bb6 0x20fa34ec8f7084a 0x9aa34ec69d17ba)) (q (w 0x1af6334866d05fe 0x1a7600d84350d3a 0x208c4cf85a91d59 0x10d400d868f0d1a) (w 0x1b3e1dd87028d1b 0x1a7434646d38b6e 0x10d433485b31022 0x16ce00d8431133e))))) (q (q (q (q (w 0x16cc03486bd0da5 0x1a600d8435133e 0x12e62da80a50971 0x194c6678ab51e4d) (w 0x1a361258e0a8b67 0x3eda191c3230531 0xeac34b469d80e2 0xeec70a470d86b6)) (q (w 0x1c1639887048e43 0x267c1ddc3bb164d 0x2c9c35e83b88e67 0x204440a82a3101e) (w 0x16dc2e585c3102e 0x440d84350036 0x203a2dbc733133e 0x206435e83ed062e))) (q (q (w 0x10d400d83b30772 0x1ccc4cf80011036 0xc5e2db899f0e0a 0x16de18b8b6b1045) (w 0x1a1211ec23d0cd9 0x10d435c90070862 0x16dc6dd88148863 0x3b044cf45b7933e)) (q (w 0x1a142dd899e8d0b 0x236435086d48d0b 0x3e9460a846b098e 0x82423780810cc2) (w 0xfb4126865f06a6 0x14943528a108413 0x1d243a284c70e3e 0x35c4088ac71b9e)))) (q (q (q (w 0x398c09981230e62 0xd3c0bf889920de 0x1f8c21283b11032 0x20fc1f683171046) (w 0x205c000881b0d0a 0x204236acb270b6e 0x203c104870595e2 0x440d86d50d7a)) (q (w 0x10d400d87e3084a 0xc5c41185b7102e 0x8264cf8685107e 0x3ab22dbc3b10dfd) (w 0x82618b88230412 0x12cc0538e0f09d1 0x171402384bd1e22 0xc5c00d8c770a86))) (q (q (w 0x29e39b80010412 0x41d4259c62f1031 0x1cdc18b88230412 0x206c2c280a71022) (w 0x5fc53244e98002 0x1a3c317880f1032 0x1cdc053881109d2 0xc5c41184350036)) (q (w 0x1614000881b0412 0x13a6104869a814f 0x39bc31b84db07f9 0x20c441e8857190e) (w 0x2f141708125026a 0x5fc731854f1266 0x2064593804705c3 0x1094053883f09d2)))))) (q (q (q (q (q (w 0x82418b88230fc6 0x2c9a053c0011036 0x13a61048425808e 0x208c27490750e09) (w 0x2054000881b062e 0x1cc410484b3014e 0x13a44cf40a7933e 0x6c11e80688967)) (q (w 0x6e0538817086a 0x6c6bb8ecb107d 0x267c05388170966 0x6e10483171046) (w 0x338a034c5ad1981 0x157c85f40a78fba 0x10d61148ccc847b 0x2dfa259c5b918b5))) (q (q (w 0xebc3ef44e98a86 0x1bc40af82628d0b 0x23a48328c8a84c7 0xdac3748a628d7b) (w 0x8e0118025003e 0x964ef800113b5 0xdae1a2834105c9 0x1a765f8869d1675)) (q (w 0x1e94038804f0555 0xae41b6404f900a 0x149427e835119fe 0x3e4c25384a31b9a) (w 0x4fc3a2824d087a 0x2e4a15cc8ab0256 0x2cba1a8c24d06a2 0x10f43e6885f1bea)))) (q (q (q (w 0x30d47f08284894f 0x1f9c23689dd094e 0x3734234873d0f3a 0xd4434e82710e8a) (w 0xfb421e824d009e 0x22ac095813f0f4a 0xa160d488c713be 0xa1446f8c131561)) (q (w 0x22ac78a8801093a 0x10f4126804f0572 0x277c3d2880507da 0xdb2142c1a9118e) (w 0x20b43a9885f1f22 0x147c67f856b1062 0x13c142849f0922 0x10f44ef880507da))) (q (q (w 0x12b4455813f049a 0x3d3c4dd8a9d009f 0x2a5c2d889d10352 0x26b454e85fe850b) (w 0x134426485851276 0x12141468e208573 0x16d40cc81d51eaa 0x40ba1a8c3af014a)) (q (w 0x20c455687531136 0x242e08594893b 0x12ee05284ba894f 0x145a268c43d1541) (w 0x3c00d45178c42 0x19c2007c019002a 0x3f6200ac6a908b2 0xfb46ee40198ab6))))) (q (q (q (q (w 0x7f22cac11f11b6 0x6dc3bb878507e6 0x7f22ffc081023e 0x1b560db87770f0a) (w 0xf34406877f2185 0x4b409087490ff2 0x10cc02183f30daa 0x15a42ff85810abe)) (q (w 0x11bc4ce893b0cb2 0x26b42de88db0102 0x644e389dd0b72 0x23a42dd85f708b2) (w 0x2fc27c80b10186 0x14fc2dd85f708b2 0x9ec01687f2817f 0x2c5c6048c4f055e))) (q (q (w 0x42c4040846f106e 0x1aa405f4433900e 0x1ea40bc80d8817f 0xe1400d82450086) (w 0x8d40638763047a 0xfb447487b706b6 0xf1418a8cdd1be2 0x277c613842107ba)) (q (w 0x1cc4fe40c7867a 0x140c06340d98c12 0x13e405880eb01da 0x1fa43b2853d0d52) (w 0x2fc45b833d0866 0x15a4040907512fe 0x16f446d899d0cb2 0x116400c89c713ba)))) (q (q (q (w 0x16ec2dc89ad0bee 0x9142ca825e817f 0x1aa419486711e92 0x271c2de84cd0992) (w 0x16ec2fb84590032 0x662668241017e 0x14e07e805301f1 0x13e417e803704d5)) (q (w 0xde29e86a90cde 0x6a05fcbf31195 0x51c00d40c7811a 0x6640eb81d31dea) (w 0x3b689b8e8881d7 0x3b46fb85f512cd 0x104c14d40ed9596 0x8dc1b18d9b0742))) (q (q (w 0x26c052808f0036 0x456207cc19903aa 0x24400d40fd83da 0x11642c14147813a) (w 0x1b9c57a41ed8bfa 0x2acc8068d370d66 0x1a2a11ec2791412 0x8c2135c4870522)) (q (w 0xbf60ea81d3013e 0xb2218ac54101ed 0x9845f043298692 0x117c62343c58caa) (w 0x121e3648f948867 0x1a14163836106d5 0x113c57644cd875e 0x14fe22f86948a07))))))))) (q (q (q (q (q (q (q (q (w 0xe1a28ac51518f9 0x38f22c0c15904ba 0xe0a02cc05500b2 0x291c2eb817d04be) (w 0x17fe04c81d88b2b 0xa76164829d04e5 0xe941d18565058d 0xe9414382e48acb)) (q (w 0xd864a1882b06c2 0x2cea1d2c3450591 0x2ae420b886d0f5a 0x11bc13c911520ce) (w 0x3bec15189b0882f 0x3cec4d2841712ee 0x105e00089cb0776 0x105c15181731361))) (q (q (w 0x26941dd80011396 0x2c6433541739e76 0x121c50786df0ca2 0x3c3c38f82450faa) (w 0x9e424483f51642 0x403220bc3ed069e 0x2acc6f18a670a12 0xd3c3e38a09140e)) (q (w 0x61443c8745082e 0x10fc5aa82771fa6 0x11bc4e6898d069e 0x2c242a780011396) (w 0x3cec4d282391362 0x5ce0b989c90776 0x11bc13d8e512071 0x5cc8818976882f)))) (q (q (q (w 0x121e12f890e82e7 0xb1a0b9c17313a1 0x1c7c7d74489851e 0x9ca284c3371b9a) (w 0xa3404885658aca 0xe7c18e82c08cdf 0x25604a83288d0b 0x438a194cc0922b5)) (q (w 0x1b0426b450d8a1a 0x1d1c2ea85a089af 0x124c634468b8926 0x189c2b08e1d0332) (w 0x9ae35c826a8927 0x15c17282570591 0x2c0436d42898512 0x95c16045618d7e))) (q (q (w 0xc1c27686d88dab 0x14547b743078d5a 0xa2c1be44ed98d6 0x10be217886486fb) (w 0x145635583450db9 0x317a378c53302d1 0x6a382c623217a 0xa72399c88f0a6e)) (q (w 0x18142498d65037e 0x2a0c74f8d9d08a2 0x188c25d80a5090a 0x89c88685430b5a) (w 0x32c01b8514837f 0x15ec27c815d0de6 0x261c7b98dcb0d52 0xac4113853d020e))))) (q (q (q (q (w 0x2d3418d40cb8b7a 0x124e35c8a6f08a3 0x339a018c0310151 0x2a6357826708ba) (w 0xb02133c5331321 0x103408542898512 0x17c430f864a8217 0x1176299800e881b)) (q (w 0x13e629e86ad0db1 0x1bb42fb8459006d 0xb5c158800e806f 0x38e216bc5a51926) (w 0x16e473344598d56 0x189430f800e8af7 0x822121c2430af6 0xb22104c08d0132))) (q (q (w 0x82217cc2f905fe 0x524089457b86c6 0x67459146ad8322 0x26f2357c1bb051a) (w 0x38142cd417382e6 0x1cac39686ef1dba 0xf7408f81408e7f 0x10dc7e18b910ae6)) (q (w 0x26400d414194a2 0xfe41a082890592 0x291c363845b147a 0x1834246428984be) (w 0x1d3e1d78f9e891b 0x1bc41138bd3001d 0x188c39a85b116ce 0x1d8e133800e8ea3)))) (q (q (q (w 0x1d9639a825f02a6 0x5c00680130035 0x4e05d8cf8801b 0x1eda00bc6ab1ea1) (w 0x5a40df40bb9a6a 0x3a1c2d685430c9a 0xe920b4c6230e6a 0x10bc78c41bf84ae)) (q (w 0x1bd420d43a5801a 0x106e338866b086e 0x17ec2f984af001d 0x1cd474385ad001a) (w 0x89c5eb442f8c46 0x171c0528a47095f 0xe7418e82be8be7 0x9cc031829c8f03))) (q (q (w 0x1e1e0b988d080c7 0x29425c84570541 0x12e652a82910906 0x16d454490c70541) (w 0x1ae4773826b014a 0xa866c986f30906 0x1044104836b0911 0xebc7ad839f0322)) (q (w 0x122635c828f142a 0x124c877853d001d 0x1cd43118e930dda 0xd741c1479d9f06) (w 0x97c1be8c9b05ca 0x1ec6006865511ca 0x1f46048809d0861 0x1f7e34f843702e1)))))) (q (q (q (q (q (w 0xd061a0828b058d 0x3a3c17283650861 0x97c2f48b7906fa 0xd96135865511ca) (w 0x1d941b282b70f61 0xade7c1800d2012 0x1b52218d0390e45 0xe7c208882b06d6)) (q (w 0x17a61ad81bb051e 0x168437784690479 0xc9c14d423d8b3a 0xc9e0a7872f074e) (w 0x221211ec16d0479 0x1be417245a1926a 0x1be6055831e8dab 0x23521b3c3c906cd))) (q (q (w 0xd745b9450f8a1e 0x32cc37783268e47 0x1802193c6231982 0x1e5412a47e39f7e) (w 0x1266d280490356 0x34447df8df30f69 0x102c2d083e48357 0xbc44b58eee84ab)) (q (w 0x1ed60cc8b9e8b43 0x2e423f9c4e10981 0x25aa3fdca0f200a 0x37e45c8871d0056) (w 0xac5c847ff941e 0x9ec12a402b9bf2 0x400c2288ea084ab 0x11462a187350d72)))) (q (q (q (w 0xc8a400c071084d 0x3a191d00921f2 0x1cd417a872b0e1e 0x4434399480f8c46) (w 0x2e446ad87f28e67 0x1fce1f68a0f1dde 0x10b43a28f3f1f55 0x189c6d448118712)) (q (w 0x12a4354800f0e1e 0x12a635c90cb0646 0x180240ac6ab1cb1 0x3c6c3b14601880a) (w 0xd1c39a8229173a 0x3e0c48d800e8ec7 0x3f0240bc6b90e6a 0x17c2d1481980fa))) (q (q (w 0x97c013481b98fa 0x168c02f80551047 0x984615448b8916 0x4241be8756905f) (w 0x42600686b91b52 0x1954472828b0da9 0x158236ac00d2012 0x1afc393871106d6)) (q (w 0x1694086855b0e0a 0x1e722b0c00d0e6a 0x15862b08757801a 0xc5a3ced1551161) (w 0x894775431782b6 0x16ac0ae8eae906f 0x294577483b8ab6 0x21961478db4907f))))) (q (q (q (q (w 0xa3c2668d9b0411 0x127c40084a490df 0x1c413d82aa893f 0xec41d788da9003) (w 0x1de452b854a9107 0x240a443c7e90fda 0x1d4c1f448898002 0x3443743e98fde)) (q (w 0x248c63d8e5c90df 0x236c4aa897f1106 0x223e2c289bb1e9e 0x3a5244ac1771f0d) (w 0x1e64424489b94b2 0x5bc51790ac8f33 0x295c6f988130f32 0x3a543f487ed0ef2))) (q (q (w 0x2b4c446479987da 0x103c6a080ed14c2 0x22a6006855b0b4e 0x2c9a455c34f1129) (w 0x428c84248c18762 0x147c309877f0c6a 0x102c300878910ae 0x2232300c799080a)) (q (w 0x3e92120d0cb0482 0x16140274635848e 0x23761128ad4809f 0x23fc50688c112ed) (w 0x10845e78b6e9183 0x188c39a864891bf 0x3aa470c5b1044e 0x66463381a91106)))) (q (q (q (w 0x58a075c1a91106 0x150c29e800f1f06 0x3d22dfc5bf1242 0x3222441c51919e6) (w 0x6d2476cab10102 0x1c02477d15b1a1a 0x1b5a30ec61d0c42 0x440f847018132)) (q (w 0x154c2a891608023 0x17f42fa800e83e3 0x3b42fe800e8aa3 0x342d388a91596) (w 0x1e003890881db 0x26ea2a9cc170eed 0xf5431b45f596d6 0x283c3f688570c62))) (q (q (w 0xf563bb877d0efe 0x3a5431882191211 0x1d340d887e7109a 0x22a64ce83d507da) (w 0x1e6440982190f3d 0x18c47df8df31a22 0x42140da479987aa 0x108c732840b1032)) (q (w 0x21343f78a0f1d2a 0x48c484879910ae 0xfb41ea88a90266 0x26b44e8899d13be) (w 0x2bbc4ad479f91b6 0x6dc0b680671ad2 0x4bc2d385530362 0x1d4c1f488849033))))))) (q (q (q (q (q (q (w 0x20c418580450046 0x10742119021036e 0x1f9c3bb84ff076e 0x2bcc46186310c6e) (w 0x26744ef88191376 0x23a2011c12f07d6 0x1e7c2fa802301da 0x6da011c9d111b6)) (q (w 0x8c4d680810aa6 0x7aa022c8db025e 0x2e400180750c82 0x2c146e6875d0f06) (w 0x1c64384810119ba 0x7e40fe83e7041e 0x1ddc3a98773113a 0x305c7f28c050fce))) (q (q (w 0xcc4ec824d07ee 0x277c474812f008a 0x6da001c02311b6 0x2e6040804587aa) (w 0x236c076899d135a 0x7ae001802313a2 0x1d14107cda11f71 0x354442b81750fde)) (q (w 0x24241ea83ed0f32 0x3b44ce89df135a 0xc0f581330246 0xe01189d111b6) (w 0x17d2011c11b1375 0x39ca001c8db0006 0x46e1fb812f19a2 0x18aa0f5c00d05c9)))) (q (q (q (w 0x3441542e5801a 0xfa60068cde876f 0x394a2a9c00d0f25 0x34255462b801a) (w 0x1906006894c8957 0x31fa3c1c00d1479 0x3408b4793801a 0xc76006831c822f)) (q (w 0x22ba40cc00d1fd9 0x3418d482b801a 0x10ee006843a8637 0x14e2454c00d1c8d) (w 0x342304539801a 0xd6006803488c3 0x412457c00d1505 0x342bb4105801a))) (q (q (w 0xed600683b48aef 0x5a2144c00d0511 0x342444169801a 0x133600684cc8913) (w 0xdaa3c0c00d0f01 0x34249436b801a 0x1a1600686848927 0x35e21b0c00d06c1)) (q (w 0x341b248f7801a 0x17a600685e886cb 0x46a006c00d08a1 0x29345ef445182ee) (w 0x2772487c1771e0e 0x114448780671aba 0xc311856088a3 0x16fa2b0c8db0bea))))) (q (q (q (q (w 0xc487c5a50bf2 0x230c3bb45f58bea 0x99a489c9bb16de 0xedc1168267868e) (w 0x1c4c08d880f12fe 0x16fc16b816d0bee 0x244c2d287351d4e 0xc474812f07d6)) (q (w 0x236c4d685610102 0x242208dc8db0bea 0x4344dd85ad08a2 0x150c474856111b6) (w 0x18f2228c11b0006 0x3dbc40a801b08ae 0x11444bf84611042 0x1cd4311811b0b5a))) (q (q (w 0xd1c07b44518006 0x8b406f80670beb 0x2c455b816d035a 0x20840fe82d50536) (w 0x25fc3be877308c2 0x27747f384470f9e 0x14bc22882a713b2 0x150c3118735170e)) (q (w 0x4dc2d688e907d6 0xc08d810d1376 0x10bc2b0834b11b6 0x6a001c0030236) (w 0x47c6de40b1822e 0x46e0ad8432822f 0x2c20adc6290571 0x3d3c4af82410236)))) (q (q (q (w 0x2c62ad85850352 0x4e438582f11eb1 0x61c0c0827d0fce 0xf644f189570fa6) (w 0x277c48484091f0e 0x23a41a783eb133a 0xae61a7839a8237 0xc521a5c11b13b9)) (q (w 0xd841188345018a 0xc560cc83af0e9e 0x18cc1f7851f18b9 0x295c3f3840b03f2) (w 0x301460b81010ee6 0xc5408b839b87d6 0x58c4ad890909b2 0x38f402c805d0c12))) (q (q (w 0x156c7a78923183e 0x6a44ce89df0b0a 0x25fc0cc89ad11d2 0x1664e880030696) (w 0x8a02ec51f124d 0x242202cc8e900b2 0xc2d5855b16da 0xae4474834f07d6)) (q (w 0xae61d7886e822f 0x164001811712fe 0x3c246b0869c87b3 0x49c09c841d1b42) (w 0xe6c3f387a5023e 0x256c4ec84d92252 0x307c05889090c12 0x26b44ef899d0b56)))))) (q (q (q (q (q (w 0xf6402c88e907d6 0xc08b897f0332 0x166474802313a2 0x8c00181991d4e) (w 0x1d5c474834b12fe 0xc54446402380b2 0x13340ad8983165a 0x29408d897f0332)) (q (w 0xc01185b5092e 0x1824653405993ba 0xc0198c1f13b2 0x45e47483eb0046) (w 0x1edc0fe875d1919 0x102c3b98c2707de 0x40460287e7080a 0x26ec09e84cb17f6))) (q (q (w 0x242444684d9022e 0x25fc0cc815b1306 0x27741f580590236 0x16d424b88e913be) (w 0x1664e880030046 0x37dc3798d631511 0x120c080cdff1b6a 0xc01185b500b2)) (q (w 0x100437b832680b3 0x25fc53881991c3a 0xfb419e8447049a 0x5a439988b713b2) (w 0x16d44ee86231b56 0x4344dd813d0006 0x45e474802300b2 0x8dc4408b0b133d)))) (q (q (q (w 0x16d402c8543022e 0x307a011c0030046 0x223c4bf8f0912b6 0x6a44dd815712aa) (w 0x16601181f70006 0x45e4e785630a71 0x11cc23683690621 0x1cec3b78857109a)) (q (w 0x46e03f8529067a 0x9f417884ad0fe5 0x102420e87c90fce 0x142a0b4c3ed069e) (w 0x34435a846d0c26 0x1f045af87f309e2 0x212c370870914a2 0x1cec58f8a11109a))) (q (q (w 0x2232068c3ed0a52 0x3047758c690a26 0x22dc04f822501e6 0xd84173834501a2) (w 0x5a44bf8199075e 0x2774011899d1212 0xc2d589bb135a 0x449412387fa81e7)) (q (w 0x8dc3f3820e846f 0x4222107c3ed10e6 0x201c248876f14d2 0x213c2398071141e) (w 0x83c0d58745109a 0xfb4295812b027e 0x26ec07982851212 0x277c4ce85850b56))))) (q (q (q (q (w 0x1c64d689dd0006 0x16603880591211 0x89417380d1116d 0x6641d780eb06c2) (w 0x242402c816912fe 0x27740118003133a 0x2eda02cc071135a 0x160c4ec833d086e)) (q (w 0x8942fe81ed116e 0x66460f89cf12b6 0x24241f6895512fe 0x6a44dd81570ab6) (w 0x1c401181f70006 0x89408b40d180b2 0x25fc08f88b70332 0x24240b4852b0236))) (q (q (w 0x26b4038805901a2 0x2774011800313be 0x1b040f5405993a2 0x14c423e84ba80e3) (w 0x6043e540d18b6a 0xbc485540eb830e 0x9f43f380eb141e 0x149c74a8b0d0052)) (q (w 0x10241f68c190f92 0xd444bf834f1212 0x8c00189df133a 0x3ce13c8adc8053) (w 0x108c45b832f106d 0x276489487e7184e 0x13c208dc3ed0a06 0x123477782470a46)))) (q (q (q (w 0x44a48928a570c66 0x1fb430481db141e 0x309c7b790ff0fce 0x23c45b899f1eaa) (w 0x136408d80a10136 0xc2da8023133a 0x260c446409b87da 0x26c0cc811b82b6)) (q (w 0x26ec48480f312fe 0x125c2da802901da 0x8c00189d100b2 0x17e43a8402993ba) (w 0xc011802911c2 0xa60118029085e 0xf44256896d13b1 0x296c3f38527030e))) (q (q (w 0xfb42048b0d083a 0x8c0fb81a91212 0xc15c897f069e 0x13c00140598052) (w 0x13e4e889ad00b2 0x2c404dceb503c9 0xc0ab85ab0ab6 0x6aa011c0290046)) (q (w 0x2c6107896d109a 0x26ec4d689df133a 0x8c4dd804f13b2 0x8e484805913a2) (w 0x8e01187570051 0x13e24185b50201 0xe00180290046 0x15ca011c4371705)))))))) (q (q (q (q (q (q (w 0x314c2b640299652 0x1ddc3ba8a511566 0x16668281b70932 0x20242b681f116b9) (w 0xa43bb877b14a2 0x3a014c0590102 0x188430e80598bee 0x20401481b681db)) (q (w 0x3ce88189728053 0x3002080c0a30a89 0xbac3bd88d91772 0x36cc0db8bdb0882) (w 0x20412688ed1a3a 0x118c005892483b7 0x16a40b1855b1b02 0xcb44b9400b8002))) (q (q (w 0x23ec1f6889483e3 0x7c45b5820f869e 0x7c66dd8b270762 0x6c4426816f0f31) (w 0x5be1ea83ed0e9a 0x1fbc1b48da11b99 0x1e640ba88570e8a 0xf5409981231aa2)) (q (w 0x2044c288fb02de 0xe2460581e716d6 0x36ec2c28b27053e 0x26c20b7c00303e2) (w 0xaf20f3cecb1182 0x27bc0f3808107da 0x36ec76589b1134a 0x22ea0b7c00302de)))) (q (q (q (w 0x2c9c1d888c502d2 0x36ec466800111aa 0x196405888ba82d3 0x233446588d7118e) (w 0x429a058c1691b76 0x1d4c5568b5f07da 0x234c4dc886310c2 0x446a81690162)) (q (w 0x2c66dd88cd1196 0x5bc0588ecb11a1 0x444c0018ef90006 0x646e540038006) (w 0x2c65ba89088033 0x1a62070c00301c1 0x411c44987750dd2 0xc4e3817907da))) (q (q (w 0x37444f58e0882d3 0x42e504810a82df 0x438423883f51e05 0xce42c88a2117e2) (w 0x1dec5498a071772 0x93404087770eea 0x7c61ea8d5083cf 0x1802022c12f0089)) (q (w 0x2f9c1198525066e 0x24240bc861111e2 0x26744e8879f07da 0xc4d689c713be) (w 0xa3c6d8428591b6 0x277435c87351d26 0x41bc4bf890902d2 0x26b44e388e9025e))))) (q (q (q (q (w 0xfb414288db0006 0x42041b742b98c12 0x1ddc3ba8a93140e 0x3e842e841b38366) (w 0x19c428e84a0857b 0x276428a86ab04b6 0xbae4ce846f0bb2 0x1ae47c18b491b69)) (q (w 0xd1417589dd051e 0x20244c7897f1032 0x3d2c3ba877b1412 0x236c39a8179135a) (w 0xbae1428003138e 0x8a415ec2bd0c99 0x1cd417590570a92 0x236c00182b91212))) (q (q (w 0x339a15cc609050a 0x11644ee42eb9b4e 0x398451889d9048a 0x20640bc80811b06) (w 0x1ddc549810b12fe 0x26b415c90610eea 0x1824142873513be 0xc4e388db1212)) (q (w 0x277422c89d885e3 0x34740b48245049a 0x42c4bf88190102 0x41843ba87771526) (w 0x1cd44ef89ad0572 0x236c4848609050a 0x42e00189c707da 0xdc0b4c70f1119)))) (q (q (q (w 0x10044ec82f50e56 0x22dc19e84191f26 0x4dc4dd85f90d12 0x1fb417888e90216) (w 0x1dec3be87351772 0xae4040890920c2 0xc4d689c70c12 0xde1f6828511b6)) (q (w 0x27744c7886512fd 0x1dd4234846f1412 0x24240bc8f4b13fa 0x236c00189ad138e) (w 0x3ffc4ec410b806e 0x11a423789dd03ce 0x5e48308ecd13fa 0x271c4ef810b1212))) (q (q (w 0xdc46d8003135a 0x79e50d89088217 0xdc00189c711d2 0x27cc15e403791b6) (w 0x1cd401b82291dd6 0x415c04085490692 0x26b4142810b00ce 0x359a01bc8db0006)) (q (w 0x7f431b80e909be 0x1d343b98a570fce 0x182c3078045180a 0x1c4a022c12f07d6) (w 0xcc27b80e989a6 0x1ddc5288c571376 0xdc00189c7036e 0x1caa085c8db025e)))))) (q (q (q (q (q (w 0x2234013870f072e 0xb4426982ff05f2 0x150c1a285151cb2 0x3f9a142c7351032) (w 0xd1c40a89d91b3e 0x19c142807b116e 0x41bc4bf88190216 0xfac01b8003138e)) (q (w 0x274439a88db025e 0x277c4ce88e9008a 0x125c46d8003138e 0x13da022c609006e) (w 0x5e449c410b8bf2 0x26ec2a788db1212 0x11407089d10216 0xc4e380370c12))) (q (q (w 0x271c47481e7008b 0x2dea070c8db0006 0x3c44e3412f8d52 0xfb402288db0006) (w 0x5e40228e2c81e3 0x271c1f688db1212 0x27cc08540458006 0x26ec02289d11456)) (q (w 0x384078811f026e 0x159201bc8db006e 0xebc14783a30af6 0x3860a58316808b) (w 0x11bc078cba915f1 0x26b401b848913ba 0x24241df897f0c22 0x10c2085c003138e)))) (q (q (q (w 0x60c19b824b140e 0x38b46b88b611096 0xfac5d4863112de 0x2674484810b0c22) (w 0xc4e389ad13be 0xc05889c68217 0x9c454640b192fe 0x110481d4137857e)) (q (w 0x96c1b989d90286 0x50e01b81a9048a 0x1ba40a188bd026d 0x281c1b0858b068a) (w 0x60c0c4875313f2 0x215c426884b02da 0x15a42948e09152a 0x277423783af07da))) (q (q (w 0x242430889ad0912 0x271c01b80b10216 0x4c54a41378006 0xd240e7816d113e) (w 0x4dc45b8225013e 0x2774484846f0c22 0x271c4d68489075e 0x23a40ab80b10006)) (q (w 0x10a2009c0370216 0xdb41fa83e50496 0x1fbc3a98a07083a 0x29ec1f688571096) (w 0x1b8c58e410b8c22 0x4c48486110216 0x271c4d689df07da 0x4ec48440138006))))) (q (q (q (q (w 0x26b401b848913ba 0x4c4dd854f0162 0x1fca09bc003138e 0x21341858337049a) (w 0x18c45818d7116c2 0x4dc09dd06907da 0xc4e380131376 0x2d7c126849c8027)) (q (w 0x2e4425685a0826f 0x14ac09f83ed141e 0x75433780e08287 0x12241d784a7113e) (w 0x17040588003014a 0x164a0f3c0370026 0x7e42bf821309fa 0x1d4c3b986e1113a))) (q (q (w 0x1f9c7f38c05159a 0xfac1269125106a 0x151c22a909c8427 0x22743c581fa84b7) (w 0x874069857f0ebe 0x34c44f8bbc81a7 0x96c00d855f06c6 0x4e43e580430312)) (q (w 0x884109811f024e 0xf943a18633103a 0x107445b89090c22 0x1f9c3c7884d19ba) (w 0x23a41f5849b224a 0xc4e389df133a 0x79c1268037092e 0x2c4009803313b2)))) (q (q (w 0xcc89489d881a7 0x49e00983ed03ce 0x151c6a6889f03a1 0x22dc19782250142) (w 0x49c3f38c270846 0x79c06983ed02ae 0x2c400980370b82 0x2e442708eee8027)) (q (w 0x60c09f83fd141e 0x3b641198af9109a 0x242430886311c4a 0xdc4ef848913ba) (w 0x26ec1f6854f0162 0x4ec00189c70026 0xc4e380131376 0x27))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,1761333),(2,1121515618521759816),(3,1116939440523255828),(5,616563056268896739141837062292),(6,127008694149310),(7,14631420108),(8,66498963579883003948662919),(9,16643792949),(10,125908377247908),(11,69218825511269059859349636),(12,1031448024021835924),(13,9798992004),(16,74960337481010839531733044),(17,887262458275241992),(18,876646),(19,792724804889280552),(20,272378848977415573438357250068),(21,229253879136261),(23,515044718533180521813973803150),(24,7379382258550462029958),(25,15369674953),(26,1013427026496037017),(27,16644243509),(29,117112150016204),(30,127008962437172),(32,7231862353554964619397),(34,8523220004908327936040),(35,136901613223976),(36,49183464248426962298819205536252354581),(37,1261048030455603207),(39,1117019715610943641),(40,124824173590529663033212935),(41,7674638256168252833927),(44,1013431426824708302),(46,12101528036446701166660),(49,69520577260744911948415016),(52,1013428127752855702),(56,16040542380),(57,136345280520215),(66,178283314408939000453610389508),(67,136903694426164),(70,84121834545192),(72,110510113611816),(74,828752501121523752),(76,84121834528808),(77,4685801184391377319861022362935444),(78,110510113595432),(79,84122371432488),(81,110510650499112),(82,110511187370024),(83,15976033411391124070422),(84,1130529414310109317),(85,7379382251952721133609),(86,900803498022608937),(87,229261395533906),(89,30528513261090074024615941),(92,29319144647556234297417748),(93,122113314174698170049880081),(95,900803494196871191),(99,689131016531509288),(100,8302025737800416338077),(101,5192863903083015235313553989279897),(102,4219246330294658315468693994274948),(104,968387732828266536),(107,140754200207561),(108,9150589411110294855688),(109,71938096854073946101915783),(112,117108257235078),(116,1117018067014754517),(117,14647012062339440762884),(118,8449622218285310992597),(119,1117018605360586791),(120,436900846740488221),(121,1121512865716142134),(124,65289927264466362994729108),(125,1878060425019949116),(126,7748474770410060284051),(128,8302007721202883371048),(130,1130504673217904692),(131,1013427027905290373),(132,1040453572465360936),(133,262472607989688533774774902815),(134,123709488275657),(135,102265387180181),(136,9150048961561348087830),(137,828762946817654836),(139,38219686411665389194155528105957163153),(140,116558702215229),(141,74961370777932931697655880),(148,1008922871139590228),(151,69219120677191388379717777),(152,7140250064340820585500926894383129),(155,30528513261097222930866217),(160,1032509700432225883990611173461),(161,1878047778689949746),(162,279249567927812104),(163,110510717607976),(164,84122639949876),(166,86321663205428),(167,896320791733747847),(168,117107988783156),(169,1153047412446986404),(170,2150190462954757254221386339311641),(172,84122639835188),(173,9150553448289544618056),(174,117108257234996),(175,86321663090740),(176,8523368656684803399813),(177,1035948325315731656),(178,117107988668468),(179,125907236134964),(180,138005353971916),(181,7822122130718134927413),(183,3579091728798478155793),(184,229255422844996),(185,123159664861280),(190,12013690932),(199,136353469243408),(208,64684910501922991736430617),(209,3800421130838347137049),(210,7969700589106730508421),(211,963868736682508340),(213,122416726221243987178045471),(217,2089303612808067765794752537198600),(221,101717106917416),(223,828757448319205416),(237,2150190464163240320445901328031764),(241,1022632168001088806074351689766),(242,564565947767651439914572292244),(244,436900846740488252),(245,12483674284),(246,8449581680390233628820),(248,29319144647556234297417750),(249,121508518396059),(250,215427259202763808788657111057),(255,1265563178176782358),(257,467994533489602041545992814728),(258,3579091736497408434201),(260,689131016530862120),(261,66497266479428222669914165),(262,1121515611408220232),(263,954809304182333465),(269,10551758312384208519190),(271,3468235600881009205267),(282,117108525670452),(283,126043946374917448024891433),(284,16711852185),(285,9445746397715736240273),(286,1022605575802674489376823910423),(287,123709823770784),(288,9150625517982573060309),(289,1153045213960806560),(296,10367534088020646502422),(297,51177306242105847302383458256748167174),(298,28135088598325862856124328522719892870773417959428),(299,95118829191208),(300,95118829854760),(301,959377231817351301),(302,90718635196456),(303,125905154768936),(304,125905155432488),(305,1130498624762978356),(306,125905692565556),(307,1153045213557923985),(308,125905155432500),(309,127007082995752),(310,1026915284114505769),(311,1153047412648288401),(313,828753601908244520),(315,26297162171439285639913479),(320,1010273923920893840564498743340),(321,1860047126156582982),(322,74961702850849808606887976),(323,100617059360808),(324,1031410636598706216),(325,127005338427432),(326,100616522227752),(327,127005875298344),(328,127004801294376),(329,3691661020472519918723026764767257),(331,1040455772629557383),(332,819750800901324841),(333,1035923583015108649),(334,69520023849405603923410984),(335,833265996822650921),(336,1040449724912705576),(337,3800484190580992712745),(339,1040453574210543817),(344,9445746394417000456352),(345,101716034101288),(346,91820295004200),(347,8523427210077766320168),(349,117659958190103),(351,6789194543930004275240),(352,828759099600830504),(353,797232803100098601),(354,1441292635026079949),(355,828759099600601128),(356,828759099466383400),(358,3579091728799551922196),(359,2150158271677774314972788484948017),(361,127008023109798),(363,1153045214095122592),(365,279256163923689480),(366,12685008949),(367,31133049917338539434254367),(368,2150190462954831095240876706045977),(369,1040449724912885926),(370,103915527053364),(372,11363464595622852960301),(373,54503439296368982955200902276212662297),(375,1711543788449021997),(377,14227914836),(378,15101190334),(382,554662426383214017919933644840),(386,15906668685),(387,77380034028856642444304548),(390,1121515609998917704),(391,1612345298225864751),(396,1116946039740997687),(397,1130534363857297580),(398,12819341489),(399,62871743399174749788635270),(400,8117540287063529193620),(401,1040457420823248937),(404,983027758150590121552694681609),(405,16040190086),(409,3300654586221377625692393813007578311145078788),(413,217728806289454),(416,1040432680737505320),(418,11879686184),(420,11879456808),(425,391842307055493139),(428,1261055727171215367),(429,12282388532),(430,12550823988),(431,237500216344596),(432,828762948294066216),(434,1040457421493272616),(435,8449410521610939695156),(437,12483698728),(440,3468379737511575101460),(443,103916265316404),(444,103916265185332),(445,101715899752500),(446,127008761045032),(447,1117016417478754461),(448,846777896961998900),(449,828760198978109492),(450,846774597487591476),(451,846777896022474804),(453,9224335917139552092294),(456,1013427027636887699),(458,1153058960205135974),(466,1013428125940523060),(468,8052958443916097734495101457440774),(469,101717107744820),(470,136901614297140),(471,101717107744808),(472,136901614297128),(474,968374536742576180),(475,12819292332),(476,136901614051380),(477,16711360552),(478,9445746394416463192209),(479,391843407708020765),(480,54500599397500339942864005389617405970),(482,1040457422299242536),(483,382838955621646348),(484,103915459944500),(486,812186592452325402544458235908),(487,1153058408301273128),(490,154487893803061),(491,1121520016770392116),(493,9224227824150619832372),(495,1819512527668027438),(496,262463237855234218180017823750),(498,1783483730783207455),(499,25501851677),(500,140752388079788),(508,842263300809064500),(509,828757449729155124),(510,262474421489161483201370275844),(518,9445746396066267922592),(519,1117010919383703687),(522,69521425950597087592112275),(523,255045269985471699173832384519),(525,102767402561873950525792308),(530,16710533160),(531,262470492295739760873408970758),(533,855785096552300596),(534,1491011),(535,123709488177309),(537,8449581681490282053765),(538,8301827553025110147208),(541,1017928976788996268),(543,25692699261630871540932613),(545,1022570511271587882051303555076),(548,462801633311871894194208710472142482882564),(549,963886874261626905),(553,64986551926765506207555719),(557,86321931657268),(558,123709689569484),(560,123709488029868),(562,1026937276696404100),(563,7674683292164526555269),(565,436896997912944648),(572,465523892287816603229916375061740881362950),(573,14610298719827592052777),(579,8449437548705657290792),(580,1040432129504616488),(581,4645221509601186605065140856848424),(585,1153059508820123856),(586,1035945575865442438),(589,6778363945),(591,54500497985454437562986660933270839314),(596,69823915659921074145361961),(597,66498779337646440899985460),(598,229254953082933),(599,68010047175511386971242548),(600,1116992769656283221),(601,68009936571630681253355656),(602,136903559790678),(603,391859900516638745),(604,8523427204579470811176),(605,7969930299079226761256),(607,8117540287063797211188),(608,4021840609816753848364),(609,51509734935508186875742947133395877892),(610,193520556679185),(611,15053020595190753755202),(615,103372308125991632708026390),(616,32644797613784468392738836),(617,15302664399),(618,524947026748403106550892535833),(619,140752186957999),(625,10478097448975510773780),(626,1013427027636887685),(628,1040455223410761864),(629,125908377215129),(630,69521204589664903401627795),(632,32946918338680239438708780),(633,846777897297674292),(635,1013431976714739913),(636,9445804946159421489325),(640,1612345298024800335),(641,1031443075682607240),(642,2301997),(644,122112945239815046927032358),(646,1153051260872089776),(647,767592343199621530544280633366),(648,127008761323727),(650,1153047412648288296),(651,1117016417613045964),(652,126457260597391),(653,53174799168554637821224831493932834841),(659,34088551882774),(661,5704687636),(662,5679337158002905140103077129609241),(663,9445746393866841956508),(667,8449622213886123122823),(671,8449577176787116400692),(677,7140101458947501073167453675315225),(680,121510330744989),(681,7859141735599918260276),(684,3210048753788417990678),(690,6789226069126456344616),(691,1121520016569065524),(695,841883854657747412419073966085),(698,828762948696899734),(699,8117540287061985271860),(700,125359158239381),(704,6936804518167793008680),(707,8301971692405998690440),(710,51675888521646776844721681179401773081),(714,534854479650565519360508985384),(715,1121499673590530100),(716,1117015865104719957),(719,7969898772232433508497),(729,31133566489239492302782500),(731,140754199961640),(735,123709823844567),(743,9445759900817433395399),(747,8412688192242478899252),(748,255046176679795873899702566920),(749,262472607915901564626158215193),(751,1878052727767580698),(752,1031427681042202664),(754,26297272802364132197392413),(755,1153052361793077452),(756,127005874356264),(757,9445746396066468855963),(758,1040457423105220809),(759,1013430877135978650),(761,8301940143016330559528),(762,7674624737122832187528),(767,65288783381669163501133864),(771,328796860410282001),(780,2951807851951399550984),(781,828762948294066228),(789,9445732866023918813356),(791,140754199961652),(794,29140078370824),(799,980554900497293900763814707231),(800,959376132037197876),(811,15436906723),(814,30528513261097221655568406),(815,2213848002167801323525),(816,53332421566534),(817,886458768070675109866157563942),(818,9445746396615217979537),(819,8781681617762845589669),(823,7416419880578057297960),(827,1612356293946564646),(828,247718872306884616),(830,3800421137435417001991),(831,1022420481855356980),(832,833265998501306502),(833,9445746397716004708497),(834,57128534202866953104949288),(836,1013431976714281105),(837,41210733378205472860082304990200381574),(838,59485103001829779119350833546369769509),(839,1031448572635545640),(841,227056332455986),(842,968391031027605556),(843,7859159753297231028276),(845,16711606324),(851,1639370194458083372),(854,828762947018973236),(855,968374534258720808),(856,8781677114163687981231),(859,201218077605934),(862,703224901470980851325758570527),(865,1153048513301045438),(866,58488181990141856815158426107096973356),(867,828752501658509364),(868,11474338738489728098345),(869,8523413693781125963953),(870,614083246664772770601980952628),(871,136903694426152),(872,846777895284269108),(873,136903627317288),(874,1040457422097252392),(875,1117010915356762244),(885,841831266384576189692098322438),(888,77379554490087315240247449),(892,34564106562010543295006309156171841577),(893,828760199582089268),(896,9150553418602596343848),(898,69521536635570077950394568),(902,959370087005102132),(905,1117016417478811854),(906,436896998315253785),(907,26297272838396777641328665),(911,1819512527802261548),(912,136904298405928),(913,1017933926738911284),(921,1031448024156020889),(924,1751936540138848260),(925,193520556646417),(926,1769950938648330244),(927,77379738957528052537032894),(928,7047484996355489955892),(930,1823994134176776196),(931,999917329072046230),(932,1842008532686258180),(933,7748326147773932134452),(936,69521536631064828384092313),(937,3547445),(938,12988021090697735634960),(939,15503990999),(940,65288783462737805420044340),(943,24483625863555102978187268),(944,7895593803354762059784),(945,1013431973560164497),(946,8449622215533712015400),(947,14352044320389790793794),(948,3468379729264097042452),(949,207993875794555023565875363844),(950,21542740062),(951,436893149219569672),(952,1022418281489924148),(953,3514653),(956,3449113),(958,3514649),(959,3547417),(960,472950223541218124266982146088),(961,6789185535630768283700),(962,3416349),(963,123159664394264),(964,262470492037476332793191841836),(965,3547421),(966,3383583),(968,3514655),(969,140751448563901),(971,3252517),(972,7139670653092861137403944693342226),(973,6957121540229313494809244426903618),(974,89467889997669974260629512),(976,1121520016703037492),(979,29319144566484843733590024),(980,1771072098453726347272),(982,3547433),(983,14499618272979467206722),(984,69823915646403678327701544),(985,1783483730447679532),(986,968378385771470900),(988,1121500773101920308),(989,986407079945412756),(990,32038674262801896899411984),(994,63145226081519237826628251850025484304),(997,1787965337157812228),(1000,1040442024640192552),(1001,8187789341),(1003,42539961386370695857134147117394763972),(1006,3547447),(1007,229264080805973),(1008,186923084324932),(1009,7139670653092861137406694479200287),(1015,3547457),(1016,8117535783463565893684),(1018,15385413275336244232244),(1019,3318097),(1021,15386223922719415042092),(1022,12987985061900918005828),(1023,15385034964170579607596),(1024,10920936402532599889927),(1027,3449161),(1028,3481929),(1029,3514697),(1031,123709488201918),(1032,122414069795498687861932036),(1033,14610298737421724516418),(1034,9445764413762506719405),(1035,127008962781390),(1036,140752388022444),(1037,569519521387309359252769136775),(1039,968358592548855860),(1040,8191327264457543311495),(1041,8449401510561984184360),(1044,31133049971391630768594973),(1045,7342632904285098229892),(1047,69218862193057785738993704),(1049,3726665689088762912790),(1053,968391031631585332),(1055,7969952819276588195880),(1056,12618036865013211799574),(1057,8449437545957482864692),(1058,7969952819276588228761),(1059,136345280765975),(1060,279256163923705876),(1064,1153045214162182304),(1065,53331683049501),(1066,74960115822792146969419805),(1068,959370085729984564),(1069,14056914436754229215254),(1070,1585350638228398104),(1071,3481957),(1076,3481959),(1085,1032508491654038715962998825001),(1089,569512871704780454913102643334),(1090,51177427936563469212387987540404125700),(1091,794789545334485120562950823961),(1092,16710942750),(1093,12685009052),(1094,136354073264332),(1099,9187437915487169052696),(1100,279256165937201174),(1101,23689936949),(1103,1116993323170717828),(1106,1396163716932059167),(1107,7859141735599247138868),(1108,12483698833),(1109,270246217769017369),(1110,77379738921491008106922118),(1111,968384434159108228),(1113,846777896961876020),(1119,1013427028241260745),(1121,1878047777884643348),(1123,548888),(1124,279245718563242001),(1132,2150190453584401461496005454520324),(1134,64987179102553213584441489),(1135,74960779792986060580134932),(1138,127008962355252),(1139,126454307012669),(1141,9445746396615218036889),(1143,983009018693486864887382687748),(1144,29319661219451688064376857),(1147,842274297670369446),(1155,17614360242809067532637432951517421589),(1157,140754200223897),(1158,968391031362986036),(1159,123709488275613),(1160,454916894383251529),(1163,140751448416367),(1164,125907840344228),(1165,1153052361860325581),(1166,1117016417613095069),(1168,123709823844559),(1172,990910129816936500),(1173,123710025072775),(1174,486422848643457046),(1175,175925887459383),(1176,33551602609416438540681262),(1177,3959873558),(1178,14647097636781151133702),(1179,1130504672009945140),(1184,65289927187891973176582196),(1194,3099300731501848789016),(1196,954848892909838389),(1197,136354408882380),(1198,824254949345116212),(1199,8523368657784918974599),(1200,262463237633895815541051154436),(1201,959367336950964276),(1202,5192866378963204477531896210317472),(1204,262470492037476332793393266734),(1206,229263543017525),(1207,436896996771749917),(1219,9445746396616224612497),(1225,68916741666347340694462600),(1227,74959156884851884319514646),(1228,68009493665100585403318407),(1229,1031424930250530868),(1231,136349240836228),(1259,824250001542791220),(1264,122406174390860263425384454),(1265,175925887426591),(1266,12618036868861838114889),(1267,12618036870511105556559),(1270,18858385502),(1272,702645110458195989),(1273,136354543165644),(1274,1540282755446382614),(1276,3416421),(1278,3468379737509561810952),(1279,3579060201952221798408),(1281,5608481308422950846488),(1282,972895731106570438),(1283,3383639),(1284,3383607),(1285,2287643984011888607252),(1287,3416445),(1289,93695551328666361425813529),(1291,1261055728110739476),(1292,140753462083795),(1294,2951807853050911178760),(1296,1540282755446104086),(1298,186922815889428),(1299,100061396803607),(1300,77379554463063518116839580),(1301,1013427027905683604),(1305,1612349146651205702),(1306,8301994212603360124980),(1307,119302649348120),(1308,119307280056392),(1309,119303454654488),(1311,74957311917710536981536821),(1312,187479550820400),(1313,262472003637517751443241058334),(1314,9150616485490188255284),(1315,101715093651496),(1317,31133049917346786107006998),(1319,1878056575655551012),(1320,3416405),(1321,436900846606368788),(1323,3514721),(1327,1117003217700716560),(1330,3800484190580992712726),(1332,25502113852),(1334,486435494503555101),(1336,2287666510257906286612),(1337,170979897286676),(1339,1860020734655873062),(1340,1013420430231543944),(1341,193520556761119),(1344,959370087072161844),(1347,109963377180735),(1352,105015844151461),(1353,3416373),(1354,3579091736498750930966),(1355,14362550358),(1356,684600475513184280),(1357,119310501748822),(1358,119307279974472),(1361,30528956037004785900658724),(1362,990910679572701236),(1363,7969952819276588228755),(1364,8449568153646620778548),(1365,3726625148993387438109),(1369,3383655),(1373,972894630654926900),(1374,1153052361793077445),(1376,7969930299079092658311),(1377,680077632620388402),(1378,767554863178799545422083964932),(1379,3800358072196891090951),(1381,118211795869897),(1383,2040024),(1384,1017935026518900883),(1387,9187433413538822389784),(1388,1121498015665127448),(1389,27649359932),(1391,483359),(1393,57729159694451596352421896),(1394,1445681871416754184),(1395,116553870204983),(1397,125909249400884),(1400,16711852233),(1405,684600476050317336),(1406,262469585601352524755626270751),(1409,53332622688316),(1410,21475229725),(1411,3579091732649990455304),(1412,16711360564),(1415,83568722632727),(1416,900803498021822473),(1417,1013430326977044532),(1418,25503309946),(1419,3449129),(1421,436896997308858399),(1423,67076719509564),(1425,828762947891413044),(1427,2039992),(1430,13825794191),(1432,77380439942808953041780761),(1433,1013422629590343813),(1434,3514711),(1435,2810167),(1436,30238650376217),(1438,855785096552194183),(1439,1121512867729408024),(1440,65289853400911828973822004),(1441,140753461969005),(1442,8117540287062052216884),(1443,136894969708568),(1445,67077457559612),(1446,140753461969069),(1447,8117540287063797243956),(1449,3468379737511575330847),(1451,75264044950195159594098772),(1452,16711950489),(1455,1531279404348096585),(1457,4501460464282242719804),(1458,1396252227618095129),(1459,8486515704233505390745),(1460,12101501009351378804744),(1461,5704687641),(1463,10331293683938851233812),(1464,1261030437330010129),(1466,47832447229983),(1467,77379554463057470266015880),(1472,88556251396616849887117316),(1474,1153058408234655928),(1475,1153045214095024288),(1476,8301958159064376705157),(1477,1013422626637553797),(1478,8449491592452016078900),(1480,229253879201852),(1482,224857241919534),(1485,7379400274594278998037),(1486,123709756252305),(1489,14942159953224739758086),(1490,11474370266437979136041),(1496,2287643984011888607240),(1497,2793753),(1498,3136315801445440061448),(1500,3481897),(1501,7248150557),(1504,56829324605287432133439569433671221335),(1506,382851049981132820),(1508,25502367773),(1509,5608247095405817815064),(1510,1261038134985170951),(1512,1396146123605008409),(1520,1031448573777313925),(1521,15237402456538739040278),(1522,1040440925128540292),(1523,2693494877130267500566),(1530,62870636653085369849487502),(1531,819708464871432246),(1532,25501859891),(1535,972888033719361671),(1537,1126024165952250003),(1539,436889300056219665),(1540,12618036865012607426579),(1541,7181353014),(1544,136902688047257),(1546,255046176679795866753950859272),(1550,9187491968584946090036),(1553,436896998114246687),(1554,68912572197726342016024649),(1555,175925887311889),(1559,3579060207452397428767),(1563,8412165710906445676599),(1564,3984951630218375274556),(1565,140754200207513),(1567,279253416688271382),(1569,1771072099553237975048),(1570,123151745278007),(1573,47834460495901),(1575,10920801280799883444249),(1578,15237506057473788264470),(1579,1531271707766267929),(1580,136904298913976),(1586,117657945956485),(1587,7969822190145161576581),(1588,120410953269398),(1590,1117010917370028164),(1591,8302003222551192674454),(1592,423386199433068564),(1593,900799093062967305),(1594,3657466507238176405808966495660835705779855381),(1595,136904298799288),(1596,2941269),(1597,896317493198864519),(1600,7969822193993922060423),(1601,3800421139085892173844),(1603,186922815889476),(1607,1265619802891370516),(1610,65289410679057909577621637),(1611,1071983720074371111),(1612,136904298922168),(1613,8449626715836416032917),(1614,1013431976379195542),(1615,1035945576267300947),(1616,1445703312832929799),(1622,1153052361591693488),(1623,47189743978921096183509524786616369169),(1625,1013428677844189334),(1626,255041945254959779763485745174),(1627,1878056576058302537),(1628,127007486189734),(1631,68916926151808524284928198),(1633,117659959222405),(1635,636369190424472543453699539080),(1636,9187455929888497270838),(1639,13208332683068834390054),(1641,3136252751050656874504),(1642,125909249663177),(1643,123622995615123215393153049),(1644,7969952822022145908869),(1645,8523409190730717003911),(1646,175924612145169),(1648,109961632350269),(1649,11438134369258574372886),(1650,29058646064),(1651,1130533264211607716),(1653,1396163716931960863),(1654,1117003218775326857),(1656,215423632314687558549367865361),(1657,1035942826683719814),(1658,136343133036567),(1659,1445681871416770596),(1662,1013430327178879126),(1664,12544240880419002884121),(1666,382843353399721992),(1667,12544240881519320178708),(1668,3800308532600855928854),(1669,25502253107),(1671,13208364209366676987945),(1672,193520556793887),(1674,124831036734132739109339158),(1675,228715062370391),(1682,1396149973036507155),(1684,1261054626988498963),(1687,3136225745946171088916),(1689,16643514423),(1690,175925014814737),(1692,13208332683067693391913),(1693,65289669037080275546341511),(1694,13208332683068297371689),(1698,3468379745755899019284),(1699,62870636594536924620849285),(1700,99135643833552435346219033),(1701,1008928926910300366),(1702,62871559003799854209179781),(1703,119996218156275477900419097),(1704,1261048030589820950),(1705,1261038134314082312),(1706,62871780364736985262334088),(1707,3113067),(1709,3113019),(1710,8523368657784785150088),(1711,16644276285),(1713,136354073288905),(1714,999919528296767638),(1715,262470492148165809933201719312),(1719,3948067158065498464297),(1720,53332622671920),(1721,1396146124343336982),(1723,8412152194057900466201),(1726,208913987674157),(1727,229254953082957),(1728,68916741670855888258367620),(1731,1121520008716419096),(1732,208915397386285),(1733,13209454080476299665487),(1735,1603340847884836932),(1736,102762605759835960454053894),(1737,127008761372873),(1738,8449599695888791535749),(1739,905332389907144840),(1742,108312969494662),(1744,21475319839),(1745,1603336999258398793),(1748,137454457438398),(1749,123709487784081),(1750,1396146124410314777),(1754,15503769766),(1756,1878056575655616589),(1757,16711868629),(1758,67707889651730002742575252),(1759,1116922946707988488),(1760,1711554781082427469),(1761,110629920827419988448559150),(1764,46733808091196),(1766,1819512527466668073),(1767,436896997912944662),(1768,1261048029516054545),(1770,67103352950441142543122578),(1771,136343133069337),(1773,2941239),(1775,1878047779361161236),(1776,2693503890926592098321),(1777,1396172513025081391),(1778,2287666507508657471496),(1779,421967749342211455522458759613479662010372),(1780,3456759802610970293228846808983953707041439748),(1782,15089733919008555704326),(1784,21475205137),(1785,1585320400450560031),(1788,229253879136276),(1789,1585320399376474135),(1790,881501563282706316697627066372),(1798,3579060197555785949209),(1802,136904298659993),(1804,65288783485265699161669767),(1810,436896998113927190),(1811,1013427027301343385),(1814,436900846740406294),(1816,140754200109209),(1824,13208620914545437368393),(1831,792313664997628419433094840351),(1841,53332421566486),(1842,25503989805),(1845,1531276106215890964),(1846,1860047126156558374),(1852,2213857015963387609108),(1853,140752992321747),(1855,175925551824927),(1857,436896998114123807),(1863,127008761307337),(1865,140754267463902),(1867,8376890211578125316253144548843529),(1871,1013428676904648840),(1872,127008694149296),(1875,123709488275606),(1882,1040450275608510671),(1883,115154243088435036375621705),(1885,175926021529617),(1888,16711950552),(1892,170978085101599),(1893,16711950551),(1894,28412966823205623187103769),(1895,1396214294936739878),(1897,77379554490088964775714969),(1898,1333105624627838993),(1900,436900846740611092),(1907,1071983719337238694),(1908,17614360255194815450199064448174727207),(1909,7563957791726800871560),(1916,16711868617),(1918,175934679687228),(1920,262470492369558262365773406226),(1922,8080498149338322731155),(1926,1013428127752831126),(1927,421967749342159458715783104809592705564676),(1929,140754200305877),(1931,15237433991081979469849),(1933,9445746397714998100125),(1934,1540281106178498585),(1937,31133418915280303409061913),(1938,15717068780757343856017412),(1940,26296055177628833498177540),(1941,8301827550826086908040),(1942,127008962699465),(1945,436896998113927193),(1946,1116994424628510761),(1949,16711753881),(1950,16711950537),(1951,14942245541958624911366),(1956,1022438075987951764),(1957,1261055726500126728),(1958,140753326710833),(1959,119311306506264),(1961,1121515609998917656),(1962,1116979029519540358),(1969,3209981193195327004680),(1970,7416370328338242347144),(1972,14906410421716219519017),(1973,436889297707237393),(1974,120410952876103),(1975,999917878961954963),(1977,1031444175731146949),(1980,1062975419295572101),(1983,7859249834636969451655),(1984,119687567288493311217205314),(1985,15503991003),(1987,270246217567690774),(1988,10957820880733260390441),(1989,990909029500002437),(1991,11437373172956055117849),(1993,10920927384338698674184),(1996,9187487472685860585624),(1998,936859236699774985),(2001,11363649245956354228265),(2002,24741763383304),(2006,8486186851289075605528),(2008,436896998315253782),(2009,1531279404750774345),(2010,487301963791058876397327476192998517260292),(2011,262463237744567271133242507268),(2013,1333121018059104264),(2014,13134536697925339521029),(2015,193520556679241),(2019,15089828501747556081668),(2020,14499438108649850052614),(2021,12101519029247312207942),(2022,1441185969645920293),(2023,15238046488879988138039),(2025,14647106643980540108804),(2026,435579043897361968613270922093486078681105),(2029,1878056575655624781),(2033,25502244917),(2035,11363649242107258052628),(2039,122113314174700370147098665),(2040,1116946039740973081),(2041,9445746397714729664665),(2045,1387137825308483604),(2046,1013420430366113945),(2047,15504023750),(2048,9445746396615218012313),(2049,140754267463870),(2053,12101455965657785245703),(2054,13208364209364596613161),(2059,8117504253867792375965),(2061,11843233081519421972505),(2063,1153045213155295407),(2069,9445854479157916598344),(2080,14906410421716353761321),(2082,2150098843603495085129571208699910),(2083,1261055726500126740),(2085,1153058958460182727),(2090,89462466222551896017911816),(2091,1117002668414541833),(2092,125909249589285),(2093,15089819494548301324294),(2096,10330568534579856269337),(2097,84633957858852359148658713),(2098,1116978479696093205),(2099,108202661339699891323461673),(2101,1022613434336321741398120587289),(2102,13134536697924534214661),(2103,3210003715043230949396),(2105,3800421130838347161625),(2106,3800421132487614603289),(2109,8486511133003174191143),(2114,262463237929012188375112933380),(2115,262470492037476332793191866409),(2118,175925551816745),(2119,1333156204310241297),(2121,53332152868895),(2130,13208364209366677250127),(2132,1010191112170163810792387452994),(2141,554657587691292767194385293337),(2142,1013428677844287623),(2144,3800452665380647936007),(2146,8302030245798761529416),(2149,127008962699471),(2150,1013431976379195590),(2165,194069506760709),(2168,153933305790469),(2169,463918594066161671),(2172,15504023687),(2175,968374535534575763),(2177,16711606425),(2178,136904298651801),(2181,963853893275656326),(2185,16711868569),(2189,122113314174698170788184105),(2192,51509349614293674749765282574907785220),(2197,436893145997950984),(2198,16711950549),(2210,123160135065756),(2215,2924897),(2219,1153047412447191216),(2221,14647043593583743614985),(2222,999917329072046233),(2223,1040457422366949576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c630a81e10bbd 0xc4e383bf1211 0x193c27389f281a7 0x28fc4dd41278c92) (w 0x34e069897e8273 0x17e47138735024d 0x16f406988e9044e 0x34e00989d1006e)) (q (w 0x271c4ef89ad0272 0x2dda093c97f0006 0x179447482270e6a 0x242420480d31376) (w 0x171c2a180a50976 0xc4e3897f024e 0x34e00989d1006e 0xd8416c81f30af9))) (q (q (w 0x4ee14685648273 0x16f41d781d501c2 0xdc00989d101a6 0xbd40b4872a81c3) (w 0xd1412c82bf073a 0x41c39a89f31032 0x34c1d780e1113e 0x38601b801313a2)) (q (w 0x4740e982270271 0x52c2af819106c6 0x27442de80e10412 0xdc06983af0026) (w 0x73c09d8f5481c3 0x242441488e9044e 0x4c4e8804513ba 0x26ec01b80d3075e)))) (q (q (q (w 0xc4e389ad01c2 0x27cc1a28818820f 0x23a41308b8b0592 0x2774532882913b2) (w 0x227c48487350912 0x4c4e8810702da 0x26ec01b80d3075e 0xc4e389ad01c2)) (q (w 0x5e0a98016820f 0x134c1bf80c91119 0x3d54782801708ca 0xd1415a882911d2) (w 0x1cd41b083a31212 0x6441b1804513ba 0x41c104808d0132 0x271c4d680e11376))) (q (q (w 0xebc00989d10006 0x22b200bc03701a6 0x1cd41b0866f068a 0x34c1d78003008a) (w 0x5c2e385430976 0x11600989d1006e 0xa3c1ce82f50929 0x227c0ca803f04e6)) (q (w 0x29474f84bb008a 0xebc00b85c70a86 0x274401b800301a6 0x8ec45b40178026) (w 0x14c06f403f93e6 0xb7417b80c117ea 0xc82022c2110416 0x9d4442811f0032))))) (q (q (q (q (w 0xab4123824b04f6 0x2c5c49089d91daa 0x1fa42de8a9310f6 0x312c21189bb0fce) (w 0xc4e389df133a 0xfac00989d1006e 0x5c19e89ad00fe 0x20a4484401991d2)) (q (w 0x3e4c43d87a48183 0x27cc30f80ca8193 0x43c32440cb8e6a 0x223401d85ef0afa) (w 0x191c40c853d05b2 0xdc06489d90196 0x23a41f58735024e 0x5c19e89ad00fe))) (q (q (w 0x32600989d11242 0x14cc35f8b4d1031 0x49c39a87130c4a 0x4c4e889dd0032) (w 0x30606089ba8033 0x23a400189c70032 0x8ea00cc9ad13ba 0x1cd42de82b113e6)) (q (w 0x22dc06080cb8456 0xdc4e389dd0032 0x23a44d6801313a2 0x16f406440198006) (w 0x30601b801313a2 0x189429984931d25 0x274400c87350193 0x1c4c06040d38026)))) (q (q (q (w 0x205c4ec8aab1376 0x4c4e8801701a6 0x30600c88e9135a 0x26ec2a78b4314d9) (w 0x30445b85490196 0x23a439a80190d72 0x274401b8003138e 0x10f47c440198026)) (q (w 0x11bc57140c19f26 0x3e0c38789dd0e56 0x192c78d851d111a 0x952069c23f0e6a) (w 0x3b5415682470496 0x1fbc3d687530832 0x457c4ee89e5107a 0x26ec2a780c113b2))) (q (q (w 0x27cc29e864f0b7a 0x1fc19e80d30c12 0x5c4e389df133a 0x1cd400183ed135a) (w 0x64113823f1212 0x34e01b801313a2 0xd1c4548b2d11ed 0x7240e3805301ea)) (q (w 0x223406180451eaa 0x22dc2a48b9d130e 0xdc113823f01a6 0x274409380190e6a) (w 0x2bc67340458026 0x27643f382450d56 0xcf406084191bc2 0x153c1f6801700fe)))))) (q (q (q (q (q (w 0x271c4d685f91376 0x1c9c17a84010006 0x17ec4f988190d7e 0x1141bf81270e6a) (w 0x2be00989d10032 0x20640578267116d 0x1142fd837f13e6 0x274409380190e6a)) (q (w 0x21544e340198026 0x290439540458006 0x4f421b85e30ae2 0x26ec74f86050a9e) (w 0xc4e380330a06 0x1cd432388e907d6 0xdc00c85c70a86 0x191a057c01313a2))) (q (q (w 0x3062a1873501d2 0x32bc4ee86b32149 0x2acc3b9800d0e5a 0x1f1c3e784010816) (w 0x26ec09e8fe714e2 0x2bc4ec824d0182 0xfac4e389df133a 0x23a44848017067a)) (q (w 0x642e387350006 0x2be00989d1006e 0xe8c08e8e7b0535 0x72c0de81c306c6) (w 0x7cc057808f19da 0x206432382d505b2 0x11439a85430b8e 0x644848017067a)))) (q (q (q (w 0x23a400989d1006e 0xd8c45f816a811f 0x29c420083a10dee 0x3ed2057c11f038a) (w 0x2d423a81dd0ca6 0x7f465781f913ba 0x102c5598773001a 0x1f1c3e78401080a)) (q (w 0x4f40598fe714e2 0x2bc51589bb0a9e 0x271c4ef899d049a 0x27cc599889f07d6) (w 0xcf40228003011e 0x274400c8909002e 0x11601b88e90026 0x276422788170fad))) (q (q (w 0x23c4f98625008a 0x150c01b85c70006 0x4c4e887350032 0x205c4b28ffc808b) (w 0x1cd47f986250b8e 0x1f2c03582ae811f 0x77419e841907ca 0x1f9c0fe81f9016a)) (q (w 0x1f3c5498bb90ee6 0x93405983750f9a 0x153c09e808f13b2 0x27cc4dd83f709de) (w 0x1147f988eb0486 0xc4e389df133a 0x644848735002e 0x23a400989d1006e))))) (q (q (q (q (w 0x25640308998802f 0x13d4277831f0b3e 0x199411d8a2913e6 0x22dc050822b0196) (w 0x642a185c7002e 0x4c4e88735006e 0x400448e8ff2802f 0x1cd400b8045844e)) (q (w 0xdc00989d10032 0x5e125865e8027 0x4a00cca97119d 0x37b485440379112) (w 0xdc45638dcf152a 0x1dba030c34f02fe 0xd3c16f406b8a4a 0x2be45588fc811f))) (q (q (w 0x1a447f18c551121 0x2d653d89028167 0x3c3c284808320a9 0x1f543d2875b184e) (w 0x50c3a2873d0fce 0x153c1a7867d04f2 0x4fc0958b6b07da 0x30657e88ba8107)) (q (w 0x128a069c0f31199 0x44b44de40e19d2e 0xec4057897481d3 0x4c00183ed164e) (w 0x1e64842889a815f 0x18d41ea8d5111fa 0x20400b80b90246 0x262439880d71346)))) (q (q (q (w 0xfb405789af1386 0x26bc07480030026 0x112a057c0030026 0x2be05780030ad2) (w 0x182458f80a710ad 0x131c03085251f7e 0x5fc2378dcf1cc6 0x29e1f6906e80c3)) (q (w 0x2b1c6f680b300c1 0x10b45ba803708de 0xfb4057817f069e 0x333c13e833e806f) (w 0x21a420c8dd104a6 0x1f643f287750f8e 0x5fc38f8f8f17c6 0x1861a78ac708de))) (q (q (w 0x2a4c3f28fcd06d9 0x36b420487d51412 0x1d143df806111fe 0x4cc1a78ac71f92) (w 0xdc4e589cd0246 0x4057842d014e 0x149a01bc3ed0026 0x4c01b80d7150e)) (q (w 0xde10780af02fe 0x11bc0f48bf7015d 0x25ec1f680d712e2 0x2bc01b897712e6) (w 0x4a01bc0130002 0xba420c40a79e26 0x2b9c5f187e50f8e 0x3f243a287bf00c2))))))) (q (q (q (q (q (q (w 0x2b1c73c81330246 0x26dc1f6817f069e 0x10b405389b508de 0x2bc01b80130002) (w 0x2ce79e801280c3 0xdc03080a71342 0x184053897280c3 0x2dac00985b7006e)) (q (w 0x4a01bc0130e62 0x6a401b829f164e 0x29e79188f280c3 0x3a05cc29f164d) (w 0x44b44c640e98a82 0x44b44d240f38026 0x288408540f58066 0x18448308775140e))) (q (q (w 0xdc057890302f2 0x41e009800113b6 0x1ac5078fe3098d 0x3f1c3fc83cd100a) (w 0x19840f8801708d6 0x11bc01b808107da 0x3e8a00bc0af020e 0x1eb43a98fbb11b2)) (q (w 0x21b45b48dc28217 0x21fc1ef810b101a 0x9ec09987490e8a 0x35bc0ed835304ea) (w 0x5c1268653182a 0x41c23780370102 0x41c79188f5015e 0x272a00bc037015e)))) (q (q (q (w 0x4c00089b5225a 0x44b447f4107802e 0x19ea085c013002e 0x21041e086e50626) (w 0x281c5598c551012 0x1dec30b86150246 0x41844fe81b30eea 0x2041f6810b02f2)) (q (w 0x2bc083846f006e 0x315448b88188217 0x28743ba86090a3a 0x23ec0bc906113fa) (w 0x4c03087310216 0x41c23780370102 0x3cc4c24037815e 0xeda00bc017006e))) (q (q (w 0xbd435f8037969a 0x5e5b5801680c3 0x44da8af11351 0x18441f68e2c81e7) (w 0x6a406b88f9017e 0x4c39880af002e 0x23ec0948204820f 0x2bc316810707da)) (q (w 0x1cc406b902a815f 0x35e0578013002e 0x35c4d08f3d1361 0x2dac00b8013015e) (w 0x2be2e183ce802f 0x2bc06bc5b71189 0x26d42e186ce820f 0x2552085c00111aa))))) (q (q (q (q (w 0x6408388bb077e 0x1cc405780170006 0x2d4c47d40af8026 0x11bc05780d30252) (w 0x5c00c80130216 0x2352057c62d0006 0x44da80171876 0x2e2083c0130e62)) (q (w 0x22ea05cc0130712 0x6423783ed1636 0x41c11c8003002e 0x23c47d410b8026) (w 0x2bc083810b01a6 0xc00b80190026 0x28dc5678012811f 0x1e1a047c017011e))) (q (q (w 0x4c0018017225a 0x17ac2f740af811e 0x42e5ac88cc820f 0x1e1c0578013002e) (w 0x23e0018017011e 0x125c2b48f990025 0x4a057c0030c5a 0x23c057810f8776)) (q (w 0x8dc3f38f68815f 0x10fc095874507da 0x231c295893510e2 0x153c1a780af04ee) (w 0xc00b8019011e 0x476009800113b6 0x378c4f386b72019 0x1f5441a886708de)))) (q (q (q (w 0x21e409b8237023a 0xfb4295893510e2 0x231c1a780af04ee 0xc00b80190a9e) (w 0x213405a40af811e 0x2354881897a816b 0x5c05780130002 0x4c0018f98823b)) (q (w 0xecc47941238ad2 0x48c0578013164e 0x11bc61184970c5a 0x5c00c854f023a) (w 0x302057c08f0006 0x2bc3c3872111ae 0x6404783ed0026 0x1c8406b8003002e))) (q (q (w 0x5c05787870e6e 0x2e2060c0130006 0x1e1c060801316b2 0x2e600b8003015e) (w 0xdbc1ba8ffb0d19 0x230c41888670ea6 0x23c1f688c7144a 0xc00c846f11ae)) (q (w 0x5c009800111aa 0x19446e140d78182 0x20e433482cb10d2 0x1c6c4f2869f0d4e) (w 0x21c443c87090c2a 0xfb446383a9084e 0x446a846f11ae 0x22ec095801311a6)))))) (q (q (q (q (q (w 0x10e421b8a0f01ae 0x642a78a510ad6 0x47604780170006 0x1b9c328905906d9) (w 0x2c445ce800e8247 0x140435984a51236 0x20e440488690cea 0x47427d861713ca)) (q (w 0x15ac21b8123082e 0x125c2a78a9314a2 0x6423783ed0e6e 0x234c060800111aa) (w 0x35c4f888bb0026 0xc0578787011e 0x1aac7a6411d802e 0x86440c849f0832))) (q (q (w 0x210430486170c2a 0x1f9c402883513ca 0x35c09588bb023a 0x1e1c39b854f11a6) (w 0x235c04783ed015e 0x6423780b9118a 0x4c00088d50006 0x235415180c1002e)) (q (w 0x6404780130002 0x2d640608003002e 0x5c05787870026 0x2cc46540af8006) (w 0x213442e40b3802e 0x2cc3c3896d0173 0x6404780af11a6 0x2e2059c003002e)))) (q (q (q (w 0x6404780b3095a 0x1e1a059c003002e 0xc00b80b31b0e 0x43c059c013015e) (w 0x471889a88173 0xecc79d89708183 0x22446ab40d7964e 0x35c1a780830d26)) (q (w 0x2e429587310182 0x2bc2a788c70026 0xc00b80190166 0xa1c1cf4003811e) (w 0x2e2400886f88027 0x14f422e40118186 0x1b0c0308322802f 0x20e39a915f0a66))) (q (q (w 0x16626985f100b1 0x6a047c03309ee 0x51c74f8cdb08aa 0x2a9c11640af8b72) (w 0x134c00782430692 0x1cd475085b9015e 0x13a2057c0331f06 0x32440b40b3814a)) (q (w 0x16247e540b98e6a 0x22400d40c19f02 0xac4206800e8193 0x152406bc73510a2) (w 0x39fa087c5bd0456 0xc391411d99ee 0xdf43478f7303d6 0xc32a88e52196))))) (q (q (q (q (w 0x1b542af8be48247 0xc87c8fff078a 0x4ae0b28432824f 0x4ce00180470dfd) (w 0xc1448aeb07fd 0x229c3b8838706ba 0xc0ae825f148e 0x2f8c64b8392826f)) (q (w 0x256c36b859c8273 0x3d3c2ad883b0a7e 0x5ca09dc0030032 0x22da09ec5852126) (w 0x2772065cebb0196 0x33ac13c813f8106 0x161406587e51412 0x32e275813d0812))) (q (q (w 0x2f820a1ca0903c5 0x24220a3c00304d2 0x32e09b813b0196 0x236a058c5550161) (w 0x5441c140cb8196 0xc095413782fa 0x4ee67a80ca8257 0x3fc4cf848b1035)) (q (w 0x415c3b5882f1046 0x6c4878806700de 0xe242168569036a 0x156c01989ad0196) (w 0x8d41fc836b0246 0x52e001825f11d2 0x34446f9827d12d1 0xe242168bd113c6)))) (q (q (q (w 0x1fb442b89091f7e 0x1dd43be877f1412 0x277c09d89330296 0x48c4ee8033135a) (w 0x32c12f801512b6 0x3b245e8414b8006 0x9c40abc90902a7 0x208a0b4c3f30196)) (q (w 0xc03390570692 0x5ac09d81b482d7 0x32c019814b02d2 0x100c20384c08277) (w 0x215c38e841d1f7e 0x1dfc2828a0f0fda 0xfcc09d87770efa 0xcc4d686590296))) (q (q (w 0x1e4c42c413b93a2 0x42f4866899f19e6 0x48c28b8735101e 0x156c019825f002a) (w 0x271c09d85a50256 0x14143c441238006 0x9f40b581b500d6 0xe2421681a304e2)) (q (w 0x373c731893313be 0x27744d6846f02fe 0xcc0658123024e 0xc09b406b93a2) (w 0x22dc2048cf0824f 0x17e44f986891212 0x2b6a09bc17f135a 0x4dc6af813b97c6)))))))) (q (q (q (q (q (q (q (w 0x48c4d6846f02fe 0x5469980cb0066 0x56001806b04be 0x5405cc0b913b9) (w 0x2cdc194401580d6 0x43c40d887b32242 0x4ec3ba83f1036a 0x24cc1c4842d17c6)) (q (w 0x3b2035c46f02fe 0x3b62d28c9d19fa 0x26b404082791b7d 0x48e0658033002a) (w 0x36fa09bc1772255 0x1cba0a5c9ad0102 0x1ae4191870f0c4e 0xe2409189dd0482))) (q (q (w 0x199a091c9c7002a 0xe2c0938abb0636 0xc8c79a851117ca 0x1aec0a390f91ffe) (w 0x277432a838911ca 0x3c4d6801520ea 0x18b42e981ed0f76 0x32c0d481230b0a)) (q (w 0x51e00182350066 0x51c4e885850105 0x32c091907513ba 0x20e01989ad002a) (w 0x3cd432089370715 0xe2487c8fff0646 0x41d44ee85850352 0x26b400a80cb0246)))) (q (q (q (w 0x5600180830066 0xb04139831d1679 0x20e001828d0376 0x4ac0cd819d0035) (w 0x2912065c5a501da 0x236c00a897f02ba 0x20c4cf40ed8006 0x6ec2f081271552)) (q (w 0x544bf835b04be 0x37423341238006 0x36542a882070a6a 0x80a095c003046a) (w 0xe9c87f83250402 0x4ac636899f0156 0x301c45b88a901b6 0xe140f583dd0d82))) (q (q (w 0x48c0d489ad07f2 0xcc07680cb13a2 0x8d41ad8367076e 0x2ae001801512fe) (w 0x37cc6d090871c9d 0x295c3f58fbf1a22 0x9c415587ab1772 0x9141348c6d074e)) (q (w 0x2044ce89df0156 0xcc07689ad0246 0xd9c1db80cb13a2 0x544bf823506b6) (w 0x35c2055c9090006 0x1d1c30482cd208a 0xedc1ff814f0786 0xc0ce804306b6))))) (q (q (q (q (w 0x1dbc7b6888c81b7 0x14c28e85350a82 0x67406d83470602 0x23a4040899d13be) (w 0x1f8a029cc07116e 0x141419880db90ae 0x5b46a88be70efe 0xedc1ff83a70786)) (q (w 0xba095c00306b6 0x1a2c28c8cf30992 0x100458186090b46 0xbe001835b074e) (w 0xbc636845f1ef1 0xa6c09586ab068e 0x26744ef888b00a6 0x301c45b855b007a))) (q (q (w 0x48c4d688e907e6 0x2ac117803313a2 0x6a400a897f0196 0x36a017c00301da) (w 0x1dfc282840b080a 0x14e1f981b705b6 0x47c1ad802f0709 0x274405588e900a6)) (q (w 0x20400a897f0196 0xcc4d680ed0246 0xbe00189df133a 0x3efc6888df309e1) (w 0x1eac5078a570e3a 0xe9c13882ab0f4a 0x9a47d283b718da 0x1964017824504ca)))) (q (q (q (w 0x48c040835b133a 0xfcc01980ed135a 0x32c4e880ab11d2 0x2424001801512fe) (w 0x27fc484402f938e 0x20401e89dd08de 0x26b401780ed0246 0xc00a897f0066)) (q (w 0x345440482ea80a7 0x5e483087750ef6 0x994355890908de 0x20406c87351032) (w 0xbc23780ed0246 0xf44ee8033135a 0x14c4e8801512fe 0x15a45a340158006))) (q (q (w 0x36ec00a402f802a 0x2ae567801480a7 0x32e00184250029 0x36e13c80810ec1) (w 0x270405580050196 0x54000805312ea 0x17e45a74005805e 0x11bc525402f8006)) (q (w 0x2354076cb0f00a7 0x15a405585c3146e 0x32c00a8001000a 0x87c03689e08157) (w 0x282c5d886111b9a 0x10b454388f91a12 0x41d44d5827902fe 0x5fc83a80f51266)))))) (q (q (q (q (q (w 0x1406580ab0066 0x3f3c3ba40f5802a 0x3cc4e58081036a 0x42b4912d01ea) (w 0x2ac0bf80cb002a 0x225c00a40ab800a 0x25da07ac0ab0006 0xcc4b8912d014e)) (q (w 0x2ac4bd80cb000a 0x1607a80150002 0x1e4155802d0945 0x52016c8030f46) (w 0x1600180050d36 0x560018a4711b5 0xa745ff82311901 0x12e4052806304e6))) (q (q (w 0x16d4001828904be 0x6c04c829c8067 0x213408f8df8814f 0x22dc1ae873b0706) (w 0x234164834906d6 0xfcc4d687b1014e 0xa2436388e90066 0x1400a89bb11b6)) (q (w 0xc00c825f0c5a 0x16d424b811a8067 0xcf40c784bc8157 0x1b5c0e08c3f08ae) (w 0x3aea065c5b502da 0x28445b833d15ca 0x2464281824500ce 0x242420480cb0156)))) (q (q (q (w 0xcf43d340cb8b6a 0x50402040f580fe 0x5f41c6801b0faa 0x18b41c28021069a) (w 0x89422d80051376 0x2fe41c640418006 0x1f943f38a09141e 0x102402083dd083a)) (q (w 0x1b8c53b40419212 0x278c3e9811b8fca 0x1072091c3f30812 0x46e1f987d30236) (w 0x4ae47481231211 0x14d46aa41418082 0x7ac0e68eeb001e 0x89408b81ef1152))) (q (q (w 0xc2b1874b01fa 0x1b5c010801b0256 0x994134837b06ee 0x26b407a88b70282) (w 0x12a44ee82790196 0xc019800512fe 0x2ac22b86d68197 0x45e0018919171a)) (q (w 0x1bcc33f82010e95 0x2ac0ea8cd519da 0x45c13486d70d9a 0x9e409188e908b6) (w 0x16d479689dd1212 0x1fac20e41178006 0x242415584091772 0x73c368806707ba))))) (q (q (q (q (w 0x9a422986d70036 0x116c0208225048a 0xc4d680f5116e 0x12a44ee82790256) (w 0xcc065897f022e 0x236c4e38003000a 0x2bac37a83668067 0x12c44dd40418006)) (q (w 0x106a019c033000a 0xc5288a0f162a 0x416c13f8c3e8197 0x24cc69784c7059e) (w 0x13fc0bb84091a22 0x242407ac6310c6e 0x144dd89df098a 0xc4d6836513ba))) (q (q (w 0x136c0b887d4822f 0x242407a8bd109ba 0x297c1a4882304e2 0xd944ee8117116e) (w 0x26ec31b89df135a 0x1e2208bc003000a 0x14146d08a091ae6 0x221c68884210eea)) (q (w 0x13fc0bb84090a96 0x4ae7df86310c6e 0x144dd81171212 0x4942b6411793be) (w 0x1b8c3708de31bd2 0xd941ee89dd0196 0x277c32c89ad0ffe 0x283c6ad8a5104be)))) (q (q (q (w 0x50600180051376 0xf7406586e316c9 0x50466b88750ff6 0x1f743bf8a0f1cca) (w 0x215c42690eb0fde 0x26ec12f8659022e 0x36fa08bc003000a 0xcc4bf80ef00f6)) (q (w 0x29445078dc08283 0x2f4468887d51ace 0x50448481478c6e 0x3bc31b863109fe) (w 0x45c00289bb13be 0x125c4bf842d0066 0x356c732911a8283 0x1dfc5078bcd1022))) (q (q (w 0x215c42690eb0fde 0x26b42ed890882d3 0x144dd81690282 0x25fc216811713be) (w 0x1f7c33540338066 0x28dc38141178cda 0x125c0028ad70283 0x1094019416b8006)) (q (w 0x172c04341718006 0x2f2a0b9c0030066 0x231477c80190a9e 0x5ae019816b02e6) (w 0x5ce0018b090065 0x45c1c287d51d9d 0x1e426141178006 0x1f743d68e7f0556))))))) (q (q (q (q (q (q (w 0x215c3d688010fde 0x9e408e83310fc6 0x45a03cc3f107c6 0x32a08bc0051936) (w 0x18c4529884d0dc2 0x1acc73688268197 0x182430987271b22 0x47c50180430196)) (q (w 0x1bb437a8651070a 0xf7403c8245022e 0x9e400288cd11ae 0xc45d84091196) (w 0x143c0c38f248087 0x1f9c504802b1bf2 0x1024021841d0fca 0x1446688d51176))) (q (q (w 0x22ea015c1f70006 0x9e401588b90246 0x23545938731008e 0x42168173118a) (w 0xae001816b0066 0x1daa021c0030849 0x430433c821f00ea 0x9e409488fb0ed2)) (q (w 0x18b400281f70006 0x4640a988fa80f3 0x9e4567830d00f2 0x125c00282f30086) (w 0x1024464814680f3 0x18c431b84ff02ee 0x9e447e80cb82d2 0x1e4000820d1382)))) (q (q (q (w 0x3be45678043092e 0x24141708902822f 0x10c08b87150233 0xca03cc0790002) (w 0x1c5447941179df2 0x1e44b9811712ea 0xcc015842d000a 0x9e433c88fa80f3)) (q (w 0xbcc4d080430102 0x32c47c4117800a 0x44d589a904f2 0x39aa065c1170086) (w 0x9208ec1b71766 0x2042ed867904f2 0x1e9450782808253 0x5ec024833720b6))) (q (q (w 0xfa42008bb1028a 0x228c521826f023a 0x3efc28e851f0c12 0x9e431b86310e76) (w 0x1964482890302d2 0x161409480030102 0x32c56787310b9a 0x431681170086)) (q (w 0x1e421680050352 0x5c2019c0330056 0x25cc4be89710526 0x10b400280790066) (w 0x25c00d402b8056 0x216c6ab40338116 0x9e40bf82e10d22 0x1e644389e28093))))) (q (q (q (q (w 0x144668ad71c29 0x144d889bb0006 0xc1e440978056 0x45e00183828197) (w 0x10aa08ec00307f5 0xc1c041298006 0x51e0018384828b 0x8d20a9c003070d)) (q (w 0xc0a441698006 0x54600181508293 0xde20acc00302b1 0xc0b2416b8006) (w 0x5c6001837a82cb 0xd6a0b9c00302f9 0xc1ae417b8006 0x61e001826482fb))) (q (q (w 0x13ca0c7c003097d 0xc56b41918006 0x66e0018596832b 0xb920cec00315b1) (w 0xc31741b38006 0x7060018694837b 0x1d020e1c0030df5 0xc3ac41c58006)) (q (w 0x7260018770838f 0x24da0d3c003034d 0xc2eb41cb8006 0x786001869a83b7) (w 0x35da0f1c0030ed5 0xc2a941e78006 0x7b600187b883d3 0x1fc20f7c0031165)))) (q (q (q (w 0xc40f41f18006 0x7ee001884283e7 0x24a2100c0031219 0xc25542038006) (w 0x8260018940840b 0x266a105c00312b9 0xc792420d8006 0x84e00189d6841f)) (q (w 0x1e0a10cc0031e51 0xc522421d8006 0x8860018696843f 0x2a02115c0031549) (w 0xc1eb422f8006 0x44e00181128467 0xf211ac0031bf9 0xc60e403d8006))) (q (q (w 0x9060018b22846f 0x258a123c0031681 0xc51a424b8006 0x94e0018b12849b) (w 0x1fd20a6c0030299 0xc1d542558006 0x98600183ac84b3 0x116a132c0030771)) (q (w 0xc0ae42698006 0x9d60018b4482bb 0xfe20afc00302bd 0xc3d042778006) (w 0x59e001816684f7 0x97a023c003008d 0xc523425f8006 0xa2600186cc8503)))))) (q (q (q (q (q (w 0xf6a082c0030209 0xc33f428f8006 0x976001825c8527 0x159a010c0030041) (w 0xc2bb429d8006 0xaae001861a853f 0x6ea156c0030769 0xc12b41bb8006)) (q (w 0x21e001808684af 0x1d92157c0030d8d 0xc2f042b98006 0xb060018486857b) (w 0x1602165c0030e19 0xc2f942cd8006 0xb7600184ae85a3 0x6fa16fc0030d59))) (q (q (w 0xc2ca41bf8006 0xba600186ae85cb 0xd9a131c00304c5 0xc41d42eb8006) (w 0xbe600183a485e3 0xada185c0030bd1 0xc3da42b78006 0xabc29b80a68007)) (q (w 0x236a188c25f0502 0x1b4c4e843139d96 0x1bcc63743158f0e 0x16c41888c811936) (w 0x9cc02f8063000a 0xa0415780a7011a 0x150c2c3405f84be 0x26b44238c8284e7)))) (q (q (q (w 0x1c8402f801904e6 0x5f408b811f062a 0x234164806306d6 0xac14082af014e) (w 0x4ca02fc25f0ce6 0x234446d81338e6e 0x17e04b802b00be 0xac3c3911313a1)) (q (w 0x7440d280c8812f 0xfcc6f240c984d2 0x23a4200833d00fe 0x188c3a8873f116e) (w 0x1ccc4d687351b56 0x19cc002827b0b62 0x99464c41a584f2 0x11639a804484cb))) (q (q (w 0xcbc19e9157007d 0x11447483f30832 0x10246758a090fca 0x171c13287351212) (w 0x9ce4238052807f 0x28e2132c265135a 0x99613285c904e6 0x9920a1c2790285)) (q (w 0x6413c802b007e 0xfe02f8097034a 0xac01f831311a1 0x69676088da812f) (w 0x233c0d280ed1475 0x17c01f88d1012e 0x44e8403f8056 0x17e01f802b1396))))) (q (q (q (q (w 0x17c01f8b590171 0x235400088da80bf 0x2b1201fc03f00be 0x19e447f405f81d6) (w 0x3be44d28081012f 0x272c01f804304f2 0x2e601589d10002 0x19c21b8d971169)) (q (w 0x1df404b856b16e2 0x1f543ed846914a2 0x269462283930e2e 0x272c021827920ea) (w 0x26c42a7817f0002 0x2e44de80050056 0x2e601f802b13a2 0x19dc33d85071261))) (q (q (w 0x141448340eb8dbe 0x24246978d531b42 0x135c15c40ed93be 0x10413b836b03d6) (w 0x34ba020c73504be 0x24240208409023e 0x10676580051376 0x26ec0209065000d)) (q (w 0x3b2c01f81a9000a 0x57c00d40078172 0x7740368fb68083 0x6b420c801f03be) (w 0x1df43f281fd03f2 0x1f543ed8a090f0a 0x24240bb84091426 0x2774474906507e6)))) (q (q (q (w 0x26ec0d485ed085e 0x52c76589df000a 0x10b4765800701de 0x31da003c03f0172) (w 0x13544d7406d808e 0x241c2b787ca8297 0x1b8c1aa82ef0f66 0x20f43ee8d25071e)) (q (w 0x1f944488775104e 0x153c0bf8f1713ea 0x241a0afc27f04fa 0xe3c44c8a7307e2) (w 0x2f120d2c17f1266 0x1a941fe41ad920e 0x21245a5813b026a 0x5fc30a81ad07e2))) (q (q (w 0x69437183570a9e 0x5fc499840902be 0x32b413b8070826b 0x30fc539832f023e) (w 0x1cd40bf81350726 0x407c0f540718812 0x150c39a851506d6 0x23a40388908826b)) (q (w 0xadc25b851513ba 0x26ec4ef89c70e6a 0x97c002854300da 0xd245ce82b880db) (w 0x20f43bf8dd1116e 0x12dc4ee88e91082 0x26b40bf854f056e 0x1b409989bb138e))))))))) (q (q (q (q (q (q (q (q (w 0x3e742b5406d800a 0x11a43ea8a511b7e 0x3bc69987170726 0x26ec4e3817f0a9e) (w 0x3cf42a1806d000a 0x26b483a813e80e3 0x36c4e040ef938e 0x22a206dc0011346)) (q (w 0x1afc39386db0e22 0x27d426c8609001e 0x4942a48b9d0892 0x31cc03a8a51166a) (w 0x1f6c539847508ee 0x284c38b8bb10faa 0x12dc47188f9150e 0x9e40a590751356))) (q (q (w 0x5fc21680050cb2 0x3494780856a80eb 0x18545288a0917c6 0x102476687770eea) (w 0xbcc4d4890320c2 0x5fc03a8025193e 0x3bc000873701b6 0x14003806d00e2)) (q (w 0x1e05c803f085a 0xaec01fc25120c1 0x33242a7897511e6 0x2b3c4bd8975118a) (w 0x47658b590266 0x1c4b9897712fe 0x7aa003c02b000a 0x8dc4d6402b82fa)))) (q (q (q (w 0x5cc00d406d9196 0x1d625a89c680e3 0x1f9c3718a0f1791 0x5fc2a781ac8173) (w 0xb7438081d281b7 0xa042d88269044e 0x278c05c8f8681df 0x2e648483f30316)) (q (w 0x271c2a781a9132d 0x4fe11e87e4824b 0x97c10682af0035 0x236c04180070376) (w 0x2c9c00382bd04be 0x26ea0afc0070376 0x1c0dd8005164e 0x6d48ad82ce82fb))) (q (q (w 0x8540ef81dd083e 0x17744098a43042e 0x18c40fc84ff09be 0x1ddc426878b0c6e) (w 0x37e41e3835f0fce 0xf744ce89d111d2 0x5f40af82c1023e 0x6cc1c485851816)) (q (w 0x6ec12f8685050e 0x2c9c00382bd02f6 0xc20d2c0070376 0x14540df81350a92) (w 0x69439a846105b2 0x1c0dd82c105d2 0x3fc2018c15f0352 0x2c9c4e389d10a9e))))) (q (q (q (q (w 0x5f401880070376 0x53400d41a582be 0x6ec160817b03f6 0x1c4439541d3800e) (w 0x246409a879313e6 0x1c15e825f0a86 0x85448441358e6a 0x4d44d68c8313ca)) (q (w 0x209c3c58a0703f2 0x74c4748c571062 0x271c4ee854f0106 0xaf41ee825f007a) (w 0x1c0dd82c1023e 0x57c0be8031034a 0x26ea018c1a50266 0x1c0f08083800a))) (q (q (w 0x368423d84208267 0x3a209ac52d1a9e 0x1f9a074c0f70a6a 0x22dc19e841f1bf2) (w 0xfcc18e830101d2 0x16c02b88e90322 0x47c134818718d2 0xab441582130036)) (q (w 0x227c00182df043e 0xc40bd820d04b2 0x1d52074c133000e 0x283c42b86371b82) (w 0x57e3bb877f14a2 0x37343d987f71a9e 0x176c19e83370662 0xc4484817d95be)))) (q (q (q (w 0x1c1c485851816 0x18fa0d2c99d0266 0x13fc6e089091a9e 0x1de452b86370c62) (w 0x1fa43f68a51141e 0x236c0d284210fce 0x1614605803101d2 0x27444ce80070712)) (q (w 0x6944e840e98266 0x3a4200800311b6 0x13147ea41a5800e 0x1dfc42b86371a22) (w 0x2dc209acdf1026a 0x1fb43bc8a571bf6 0x4d620281350fd2 0x2e5428d882502bd))) (q (q (w 0x57e2ed842307e2 0x18c468884ff0f89 0x29445078a570c6e 0x4d40af87e70fda) (w 0x242409ac5db0816 0x100400188db034a 0x302c01889d101d2 0x4cc00383890b0a)) (q (w 0x9bc11640e9933a 0xbe42178543170e 0x57e00384610e6a 0x1b6483286b30051) (w 0xcf445b85490ec6 0xe242c28c0b065e 0x118435587350c46 0x3a417c88db0266)))))) (q (q (q (q (q (w 0x1c01e89dd135a 0xbac83240298062 0x696003817b023e 0x236c018802911bd) (w 0x3a417c8461034a 0xe9a0e9c133000e 0x313c054827118da 0x10045dc880f0e56)) (q (w 0xa45b781d30ef6 0x236c0d2815f135a 0xbe4311873508c2 0x4cc018817b01d2) (w 0xa600381e1000e 0x87a054c1e1000d 0x26ec46d8ed9023e 0x643c38611000a))) (q (q (w 0x38b2074c0070052 0x51408983dd02da 0x2cfc2a78a53023e 0x1e1c30880e904c2) (w 0xa400c817b000a 0xcf40fa40e9800e 0x3cac40a88b7135a 0x64402d805705ee)) (q (w 0x47c13881870036 0x1cd410982ab05be 0x83412c889f043e 0xa400c808311b6) (w 0x78401880e9000e 0x27cc40c4057800e 0x1cd4003881522ae 0x4bc36082c280b7)))) (q (q (q (w 0xc440c89f31236 0x1cd42a1806106fe 0x418a02dc05b000e 0x1860bc89ad04a2) (w 0x6940b38c8f208d 0x2744092806100b6 0x5e42a789dd0e2a 0xf400289bb138e)) (q (w 0x15c0d48029000e 0x66a002c0a90062 0x144844029848a 0xa6a002c00703c2) (w 0x81c0ec40079116 0x3446c08247059a 0x15442d5815d0ab6 0x3a018c0050406))) (q (q (w 0x7bc00d403d9d1e 0x59400d4057845e 0x97408b405b82a2 0xa0417e406182ca) (w 0x2a614080308107 0x5240ac88af1325 0x142da80a503aa 0x7243658d5c81a3)) (q (w 0x56412e80a70592 0x3440cb81930dae 0x29e2da8281014a 0x29443bc8a570261) (w 0x3a63f387e90fda 0x7540a481590035 0x6ec0cc85b5014a 0x95c0f5412f85d2))))) (q (q (q (q (w 0x5240f9815307a6 0x6a098c2cd0036 0xa2c171413384ba 0x1060a6804082a3) (w 0x5366d1914f1f7d 0x5b423486c90725 0x57e13c859d0b36 0x6a0b2c00513b1)) (q (w 0x63c115803b0902 0x170441f8f8b0976 0x61e2e7800e82cf 0xd040df802b03d1) (w 0x1574226803c8057 0xf60c785830de6 0x63e64a820704e9 0x36020cdc1c304d9))) (q (q (w 0xf8450b41a58dee 0x4ec879877504fa 0x5fc2378be30346 0x18c0c981328277) (w 0x12ec05280d1090a 0xa042d8810d0a86 0xd6140803480c7 0x31e0eb8c67018d)) (q (w 0x752031c0b300c5 0x76c6ea40b38dae 0x1dda068c0050ab6 0x4ce21e8d5304aa) (w 0x1baa0c9cfbb12c1 0x34120e4ca511afe 0x14846a441d3887a 0x1fa40ba88070392)))) (q (q (q (w 0x10f475d88c90fce 0x4611480108393 0x6a44dd906503a5 0x419421e8cd283a7) (w 0x45a0eac1a91376 0x28ca08bc0050336 0x7fc0da419b9dd2 0x61e0c384ba83af)) (q (w 0x5740528cc702cd 0x9340c385b90a86 0x142dc854304a6 0xe7c003805682cf) (w 0x9840bd800103da 0x1b5c0ac85fe800f 0x5202bc209018e 0x3740664015808e))) (q (q (w 0x88416681a4808f 0x39fa063c0050502 0x102470640cd865e 0x27440c3c90901bb) (w 0x57410080b2834b 0x540528a9b014e 0x180a053c9c711b6 0xbc4054820302c6)) (q (w 0x351c36b40a99e9e 0x89431b81cf0a3a 0x3adc6be40b384d2 0xc3c19f86b70d46) (w 0x6ac20f87c310fa 0xfcc31b89090812 0xd2404f80b311d2 0x219c02e873b116e))))))) (q (q (q (q (q (q (w 0x9543f38805109a 0x26b405489bb087a 0x10b4339862d014e 0x236c4ef801502ca) (w 0x412a02ec97f138e 0x45740e5800f0c8a 0x188c0ae82f10406 0x209c2348282814f)) (q (w 0x47c0dc85711966 0x153450c81c50d66 0x1bc439f87050dee 0x29c4dd843d0e6a) (w 0x15c03189ad16ce 0x274407786230b62 0x5446d89c700ba 0x7c202ec1650ce6))) (q (q (w 0x5cc56840638aa2 0x16c00d857d1b7a 0x2b2c031840f014f 0x4342d382010ab6) (w 0x295c07a40a9938e 0x2ce3ea87db1afe 0x3be35183f11259 0x24cc0598bd1120e)) (q (w 0x2ce0bb84091a5e 0x242207ac3e3125d 0x125c4ef842d0166 0x1744bf80a91376) (w 0x14339865702ca 0x2cc21789d08167 0x13fc3af40b3938e 0x18c417680e3003e)))) (q (q (q (w 0x213458281b70c6e 0x37e41e380e90eee 0xfcc0d4906513be 0x3da00fc9bb11d2) (w 0x2af436e832b060a 0x8b405181010692 0x2e1c24280050a86 0x1cd42a185bf197e)) (q (w 0x7c4e880050b5a 0x195c24b80a90166 0x1740d481650ce6 0x4da051c005138e) (w 0x35ca054c07d0a52 0x2ce3de830f1bb6 0x278c73f83f10152 0x277c48480f502ee))) (q (q (w 0x28c0b289ad12fe 0x9fc0f140a980ba 0x2f440d890f11a4a 0x1de448481770812) (w 0x2a43f287e91412 0x1744bf842d0ad2 0x55448440e383ee 0x277c21680e31376)) (q (w 0x17405189ad12fe 0x18c46c58a4281c7 0x2acc5078a5714d2 0xfcc3f287e70fda) (w 0x38c4748b390152 0x174329842d029a 0x28c4d6897f13be 0x169406840a982ca))))) (q (q (q (q (w 0x188c051805d0352 0x38e4e380a913a2 0x102403e80ed0cf1 0x39fc4f183f10166) (w 0x38c4dd89df085a 0x24cc05189ad02ca 0x1f64bf805d02ee 0x338c3748d890359)) (q (w 0x28245078dad17a2 0x24cc03e87e50fce 0x25fc4ef842d02ee 0x26ec02e89c70c46) (w 0x274439a816501c6 0x424c02ec9090152 0x274203ec90912fe 0x236c00a807d02ce))) (q (q (w 0x28c2cc89ba8147 0x2e447440a380ba 0x17405182d10153 0x2992051c8db12fe) (w 0x274401a89bb108e 0x25fc02e816500fa 0x1f605189ad11b6 0x25fc484818b0ab1)) (q (w 0x1f447483f308de 0x1f602e80a3135a 0x373c0a6879b099d 0x194c0c586111cc6) (w 0x23a051c9ad0b0a 0x5a400d8a2b1256 0x694047c4e50722 0x2ce02e897f00fa)))) (q (q (q (w 0x2cc05ccdd711d1 0xff2059c97f00fa 0x2cd48788d291e3a 0x1f543ed8d7f0efa) (w 0x3bc06d8ceb0e2e 0x36e204817f1266 0x2cc4dd89df085a 0x1f40b2897f00ba)) (q (w 0x4ec03540b39212 0x9f4879817f14ca 0x10b4204846f0346 0x26b402e807d13be) (w 0x24244bf81650166 0x6c0e58c0280bb 0x5ec209801280d7 0x16c03540138376))) (q (q (w 0x95c3c0819080d7 0xe8c1cf8055076e 0x1840f4806b051a 0x15600981bb02f6) (w 0x26b41ee843d1b91 0xc09781310802 0x1544dd89d911b6 0x6ec17486730cae)) (q (w 0x186002805d0026 0x95c12e8c6d06c1 0x6cc0a9406b8376 0x39c6b3407d8082) (w 0x344431b861309be 0x1f9c426841f0c62 0x2ce1f98df9078e 0x125c059806913a1)))))) (q (q (q (q (q (w 0xd14286841480d3 0x1a7c3118f0d0e6a 0x26b427684d10baa 0xaac2b1840100d2) (w 0x31b400d82410252 0x24244ec899d13be 0xfcc03081a920ca 0xba4035807d11d2)) (q (w 0x26ec00989c70376 0x19cc32b805d00aa 0x188c1424069800a 0x125c04e80b313a2) (w 0x4194484899d13be 0x23a403081a91376 0x271c174806b00fa 0x4c339865700aa))) (q (q (w 0x6ec094840100d2 0x142059c00500ba 0x354236817500de 0x1e5c3d987670e72) (w 0x8d40ee81df0f2a 0x1e2c42f86bd03f2 0x20c4413882d0d42 0x26b421e8d0109a2)) (q (w 0xaac13882e70166 0x194c4ce89df0482 0x6a4832890913b2 0x1f447483f300c2) (w 0x271c0dd82e900d6 0x17402a89bb0026 0x1a400e86730cae 0x39431b4051800a)))) (q (q (q (w 0xf1c3bb884d035e 0x22dc23089d11bf2 0x419404e8095037e 0xfcc03081a91376) (w 0xba4035807d11d2 0x195c02a89c70376 0x1a402e80130ce6 0x276002805102da)) (q (w 0x217c0fc8b810469 0x20c4416806f0f16 0x26b421e8d0103aa 0x74028816d013a) (w 0x23a483283f300d2 0x1840d4806b00fa 0x6ec4e382e91212 0x26ec0098653133a))) (q (q (w 0x19cc32b805d00aa 0xb22028c00513b2 0x31e45af4061814a 0xbdc03089ad199e) (w 0x95c00d814902a6 0x84c1558271051a 0x153c4ec81bb113e 0x19cc32b80551376)) (q (w 0xc741644061800a 0x6ec16680990252 0x2ccc4f9406984ba 0x38944e88099050a) (w 0x24242a7806902da 0x26ec02888db00c2 0x19cc32b805d00aa 0x2acc7204061800a))))) (q (q (q (q (w 0x2d7c0b688270426 0x236c03089ad14ca 0x26ec028854f13b2 0x19cc32b805d00aa) (w 0xa3403e4061800a 0x5ec15583a304ae 0xafa034c0130376 0x10441db825706d6)) (q (w 0x5ec1468091073e 0x14453289ad0376 0x17402a89bb13b2 0x1ae00286730cae) (w 0x95c1db828f03d5 0x6c03e8105022a 0x6cc034806b2216 0x5e40d485850026))) (q (q (w 0x18402e81bb1212 0x19c142406980a2 0x41946388bb50c12 0x274453289ad00d2) (w 0x2764484871502f2 0x26ec03081a90a9e 0x19cc32b805d00aa 0x212034c00500a2)) (q (w 0x163c1fe8477016e 0x5e435e81dd176a 0x281c2a7899d13be 0x1e2c0fe81f9104e) (w 0x41944748c571062 0x7424b89090352 0x97403e88e907e6 0x6ec00980690012)))) (q (q (q (w 0x195c02e80551376 0x1403080510ce6 0x11bc21e80e0803b 0x20b4404801d135a) (w 0x1f44748c57104e 0x184034800904ba 0x4c02a89bb00a2 0x6ec4ce89d90ca6)) (q (w 0x19cc32b805d0712 0x15441024009800a 0x49c15a8db51972 0xac13587d10abe) (w 0x158c07e81ea8027 0x1b5c00d825706fa 0x8416681530526 0x236c1348015138e))) (q (q (w 0x27c39d88b6803b 0x6cc5c88341109a 0xbcc21e801d07ba 0x26b400a89d90062) (w 0x1d5c4e888db0542 0x1400489dd138e 0x367404a8230803b 0xb946c0895f00ae)) (q (w 0x156c7a781c102ba 0x271c1508757002a 0x4c2010c00511b6 0x7ac08482910796) (w 0xd241a081bf058e 0x18c445b8609013e 0x10f45c8884d0e76 0x23a41f9802105e6)))))))) (q (q (q (q (w 0xa844e889ad003a 0x244ee89d90eae 0x1446d8015138e 0x865658062803b) (w 0x34d407a8df10d89 0x1df43bf87ed10ae 0x5bc6e8860d0c26 0x40c0f1403182ee)) (q (w 0x1e4403b806f0436 0xc243ed8dbf1416 0x39fc1f887bd1ae6 0x10240bb841d01ea) (w 0x277c4bf89090062 0x3fc6ce4051885a 0x78c2a88f49091e 0xb4c3438db5004e))) (q (q (w 0x43c4138804b00ce 0x1de41c981b11aa6 0x1443f287e91412 0x102401888b70692) (w 0x277c216890902ee 0x7dc2b486b912fe 0x274401089ad02d2 0x244ee89c70eae)) (q (w 0x23bc19d4027803a 0xcd43f7877f141e 0x4b40908857109a 0x14a47b5873b10a6) (w 0x108c20387bc8097 0x1461f9841d01ea 0x744bf80270171 0x5141598146804f)))) (q (q (q (w 0x3b9c37a81b30082 0x1ae46c9815104d6 0x1f746b987bc8083 0xf8c1f888571cfe) (w 0x1e409588870062 0x1044d6890902ee 0xbcc4bf89df085a 0x1d5c4e88027003a)) (q (w 0xc64e3800913ba 0xf1c21182ed00a1 0x41941f980e90096 0xbcc01888e9003e) (w 0x10b43ab89d1004e 0x27744bf89d913be 0x740d489c70012 0x7146d4401d800a))) (q (q (w 0x72c8a28d4b034e 0x1704135803d0106 0x236c0ae80150026 0x24242348c2e8027) (w 0x49c29482b51b6a 0x23404f801b116e 0x544bf802b0132 0x161400989ad11b6)) (w 0x74316800913ba 0x27 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,118210252169369),(2,229),(3,9187437919893873459241),(4,16643842088),(5,616563056268896739141837062292),(6,127008694149310),(7,14631420108),(8,2509133319543267665700394172641105248133455913),(9,74961259948823859454869528),(10,12415467544),(11,15101280465),(12,14362001432),(13,9798992004),(14,136351656362024),(16,118211795820701),(17,887262458275241992),(18,876646),(20,136901815623717),(22,15200445917995127324677),(23,1013428677710069917),(25,110510717673609),(26,1013427024684064808),(27,1153052360450760887),(29,117112150016204),(31,255041945254959768217002909718),(33,2039848),(34,1117016416136175769),(35,34564126854328503812910065547457134724),(36,255044967754030302468069728281),(39,1117019715610943641),(41,3800421132487614603286),(44,125359426871509),(45,14295408774),(47,65969227100266820102851095985805058052),(54,123708480487448),(56,12013584516),(57,136345280520215),(58,14362132566),(67,16711876761),(71,123709353959581),(75,8264573720825226797064),(77,4685801184391377319861022362935444),(81,5030532788854894951525465587114015),(82,110511187370024),(83,559616605572843125510534905988),(84,136349911539767),(85,9150553446643498426518),(86,900803498022608937),(87,8523409189081449693224),(88,1878051078231285789),(90,1873623895669219415),(93,122113314174698170049880081),(95,900803494196871191),(96,65803438684177150741179631945483042839),(99,65289853472988665539100712),(100,65287897924442826694869137),(101,12684992669),(102,175933739163679),(104,67103352950442793018769560),(105,1121512861085384728),(107,1013428677710053536),(108,9150589411110294855688),(109,2150190464163756914855505880670233),(110,436896996301987865),(117,7261407203397296869753350777061414),(119,454897650916237334),(120,436900846740488221),(121,136896043450440),(124,65289927264466362994729108),(125,1878060425019949116),(130,138001058742420),(131,77379554481081765521408160),(133,1121520016501145624),(134,123709488275657),(135,123709353566353),(136,9150048961561348087830),(137,101167351906452),(139,828760197904236585),(140,4665194395504778381659728127442969),(141,34088551759901),(142,101166680875141),(145,30239120154653),(146,9150548916647806312470),(148,104465954168982),(153,455592462970240496091611209736),(154,2150175604046807349493506244861977),(156,8377402761072106501554490648748054),(158,1008890435009437727),(159,794824608574164518795385053207),(160,1121497467922743320),(161,15237474514132776968233),(163,103366039732372),(164,10268876947),(165,529902417261743879431704092697),(167,896320791733747847),(171,1116925696628015129),(172,10268876933),(173,9150553448289544618056),(174,14295441557),(175,4503229787095153019116964209418281),(176,8523368656684803399813),(179,8301994210403196018728),(180,14295474325),(181,12685090965),(184,12416491669),(189,1499315),(190,262472607915870030082917785625),(195,1116946039740751897),(199,534854479687621156886394642565),(200,103366442541220),(201,49183586029543711615547810781667065860),(202,1121512867863625752),(205,3991983132392787037689220870324355775167012903),(206,136901613240344),(208,64684910501922991736430617),(213,122416726221243987178045471),(217,12685000861),(222,17181909175),(224,118211795779737),(225,101167016550548),(226,860288695844176020),(227,7969822200041236013189),(228,2150185507567379882445288782372881),(229,138001058594964),(233,74961222938211333787820040),(235,3468379745755899019272),(237,1026939476592099475),(240,2039991),(241,25389877308237277976117252),(242,564565947767651439914572292244),(243,1026874047126118425),(245,12483674284),(256,118211795820677),(261,100617059246230),(263,1033125767164584837124),(265,100616455266454),(268,3209873095808616931332),(270,828757999954927769),(281,136904298922167),(283,1121520015696404552),(284,16711852185),(285,9445746397715736240273),(287,123709823770784),(288,101167352037526),(289,1153045213960806560),(293,117110270623897),(294,1013427027905683609),(297,123709756711065),(298,1878102206461943876),(300,12416639129),(301,959377231817351301),(304,16711622839),(305,138000320405637),(307,1153045213557923985),(308,10537345173),(310,1026915284114505769),(315,102815344337044),(324,74961333821383394848874628),(331,1040455772629557383),(332,819750800901324841),(333,1035923583015108649),(334,136904298897591),(335,990910679572996249),(337,3800484190580992712745),(339,1040453574210543817),(342,118209782317209),(344,9445746394417000456352),(349,117659958190103),(354,1441292635026079949),(357,117110606323865),(363,1153045214095122592),(365,279256163923689480),(368,2150190462954831095240876706045977),(376,118211795853465),(377,14227914836),(378,15101190334),(380,123709488029849),(386,15906668685),(387,77380034028856642444304548),(389,15503646760),(390,1121515609998917704),(396,1116946039740997687),(398,12819341489),(409,3300654586221377625692393813007578311145078788),(420,11879456808),(428,1261055727171215367),(447,1117016417478754461),(458,1153058960205135974),(475,12819292332),(478,9445746394416463192209),(480,54500599397500339942864005389617405970),(499,25501851677),(519,1117010919383703687),(534,1491011),(535,123709488177309),(538,8301827553025110147208),(541,1017928976788996268),(545,1022570511271587882051303555076),(560,123709488029868),(562,1026937276696404100),(565,436896997912944648),(572,465523892287816603229916375061740881362950),(585,1153059508820123856),(589,6778363945),(601,68009936571630681253355656),(617,15302664399),(625,10478097448975510773780),(626,1013427027636887685),(635,1013431976714739913),(636,9445804946159421489325),(644,122112945239815046927032358),(663,9445746393866841956508),(698,828762948696899734),(700,125359158239381),(710,51675888521646776844721681179401773081),(729,31133566489239492302782500),(735,123709823844567),(748,255046176679795873899702566920),(755,1153052361793077452),(762,7674624737122832187528),(771,328796860410282001),(780,2951807851951399550984),(789,9445732866023918813356),(811,15436906723),(814,30528513261097221655568406),(816,53332421566534),(817,886458768070675109866157563942),(827,1612356293946564646),(828,247718872306884616),(832,833265998501306502),(833,9445746397716004708497),(836,1013431976714281105),(856,8781677114163687981231),(859,201218077605934),(875,1117010915356762244),(905,1117016417478811854),(927,77379738957528052537032894),(930,1823994134176776196),(945,1013431973560164497),(950,21542740062),(958,3514649),(959,3547417),(962,3416349),(963,123159664394264),(964,262470492037476332793191841836),(966,3383583),(969,140751448563901),(974,89467889997669974260629512),(980,1771072098453726347272),(982,3547433),(983,14499618272979467206722),(989,986407079945412756),(1001,8187789341),(1006,3547447),(1008,186923084324932),(1009,7139670653092861137406694479200287),(1015,3547457),(1022,12987985061900918005828),(1027,3449161),(1028,3481929),(1029,3514697),(1031,123709488201918),(1033,14610298737421724516418),(1036,140752388022444),(1040,8191327264457543311495),(1049,3726665689088762912790),(1058,7969952819276588228761),(1059,136345280765975),(1064,1153045214162182304),(1076,3481959),(1089,569512871704780454913102643334),(1103,1116993323170717828),(1106,1396163716932059167),(1108,12483698833),(1123,548888),(1124,279245718563242001),(1134,64987179102553213584441489),(1139,126454307012669),(1144,29319661219451688064376857),(1157,140754200223897),(1159,123709488275613),(1160,454916894383251529),(1197,136354408882380),(1207,436896996771749917),(1266,12618036868861838114889),(1270,18858385502),(1273,136354543165644),(1276,3416421),(1282,972895731106570438),(1283,3383639),(1284,3383607),(1287,3416445),(1289,93695551328666361425813529),(1292,140753462083795),(1299,100061396803607),(1301,1013427027905683604),(1305,1612349146651205702),(1307,119302649348120),(1309,119303454654488),(1319,1878056575655551012),(1320,3416405),(1321,436900846606368788),(1323,3514721),(1330,3800484190580992712726),(1332,25502113852),(1340,1013420430231543944),(1341,193520556761119),(1347,109963377180735),(1352,105015844151461),(1356,684600475513184280),(1358,119307279974472),(1361,30528956037004785900658724),(1369,3383655),(1374,1153052361793077445),(1376,7969930299079092658311),(1377,680077632620388402),(1378,767554863178799545422083964932),(1383,2040024),(1400,16711852233),(1405,684600476050317336),(1411,3579091732649990455304),(1416,900803498021822473),(1419,3449129),(1430,13825794191),(1432,77380439942808953041780761),(1433,1013422629590343813),(1434,3514711),(1451,75264044950195159594098772),(1452,16711950489),(1455,1531279404348096585),(1457,4501460464282242719804),(1460,12101501009351378804744),(1464,1261030437330010129),(1474,1153058408234655928),(1475,1153045214095024288),(1477,1013422626637553797),(1480,229253879201852),(1485,7379400274594278998037),(1486,123709756252305),(1489,14942159953224739758086),(1490,11474370266437979136041),(1500,3481897),(1501,7248150557),(1504,56829324605287432133439569433671221335),(1506,382851049981132820),(1512,1396146123605008409),(1521,15237402456538739040278),(1540,12618036865012607426579),(1544,136902688047257),(1554,68912572197726342016024649),(1563,8412165710906445676599),(1564,3984951630218375274556),(1569,1771072099553237975048),(1580,136904298913976),(1586,117657945956485),(1593,900799093062967305),(1594,3657466507238176405808966495660835705779855381),(1595,136904298799288),(1597,896317493198864519),(1603,186922815889476),(1615,1035945576267300947),(1616,1445703312832929799),(1626,255041945254959779763485745174),(1627,1878056576058302537),(1628,127007486189734),(1633,117659959222405),(1644,7969952822022145908869),(1645,8523409190730717003911),(1646,175924612145169),(1648,109961632350269),(1650,29058646064),(1653,1396163716931960863),(1654,1117003218775326857),(1667,12544240881519320178708),(1668,3800308532600855928854),(1669,25502253107),(1671,13208364209366676987945),(1672,193520556793887),(1675,228715062370391),(1689,16643514423),(1692,13208332683067693391913),(1693,65289669037080275546341511),(1694,13208332683068297371689),(1698,3468379745755899019284),(1702,62871559003799854209179781),(1709,3113019),(1713,136354073288905),(1714,999919528296767638),(1727,229254953082957),(1728,68916741670855888258367620),(1735,1603340847884836932),(1744,21475319839),(1749,123709487784081),(1756,1878056575655616589),(1758,67707889651730002742575252),(1775,1878047779361161236),(1776,2693503890926592098321),(1777,1396172513025081391),(1779,421967749342211455522458759613479662010372),(1804,65288783485265699161669767),(1810,436896998113927190),(1814,436900846740406294),(1831,792313664997628419433094840351),(1855,175925551824927),(1857,436896998114123807),(1863,127008761307337),(1865,140754267463902),(1872,127008694149296),(1875,123709488275606),(1882,1040450275608510671),(1885,175926021529617),(1893,16711950551),(1894,28412966823205623187103769),(1897,77379554490088964775714969),(1900,436900846740611092),(1916,16711868617),(1918,175934679687228),(1934,1540281106178498585),(1937,31133418915280303409061913),(1945,436896998113927193),(1946,1116994424628510761),(1950,16711950537),(1951,14942245541958624911366),(1957,1261055726500126728),(1959,119311306506264),(1961,1121515609998917656),(1969,3209981193195327004680),(1970,7416370328338242347144),(1975,999917878961954963),(1983,7859249834636969451655),(1985,15503991003),(2006,8486186851289075605528),(2008,436896998315253782),(2009,1531279404750774345),(2013,1333121018059104264),(2014,13134536697925339521029),(2025,14647106643980540108804),(2029,1878056575655624781),(2039,122113314174700370147098665),(2049,140754267463870),(2053,12101455965657785245703),(2059,8117504253867792375965),(2061,11843233081519421972505),(2080,14906410421716353761321),(2083,1261055726500126740),(2091,1117002668414541833),(2096,10330568534579856269337),(2097,84633957858852359148658713),(2099,108202661339699891323461673),(2101,1022613434336321741398120587289),(2102,13134536697924534214661),(2105,3800421130838347161625),(2106,3800421132487614603289),(2109,8486511133003174191143),(2118,175925551816745),(2119,1333156204310241297),(2121,53332152868895),(2141,554657587691292767194385293337),(2142,1013428677844287623),(2146,8302030245798761529416),(2168,153933305790469),(2178,136904298651801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x242400fc40912dd 0x25fc009802791d2 0xc641794013803a 0x744bf80090026) (w 0x4e4bf801d030e 0x59c3948793018d 0x57435c8735002e 0x5740e582530b7a)) (q (w 0x277400a88db006a 0x5600989d10012 0xcbc1a490571ec5 0x5c48486db015e) (w 0x25fc35c87351f06 0x274400e800913ba 0x5600a81a90026 0x26b2015c0a514f1))) (q (q (w 0x3a4c304802b1066 0x2af448484930316 0x1ae439a8f83002e 0x27444bf89dd13b2) (w 0x5400482f30026 0x5600288db003a 0x1c9c16286092035 0x5c69985e70926)) (q (w 0x277435c87351f06 0x25fc00a801313a2 0x4e002801d0012 0x2f8c6bf8f1d08f1) (w 0x1f943f38ca1140e 0x277200ac17f0a9e 0x10c00480130616 0x190c69d87128013)))) (q (q (q (w 0x65460840138b72 0x764dd88cd1342 0x271c010c0211359 0x2419e81108057) (w 0x7ac45480468063 0x744661826d04ee 0x22dc11280a11eca 0x358c00788470062)) (q (w 0x28dc4d687bb108a 0x74015802102d2 0x1ac2010c0050012 0x3dfc08b82990d02) (w 0x3a3c65c847f0dea 0x1ae46b1800f02c2 0x26b44ee87bb108a 0x740b48021146e))) (q (q (w 0x8646d8009000a 0x103c1008657014d 0x26b44e3804f0ab6 0x236c002801d146e) (w 0x9e46f180ea8057 0x2742018c0090dc6 0x25fc010802b004e 0x8451b8ace8043)) (q (w 0x9e2e0818e8043 0x71c013825b0461 0xb2c08b8a37135a 0x840bd815d04b2) (w 0x9e46d8009003a 0x8401382610281 0x934269800e8043 0x14010825300da))))) (q (q (q (q (w 0x3cd437b8116804f 0x16e40b4802f09ca 0x2b3c46d402b8012 0x8401388cb0b72) (w 0x2bc44e8401d803a 0x2479981e68043 0x43c40f18557000a 0x2bc44ce8359208e)) (q (w 0x2400e81e702f2 0x79c30889ed000a 0x24240028009003a 0x38b2013caf103ee) (w 0xd60bc802f8c22 0x9c47483f31212 0x2400e81e715e2 0x31940894027800a))) (q (q (w 0x8201ec169022e 0x37447c4021804e 0x25c4002800903ce 0x9e01089a5003a) (w 0x24130817b0079 0x338401a88f8807b 0x79c2c28027007a 0x6a401089a5135a)) (q (w 0x860028009003a 0x1c9a013c10d138d 0x27cc27b87130d7e 0x2bc439a8a2b0396) (w 0x1dd466d906a806b 0x47c02d90470116 0x24241168409006a 0x3cd4015802712fe)))) (q (q (q (w 0x6a439a8af10486 0x2401085b9003a 0xbfc1818146804f 0x1c4c1a386bf0db2) (w 0x28ac4f984f71032 0x150c39a829d02f6 0x15e44f984f68057 0xc1a01ac005089a)) (q (w 0x5c44f987251152 0x13dc20883b702d6 0x12cc009814f18f6 0xac02d808b006a) (w 0x1cd4121808f045a 0xa740bd801d0352 0x67a009c021004e 0x76c2ad8ea7217a))) (q (q (w 0x41a013c0050b76 0xac400b90c50076 0xae39a80d710a2 0xd60048c730f39) (w 0x363c3d78ba309c5 0x1adc34f887710fa 0x106419783310db2 0x8a44718ce10162)) (q (w 0x11dc35980350a92 0x1f9469c8d0f1a7a 0x1e144fc8bb910d2 0x33ac3ea87d91412) (w 0x26044d588f9150e 0x244d3897104f2 0x9c4d1802b000a 0x6a44d685bb01e6)))))) (q (q (q (q (q (w 0x4c0108735003a 0x9c14e89ac804f 0x23ea009c0210026 0xc344b989b101ba) (w 0x2b3c39881bd0b8a 0x7400989bb1342 0x7684680088027 0x24c0448071022d)) (q (w 0x702010c009039a 0x14a403f80190046 0x125c4ee80a30012 0x22dc484897f118e) (w 0x1411c89d913a2 0x3d3c2ad809a8047 0x2424011813d0032 0x5a424b823912fe))) (q (q (w 0x47d64023800a 0x236c45084090c0e 0x2401188c51176 0x281475a88828047) (w 0x79466c8039032e 0x7040ed80c91b02 0x4f400c8f4f0ab6 0x8e4112897f1212)) (q (w 0x140118169092e 0x2c84980188047 0x234446288bb11b6 0x1424b81690046) (w 0x35943718ac28017 0x36f44ad83f30fa6 0x647a7855b05e2 0x24244748409003e)))) (q (q (q (w 0x57411c89d112fe 0x9e408d401f8016 0x236c204800111aa 0x7c46288b91176) (w 0x2e00980090016 0xab40b6802f0031 0x44c48483dd13a2 0x964165823905f6)) (q (w 0x3c200fc15d0496 0xf423788b915f6 0x235437e8b851ea6 0x236c000873104c2) (w 0x4c005801f11a2 0x79c0c3897e8017 0x240a00fc0050012 0x240f380dd20ea))) (q (q (w 0x17644bd4023800a 0x7c000802312f2 0x4c04081e7144e 0x7e0048005085a) (w 0x274404b800120f5 0x4c040801f12ee 0x393a00fc00b0012 0x368468887e30662)) (q (w 0x2ee43f688571f76 0x1dec3be877f0a4a 0x24247a588f108d6 0x2044ef89d9133a) (w 0x8e002800903ce 0x240433083c11465 0x3c8c2378c0911ea 0xb6c21088e70662))))) (q (q (q (q (w 0x1fb43ba8ab3140e 0x1dec4048b690efa 0x1404081e7036e 0x10040e2811f0012) (w 0x4130803d000e 0x16140bd81a90046 0x1e002800903ce 0x2e144de81790bb1)) (q (w 0x439882611396 0x27244c689d111fe 0x240028081000e 0x1e009800b003e) (w 0x1ba41248de70719 0x30428489e50552 0x2cd40168fd30e8a 0x2acc3ee87ad1016))) (q (q (w 0x6140c6886d10d6 0x3d4c029906708de 0x26dc4dd88cd010e 0xbcc13c89b3130a) (w 0x79a005c0050012 0x2c002800920ea 0x16140f3400b85e6 0x2c4b980d316ae)) (q (w 0x125c00389bb1362 0x1e00480050026 0x647a780590b7d 0x42c4dd400b800a) (w 0x9241278442803f 0xfcc20c8de10fca 0xcf40c5840911d2 0x25fc45b8909044e)))) (q (q (q (w 0x5c06b89df13b2 0x94c2de8b59021e 0x22ea011c0050012 0x419c43687dd19d6) (w 0x236c00088d504f2 0x2c01188d3118a 0x240038013003e 0x18ec06b400b800a)) (q (w 0x70c00b829f1032 0x57412985bd04b2 0xa7446d873502f6 0x2e003800b003e) (w 0x1cb437684010271 0x34200fc6b91d26 0x19e2011c5a50c46 0x23f400482790102))) (q (q (w 0x6a4011897500ea 0x282400f4027892e 0x6d476687750c12 0x5fc04089dd1212) (w 0x64a00fc00920ea 0x2ee445286e720da 0x1dd43bd89f91412 0x274c33c8f4b0eee)) (q (w 0x20400f80011206 0x2483a80250e6a 0x282409c402b800a 0x25ec15d85d8805b) (w 0xac4bc897f0002 0x6a424b8023004e 0x14004842d0102 0x2f443598ba48047))))))) (q (q (q (q (q (q (w 0x10040af88fb1432 0x9e42d786230e7e 0x25cc0a580010ca6 0x8c4dd82f31366) (w 0x1cd40058013092e 0x8e0028009000e 0x1c4a013c32f09f1 0x16fc16b822d04ce)) (q (w 0x1cd448784610b4a 0x1cc2ec402b853a 0x27644ce808113ba 0xbe0028009053a) (w 0xa5462180270875 0x1bb43778bc104e2 0x1cb4801800f0c12 0x1ae40bd873505ea))) (q (q (w 0x22da013c0091f06 0x32c3448147211e 0xd600481690bf2 0xc0c14b805b028d) (w 0x13e436c800f05fe 0x23a41f98419065e 0x1cd474986ed006a 0x5c35c829d02f6)) (q (w 0x19402d40359f06 0x6440a382710732 0x2a4418e8c43015a 0x11a4067832f1152) (w 0x27cc06c822309f2 0x10441db80350c12 0x2ee43f680270802 0x1dec3be878d140e)))) (q (q (q (w 0x24240bc8f4b0eea 0xac4e3802f0d72 0x2040d48497053a 0x1c39a80130016) (w 0x2e004802302f6 0x26ec5ab826118b1 0x4c24b80230016 0x2742003c005000e)) (q (w 0x2e004800503ce 0x1b5a009c569000d 0x237411285471a9a 0x39fc75d832f116e) (w 0x8e00482690812 0x83c199865b0ae1 0x1340c086e91a16 0xe4c1c68fbd1ab6))) (q (q (w 0x29444fc8a0f162e 0x1f9c3f48a090286 0x48c47480230fca 0x9e432989df0812) (w 0x27644d688db0936 0x24240028009000e 0x26b44bf804f13ba 0x17c409402391b6)) (q (w 0x2c01189c6804f 0x1c4bf89d10632 0x1e2465b884c8047 0x126c6d0801d0fc6) (w 0x2c1a00ec009000e 0x184c28f8aa3054a 0x244421e8e7f003a 0x9a00ec0070012))))) (q (q (q (q (w 0x295c3f0824f0ffa 0x28245288a4f100e 0x1f943f387e90fda 0x102424d8911003a) (w 0x276421e899d13be 0x242400280070012 0x8e01189d112fe 0x8c4062853b0be9)) (q (w 0x524596828919da 0x2ac0ad826902b2 0x66415680f90482 0x2c46d8a9d04b2) (w 0x9e4d68023138e 0x3fba015cfb1000d 0x4a41f987450802 0x5b40c482190306))) (q (q (w 0x321c6ad84450056 0x21343f78a51141e 0x184453d8ed910ae 0x26744ef82591212) (w 0x14003800913b2 0x215c09a8ce48057 0x240038a7b02fa 0xac46d8909005f)) (q (w 0x9c011899d13be 0x3684820402793a2 0x1f9c42681ab0012 0x10f44ce89df04aa) (w 0x242412c89d113b2 0x2c46d80030802 0x8c0028007138e 0x294468b4003804e)))) (q (q (q (w 0x276421e8003190e 0x1400389d1004e 0x102409f8d088007 0x22dc484833d19ba) (w 0x277421788e91b56 0x2431185ad054e 0x2c0ab88da8017 0x23a44ee83f304f2)) (q (w 0x16b4311842f054e 0x26b4001897f0012 0x2f401985f48017 0xb545c3822d01be) (w 0x10bc23087350a5e 0x3dbc00d82f90a86 0xc2d686231042 0x2a2005c9ad0016))) (q (q (w 0x6e4bf89c7008a 0x277400a80cd1d41 0x26744ec89df01b6 0x24240028007135a) (w 0x26b400d88db1a66 0x193200ac97f138e 0x6e11483bd13e6 0x18541248fdb0f11)) (q (w 0x1ddc202840b0c2e 0x2dc446481d70f52 0x5e42a7807b067a 0xdfa011c009000e) (w 0x9e002868909a6 0x10d410883430365 0x35140618067023e 0x18244f9863903ae)))))) (q (q (q (q (q (w 0x22dc114801b004e 0x26744ec89df0046 0x24240bc87350a86 0x1c02288db138e) (w 0x1ae401b4023800a 0x3639a8543001a 0x1c9c359819b0ced 0x2c41f387190e0e)) (q (w 0x1f9c3508ab3141e 0xcf466e8bbb0fca 0x1cd44ef823b116e 0x23a424d83f3138e) (w 0x26b400689dd0046 0xc4ec800b002a 0x1f9a013c0050012 0x10dc20e811f1bbe))) (q (q (w 0xa6c56084011c32 0x227c10582130252 0x96401389f31666 0x150c0bd89c70a9e) (w 0x3401188e907e6 0x2c00189ad002a 0x492006c009000e 0x5600389c702f2)) (q (w 0x5446d8a3b0019 0x26b400580230c5a 0x1932005c9090006 0x16c41138ed3002e) (w 0x20409989d8801b 0x24240028009000e 0x2c00688db1e6a 0x25fc00187350c46)))) (q (q (q (w 0xc41ca400d8012 0x29a438c86a10e0e 0x28245598a0f01f6 0x26744ef87e50fce) (w 0x74a00ac00513b2 0x22dc6d588db0102 0x23a41f9801519ba 0x2c21e897f001a)) (q (w 0xc39a862313b2 0x1400380090026 0x27644ef81c8801b 0x560028009000e) (w 0x98c23285fb202d 0x188c407872b0a7a 0x8e00280130e6a 0x100400a8763116d))) (q (q (w 0x2040e989090046 0x3417c846111b6 0x188c4ec800b092e 0x1400980090006) (w 0x2b14328906c801b 0x1f9c504802d13f2 0x10d200ac0090fca 0x6c36c83050042)) (q (w 0x3aec21088b7065e 0x27644ef80ef002a 0x5c35c82690e6a 0x62c65a89dd1f06) (w 0x25fc4e3854f0812 0x2c0038009000a 0x564848003001a 0x1cd400a801f11b5))))) (q (q (q (q (w 0x2c00689c70006 0x9c42d9401592fe 0x3a4c122821313ba 0x474082821d113e) (w 0x9644ec881905aa 0x7e002800704d2 0x119444f90170ae9 0x27cc29e8b8b0bf6)) (q (w 0x5ec24b8259003e 0x7e00280130e6a 0x368445b8f3f0175 0x6c6838fbb2016) (w 0x29445dc88090fda 0x1ddc3bd877d0a3a 0x2040bc90630c32 0x242400f88db0ba2))) (q (q (w 0x125c4ce89df0e6a 0x1c4e389d9087a 0x5400280090026 0x56005800d0006) (w 0x5c36c8efd0e51 0x1f9c7c186b90e6a 0x2e44383869f13ba 0xfcc5b18c390546)) (q (w 0x271c2a7801511d2 0x2764005843d001a 0x1400480070006 0x284c23a858c8007) (w 0x2e004800720e6 0x20246838fb318e9 0x1ddc3bd8db914a2 0x79c465400d8c32)))) (q (q (q (w 0x560028009134a 0x2acc528866316bd 0x9e43f287e71412 0x22ea00bc009000e) (w 0x23544628017003a 0x10b446888d311ae 0x5e0028585002a 0x272c4bb8279012d)) (q (w 0x5c00dc1e70102 0x1cc448580150002 0x1400485851df2 0x22ec3b6801c802f) (w 0x234446988d7118a 0x2200ec005085a 0x182400e80050036 0x242c00a8001002e))) (q (q (w 0x562c28ef90e62 0x5200bc0cb0051 0xc765800303c2 0x26fc17089d2802b) (w 0x44ea89c911a6 0x1c0048003002a 0x2a643c3401b800a 0x2b3c2e580150032)) (q (w 0x1240f3401d8006 0x7e00280070012 0x273447f84090015 0x5400e801f137a) (w 0x1cc40de842d0036 0x760018acf0b96 0x235464f8f330231 0x400e89cb00ea)))))))) (q (q (q (q (q (w 0x10b456785cb002a 0x240018731037a 0x23ca00ec013000e 0x25dc4ba88c5005e) (w 0x6f4216801d12fa 0x1cc400a8acf0b96 0x153c61b401d8006 0x1400380150032)) (q (w 0x8415188f88043 0x643c3854f1d06 0x24003801d002a 0x68400f90ba8043) (w 0x5401081a90036 0x241c4842d003a 0x424c481401b800e 0x400d89cb00ea))) (q (q (w 0x269a00dc003002a 0x1c002854f184a 0x5b408f8112803f 0x23e43088e2514a6) (w 0x153c00f82a312e2 0x5400c8787033a 0x1c00d801d0006 0x1cc400a8b310012)) (q (w 0x4e009801d0006 0x98421e82550169 0x1d44bd89a913a6 0x7400d80131396) (w 0x1c00180150002 0x3cf40d04013800a 0xc00a8019137e 0x1400380090026)))) (q (q (q (w 0x41d479e89a6802b 0x44e98b5911a6 0x1400a80130006 0x3cf400140198012) (w 0xa8c11b401b8026 0x2400380130006 0x241518006803b 0x23e4543800a803f)) (q (w 0x4c00d806d1356 0x6400f8389085a 0x153c32e400b802a 0x2d6446a817f0032) (w 0xc000800b0026 0x660038009002a 0x2c00c801b1351 0xfa005c0030002))) (q (q (w 0x234c4d3890102f2 0xc4bc91050036 0x2c00a854f0026 0x6600380050012) (w 0x6c00982a300d9 0x2400380150032 0x541518018803f 0x7405f80070012)) (q (w 0x8600a80190036 0x3c6a2811f0021 0x1524341823f0c12 0x1c0048b9d0452) (w 0x18ac08f81c2801f 0x9840bd8639178a 0x1c00180130466 0x1ea400b862a8023))))) (q (q (w 0x22c40eb833d0c12 0x9840bd800f1622 0x2c00d89710022 0x153c00980030e6e) (w 0x3e0038009002a 0x29940078b9b1789 0x6c00e801f0042 0x1c00a854f0032)) (q (w 0x5e40069060801f 0x26a421e80811206 0x2d6413088d518ee 0x265401289d312f6) (w 0x400a800b001e 0x2400380130006 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h16 h28 h32 h44 h46 h52 h56 h58 h59 h62 h64 h79 h116 h120 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,Z700,Z1553,(R Z2378 u126 126)⟩,⟨⟨Z161,Z3830,Z161,Z161⟩,Z957,Z1798,Z2636⟩,⟨⟨(R u1 Z408 1),(R Z3973 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z524,Z4079,Z524,Z524⟩,(R Z1337 u122 122),(R Z2168 u122 122),Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z748 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2413⟩,⟨⟨Z185,Z3895,Z185,Z185⟩,Z990,(R Z1840 u44 44),(R u62 Z2770 62)⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,(R u85 Z1159 85),Z2018,(R u127 Z3245 127)⟩,⟨⟨(R Z560 u79 79),Z4103,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1390 u123 123),(R Z2221 u123 123),Z3505⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R u85 (R u65 Z873 65) 85),Z1728,Z2472⟩,⟨⟨Z287,Z3922,Z287,Z287⟩,(R Z1037 u116 116),(R u37 Z1875 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,(R u120 Z1215 120),(R u120 Z2053 120),Z3322⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,(R Z1446 u96 96),Z2264,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3782,(R u65 Z129 65),(R u65 Z129 65)⟩,Z925,Z1760,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z353,Z3945,Z353,Z353⟩,(R u85 Z1069 85),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨⟨Z503,Z4041,Z503,Z503⟩,(R u121 Z1274 121),(R u121 Z2102 121),Z3384⟩,⟨⟨Z622,(R Z4157 u60 60),Z622,Z622⟩,(R u32 Z1503 32),(R u101 Z2304 101),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,Z718,(R u32 Z1559 32),Z2382⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,Z968,Z1808,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u1 Z421 1),(R (R Z3978 u60 60) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,Z1341,Z2188,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,Z818,(R u37 (R u1 Z1672 1) 37),(R u127 Z2425 127)⟩,⟨⟨Z189,Z3901,Z189,Z189⟩,(R (R Z1011 u28 28) u52 52),Z1845,(R u120 Z2791 120)⟩,⟨⟨Z466,Z3999,Z466,Z466⟩,(R u85 Z1170 85),Z2029,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,Z1422,Z2252,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3757,(R u1 Z92 1),(R u1 Z92 1)⟩,Z896,Z1735,Z2484⟩,⟨⟨Z293,Z3927,Z293,Z293⟩,(R Z1041 u116 116),(R u101 Z1889 101),(R u120 Z2893 120)⟩,⟨⟨Z488,Z4024,Z488,Z488⟩,(R u120 Z1227 120),(R u120 Z2057 120),Z3327⟩,⟨⟨Z607,Z4133,Z607,Z607⟩,Z1470,Z2268,Z3564⟩⟩,⟨⟨⟨Z146,Z3789,Z146,Z146⟩,Z929,Z1765,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z372,(R Z3958 u60 60),Z372,Z372⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨Z507,Z4045,Z507,Z507⟩,Z1305,Z2117,Z3412⟩,⟨(R Z643 u5 5),(R u32 Z1511 32),(R u101 Z2316 101),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,Z723,(R u127 Z1592 127),Z2389⟩,⟨⟨Z177,Z3873,Z177,Z177⟩,Z972,Z1813,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z440 65),Z3984,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z827 u79 79) u96 96),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨⟨Z247,Z3906,Z247,Z247⟩,Z1016,Z1859,(R Z2804 u126 126)⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,(R u32 Z1187 32),(R u120 Z2043 120),(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4115,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1429,Z2256,Z3519⟩⟩,⟨⟨⟨Z113,Z3761,Z113,Z113⟩,Z904,Z1751,Z2488⟩,⟨⟨Z308,Z3931,Z308,Z308⟩,(R u21 Z1057 21),(R u101 Z1895 101),(R u120 Z2901 120)⟩,⟨⟨Z495,Z4028,Z495,Z495⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z3337⟩,⟨⟨Z613,(R Z4138 u60 60),Z613,Z613⟩,(R u85 Z1484 85),Z2273,Z3570⟩⟩,⟨⟨⟨Z151,Z3813,Z151,Z151⟩,Z936,Z1774,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z396,(R Z3964 u79 79),Z396,Z396⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z515,Z4053,Z515,Z515⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2142 u46 46) u58 58),Z3427⟩,⟨(R (R Z665 u69 69) u79 79),(R u62 (R u32 Z1515 32) 62),Z2356,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z743,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R Z2406 u63 63)⟩,⟨⟨Z181,Z3877,Z181,Z181⟩,Z983,Z1819,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z447 65),Z3991,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1154,(R u101 Z1997 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z548,Z4091,Z548,Z548⟩,Z1373,Z2214,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z847 1) 21),Z1723,Z2462⟩,⟨⟨(R Z270 u5 5),Z3918,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1026,(R Z1868 u116 116),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z476,(R Z4011 u60 60),Z476,Z476⟩,Z1194,(R u120 Z2049 120),Z3317⟩,⟨⟨Z592,Z4119,Z592,Z592⟩,Z1436,Z2260,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,Z1755,Z2541⟩,⟨⟨(R Z326 u5 5),Z3935,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1062 85),Z1905,(R u120 Z2909 120)⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,Z1256,(R u57 Z2083 57),Z3351⟩,⟨⟨Z617,(R Z4145 u60 60),Z617,Z617⟩,(R u85 Z1493 85),(R u37 Z2287 37),Z3577⟩⟩,⟨⟨⟨Z157,Z3821,Z157,Z157⟩,Z945,Z1788,(R Z2617 u52 52)⟩,⟨⟨Z403,(R Z3969 u79 79),Z403,Z403⟩,(R u85 Z1106 85),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z519,Z4057,Z519,Z519⟩,Z1326,Z2161,Z3434⟩,⟨(R (R Z694 u16 16) u46 46),Z1532,Z2368,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,Z705,(R u32 Z1554 32),(R Z2379 u126 126)⟩,⟨⟨Z163,Z3833,Z163,Z163⟩,Z959,Z1799,Z2639⟩,⟨⟨(R u1 Z411 1),(R Z3974 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1111 85),(R u37 Z1962 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,(R Z1338 u122 122),(R Z2169 u122 122),Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z749 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u127 Z2414 127)⟩,⟨⟨Z186,(R Z3897 u79 79),Z186,Z186⟩,Z992,(R (R Z1842 u44 44) u52 52),(R u62 Z2771 62)⟩,⟨⟨Z462,Z3996,Z462,Z462⟩,(R u85 Z1166 85),Z2020,(R u127 Z3246 127)⟩,⟨⟨(R Z561 u79 79),Z4104,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1391 u123 123),(R Z2222 u123 123),Z3508⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,(R u85 (R u65 Z875 65) 85),Z1729,Z2476⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R Z1038 u116 116),(R u37 Z1879 37),(R u127 Z2849 127)⟩,⟨⟨Z481,Z4021,Z481,Z481⟩,(R u120 Z1218 120),(R u120 Z2054 120),Z3323⟩,⟨⟨Z602,Z4127,Z602,Z602⟩,Z1447,Z2265,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3783,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1761,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z365,Z3949,Z365,Z365⟩,(R u85 Z1073 85),(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,(R u121 Z1277 121),(R u121 Z2106 121),Z3388⟩,⟨(R Z639 u5 5),(R u62 (R u32 Z1504 32) 62),(R u101 Z2310 101),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,Z719,(R u32 Z1561 32),Z2383⟩,⟨⟨Z174,Z3861,Z174,Z174⟩,Z969,Z1809,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z429,Z3981,Z429,Z429⟩,(R u21 Z1131 21),Z1983,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,Z1358,(R (R Z2191 u44 44) u59 59),Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,(R u37 (R u1 Z1677 1) 37),(R Z2430 u79 79)⟩,⟨⟨Z191,Z3902,Z191,Z191⟩,(R (R Z1013 u28 28) u52 52),Z1846,(R u120 Z2792 120)⟩,⟨⟨Z469,Z4000,Z469,Z469⟩,(R u85 Z1171 85),(R Z2034 u56 56),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z567,Z4108,Z567,Z567⟩,Z1423,Z2253,Z3514⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,Z897,Z1737,Z2485⟩,⟨⟨(R Z294 u69 69),Z3928,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u120 Z2895 120)⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,(R Z1229 u96 96),Z2059,Z3328⟩,⟨⟨Z608,Z4134,Z608,Z608⟩,(R u85 Z1475 85),Z2269,Z3566⟩⟩,⟨⟨⟨Z147,Z3791,Z147,Z147⟩,Z930,Z1770,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z374 u16 16),(R Z3961 u79 79),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z510,(R Z4047 u60 60),Z510,Z510⟩,(R Z1309 u28 28),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3417⟩,⟨(R Z644 u5 5),(R u32 Z1512 32),(R u101 Z2317 101),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,Z736,(R u127 Z1597 127),Z2391⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,Z979,Z1814,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z441 65),Z3985,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u121 Z3150 121)⟩,⟨⟨Z542,Z4088,Z542,Z542⟩,(R (R Z1366 u28 28) u59 59),(R Z2196 u59 59),Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z828 u79 79) u96 96),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨⟨Z258,Z3907,Z258,Z258⟩,Z1017,(R Z1865 u116 116),Z2806⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,Z1188,(R u120 Z2045 120),(R u127 Z3296 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4116,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1430,Z2257,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,Z906,Z1752,(R u57 Z2490 57)⟩,⟨⟨Z318,Z3932,Z318,Z318⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z496,(R Z4031 u60 60),Z496,Z496⟩,(R u57 Z1245 57),(R u57 Z2074 57),Z3339⟩,⟨⟨Z614,Z4141,Z614,Z614⟩,(R u85 Z1487 85),Z2274,Z3572⟩⟩,⟨⟨⟨Z152,Z3816,Z152,Z152⟩,Z941,Z1775,Z2594⟩,⟨⟨Z400,(R Z3965 u79 79),Z400,Z400⟩,(R u21 Z1086 21),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z516,Z4054,Z516,Z516⟩,(R Z1313 u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3428⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 (R u32 Z1516 32) 62),Z2359,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3680,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z745 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2408 u63 63)⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,Z985,Z1822,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z554,Z4093,Z554,Z554⟩,Z1375,(R Z2217 u123 123),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z849 1) 21),Z1724,Z2465⟩,⟨⟨Z284,(R Z3919 u79 79),Z284,Z284⟩,Z1027,(R Z1869 u116 116),(R u120 Z2838 120)⟩,⟨⟨Z477,(R Z4012 u60 60),Z477,Z477⟩,(R u32 Z1196 32),Z2050,Z3318⟩,⟨⟨Z593,(R Z4121 u60 60),Z593,Z593⟩,Z1440,Z2261,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,Z1756,Z2560⟩,⟨⟨Z332,(R Z3937 u60 60),Z332,Z332⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,(R u121 Z1265 121),(R u121 Z2093 121),Z3352⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1496,(R u37 Z2290 37),Z3578⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,Z946,Z1791,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z404,(R Z3970 u79 79),Z404,Z404⟩,(R u85 Z1107 85),Z1958,Z3097⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,Z1328,(R Z2164 u122 122),Z3436⟩,⟨(R (R Z695 u16 16) u46 46),Z1543,Z2370,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R u1 Z9 1),(R u1 Z9 1)⟩,Z708,(R u32 Z1556 32),(R Z2380 u126 126)⟩,⟨⟨Z164,Z3835,Z164,Z164⟩,Z962,Z1800,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z415 1),(R Z3975 u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z528,Z4081,Z528,Z528⟩,(R Z1339 u122 122),Z2170,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z814,Z1659,(R u127 Z2416 127)⟩,⟨⟨Z187,Z3899,Z187,Z187⟩,Z1001,(R (R Z1843 u44 44) u52 52),(R u62 Z2773 62)⟩,⟨⟨Z463,Z3997,Z463,Z463⟩,(R u85 Z1167 85),Z2022,(R u127 Z3257 127)⟩,⟨⟨(R Z563 u79 79),Z4105,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1392 u123 123),Z2250,Z3509⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3755,(R u1 Z90 1),(R u1 Z90 1)⟩,Z883,Z1732,Z2477⟩,⟨⟨Z289,Z3924,Z289,Z289⟩,(R Z1039 u116 116),(R u37 Z1880 37),(R u120 Z2887 120)⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,(R u120 Z1221 120),Z2055,Z3325⟩,⟨⟨Z603,Z4128,Z603,Z603⟩,(R u21 Z1449 21),Z2266,Z3559⟩⟩,⟨⟨⟨Z139,Z3784,Z139,Z139⟩,Z927,Z1762,Z2574⟩,⟨⟨Z366,Z3950,Z366,Z366⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨Z505,Z4043,Z505,Z505⟩,(R u121 Z1280 121),(R u121 Z2109 121),Z3394⟩,⟨(R Z640 u5 5),(R u62 Z1507 62),(R u101 Z2311 101),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,Z721,Z1565,Z2386⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,Z970,Z1810,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z824 u79 79) u96 96),(R u37 (R u1 Z1678 1) 37),Z2435⟩,⟨⟨Z192,Z3904,Z192,Z192⟩,(R (R Z1014 u28 28) u52 52),Z1849,(R u120 Z2795 120)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,Z1180,(R Z2035 u56 56),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4111 u60 60),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1424,Z2254,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,Z898,Z1749,Z2486⟩,⟨⟨(R Z298 u69 69),Z3929,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u120 Z2899 120)⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,Z1235,Z2064,Z3331⟩,⟨⟨Z611,Z4135,Z611,Z611⟩,(R u85 Z1481 85),Z2271,Z3568⟩⟩,⟨⟨⟨Z149,Z3792,Z149,Z149⟩,Z932,Z1771,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z379 u16 16),(R Z3962 u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1079 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3418⟩,⟨Z650,(R u62 (R u32 Z1513 32) 62),(R u101 Z2320 101),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,Z737,(R (R Z1600 u79 79) u96 96),Z2395⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,Z980,Z1817,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3986,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R Z1367 u59 59),Z2201,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z261,Z3909,Z261,Z261⟩,Z1018,Z1866,Z2825⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,(R u32 Z1190 32),(R u120 Z2047 120),(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4117,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1434,Z2258,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,Z908,Z1753,(R u121 Z2516 121)⟩,⟨⟨Z320,Z3933,Z320,Z320⟩,(R u85 Z1060 85),(R u101 Z1898 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u57 Z1248 57),(R u57 Z2076 57),Z3340⟩,⟨⟨Z615,Z4142,Z615,Z615⟩,(R u85 Z1488 85),Z2275,Z3574⟩⟩,⟨⟨⟨Z155,Z3817,Z155,Z155⟩,Z943,Z1782,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z401,(R Z3967 u79 79),Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨Z517,Z4055,Z517,Z517⟩,(R (R Z1314 u28 28) u58 58),Z2145,Z3432⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1518 62),Z2362,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,(R Z746 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2409⟩,⟨⟨Z183,Z3879,Z183,Z183⟩,Z988,Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z3993,Z455,Z455⟩,(R u85 Z1157 85),Z2011,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z558,(R Z4097 u60 60),Z558,Z558⟩,Z1384,(R Z2219 u123 123),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z862 65) 85),Z1726,Z2466⟩,⟨⟨Z285,Z3920,Z285,Z285⟩,Z1029,(R Z1870 u116 116),(R u120 Z2839 120)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R u32 Z1199 32),(R u120 Z2051 120),Z3319⟩,⟨⟨Z596,Z4124,Z596,Z596⟩,(R Z1441 u96 96),Z2262,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,Z923,Z1757,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z336,Z3943,Z336,Z336⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,(R u121 Z1268 121),(R u121 Z2096 121),Z3378⟩,⟨⟨Z619,(R Z4151 u60 60),Z619,Z619⟩,Z1500,(R u37 Z2291 37),Z3579⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,Z954,Z1796,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z405,(R Z3971 u79 79),Z405,Z405⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z521,Z4059,Z521,Z521⟩,Z1331,(R Z2166 u122 122),Z3437⟩,⟨(R (R Z697 u16 16) u46 46),(R (R Z1548 u96 96) u126 126),Z2373,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3654,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z713,(R u32 Z1558 32),(R Z2381 u126 126)⟩,⟨⟨Z165,Z3841,Z165,Z165⟩,Z967,Z1801,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z417 1),(R Z3976 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1128,(R u37 Z1970 37),Z3105⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,(R Z1340 u122 122),Z2183,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,Z816,(R u37 (R u1 Z1666 1) 37),(R u127 Z2420 127)⟩,⟨⟨Z188,Z3900,Z188,Z188⟩,(R Z1010 u28 28),(R (R Z1844 u44 44) u52 52),(R Z2776 u56 56)⟩,⟨⟨Z465,Z3998,Z465,Z465⟩,(R u85 Z1168 85),Z2026,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R Z564 u79 79),Z4106,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1393 u123 123),Z2251,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,Z894,Z1734,Z2482⟩,⟨⟨Z291,Z3926,Z291,Z291⟩,(R Z1040 u116 116),(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,(R u120 Z1224 120),(R u120 Z2056 120),Z3326⟩,⟨⟨Z606,(R Z4130 u60 60),Z606,Z606⟩,(R u21 Z1461 21),Z2267,Z3563⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,Z928,Z1763,Z2586⟩,⟨⟨Z369,Z3954,Z369,Z369⟩,Z1076,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,Z1288,Z2112,Z3401⟩,⟨(R Z642 u5 5),(R u62 Z1510 62),(R u101 Z2313 101),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,Z722,(R Z1579 u63 63),Z2387⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,Z971,Z1811,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z437 65),Z3983,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z826 u79 79) u96 96),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z193,Z3905,Z193,Z193⟩,(R (R Z1015 u28 28) u52 52),Z1851,Z2798⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,Z1182,Z2042,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4114,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1428,Z2255,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,Z899,Z1750,Z2487⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u120 Z2900 120)⟩,⟨⟨Z492,Z4027,Z492,Z492⟩,(R u57 Z1239 57),(R u57 Z2067 57),Z3333⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,(R u85 Z1482 85),Z2272,Z3569⟩⟩,⟨⟨⟨Z150,Z3810,Z150,Z150⟩,Z934,Z1773,(R Z2592 u122 122)⟩,⟨⟨Z391,(R Z3963 u79 79),Z391,Z391⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨Z513,Z4052,Z513,Z513⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3425⟩,⟨Z651,(R u32 Z1514 32),Z2325,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,Z740,(R u32 Z1608 32),Z2400⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,Z982,Z1818,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z3989,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,Z1372,Z2203,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z842 1) 21),Z1712,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨⟨Z262,(R Z3915 u60 60),Z262,Z262⟩,Z1020,(R Z1867 u116 116),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z475,Z4008,Z475,Z475⟩,(R u32 Z1193 32),Z2048,(R u120 Z3307 120)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4118,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1435,Z2259,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,Z1754,Z2537⟩,⟨⟨(R Z323 u5 5),Z3934,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,(R u57 Z1251 57),(R u57 Z2080 57),Z3341⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,(R u85 Z1490 85),Z2276,Z3575⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,Z944,Z1785,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z402,(R Z3968 u79 79),Z402,Z402⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z518,Z4056,Z518,Z518⟩,Z1325,Z2158,Z3433⟩,⟨Z671,(R u62 Z1519 62),Z2366,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z747 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u127 Z2411 127)⟩,⟨⟨Z184,Z3881,Z184,Z184⟩,Z989,(R (R Z1839 u44 44) u52 52),Z2753⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,(R u85 Z1158 85),Z2016,(R u127 Z3241 127)⟩,⟨⟨(R Z559 u79 79),(R Z4098 u60 60),(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1389 u123 123),(R Z2220 u123 123),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z868 65) 85),Z1727,Z2468⟩,⟨⟨Z286,Z3921,Z286,Z286⟩,Z1036,(R u37 Z1873 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R Z1205 u56 56),Z2052,Z3321⟩,⟨⟨Z597,Z4125,Z597,Z597⟩,(R Z1445 u96 96),Z2263,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,Z924,Z1758,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3944,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1068 85),(R u37 Z1909 37),(R u57 Z2923 57)⟩,⟨⟨Z502,Z4040,Z502,Z502⟩,(R u121 Z1271 121),(R u121 Z2100 121),Z3380⟩,⟨⟨Z621,(R Z4156 u60 60),Z621,Z621⟩,(R u32 Z1501 32),(R Z2299 u46 46),Z3596⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,Z956,Z1797,(R Z2620 u59 59)⟩,⟨⟨Z406,(R Z3972 u79 79),Z406,Z406⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z522,(R Z4062 u60 60),Z522,Z522⟩,(R Z1336 u122 122),(R Z2167 u122 122),Z3439⟩,⟨Z698,(R (R Z1550 u96 96) u126 126),(R Z2376 u126 126),Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
