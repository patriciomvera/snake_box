import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (lf 155653) (lf 1630279) (lf 3522847) (lf 16913301604)) (node (lf 87421443301523) (lf 132505178579145) (lf 3277149) (lf 87421443301523)) (node (lf 125906229436549) (lf 1843297) (lf 98966247473176) (lf 125906229436549)) (node (lf 1387141674136125476) (lf 110620845065368920025317422) (lf 11274993704) (lf 1387141674136125476))) (node (node (lf 13221798021) (lf 99135754527527676485861384) (lf 3424565) (lf 13221798021)) (node (lf 981886983952629915) (lf 1540282755513507910) (lf 3539301) (lf 981886983952629915)) (node (lf 10920940892388331929608) (lf 59930162274341) (lf 92369446043676) (lf 10920940892388331929608)) (node (lf 1531963) (lf 1007667) (lf 12080472116) (lf 1531963))) (node (node (lf 110510650499207) (lf 6241755205) (lf 3522881) (lf 110510650499207)) (node (lf 2214846489) (lf 14832853147) (lf 3539313) (lf 2214846489)) (node (lf 15906349229) (lf 57731273498697) (lf 109961766567966) (lf 15906349229)) (node (lf 516143) (lf 14093889002893577273406) (lf 2064451) (lf 516143))) (node (node (lf 84672462880915) (lf 14966972615) (lf 3260747) (lf 84672462880915)) (node (lf 123705863905425) (lf 139103053652125) (lf 83572547584016) (lf 123705863905425)) (node (lf 62125695639569) (lf 62129722662957) (lf 15033172003) (lf 62125695639569)) (node (lf 565315) (lf 3547567) (lf 876630) (lf 565315)))) (node (node (node (lf 1204359) (lf 47833655336967) (lf 3309863) (lf 16107044966)) (node (lf 1261056276323049492) (lf 123709085524113) (lf 3375457) (lf 1261056276323049492)) (node (lf 56628003282983) (lf 106390194929471083827036192) (lf 10201251864) (lf 56628003282983)) (node (lf 12685058213) (lf 62129856946225) (lf 11275165736) (lf 12685058213))) (node (node (lf 13355786375) (lf 114362699792520) (lf 3359031) (lf 13355786375)) (node (lf 51131384569883) (lf 188022797295686) (lf 3457383) (lf 51131384569883)) (node (lf 11879653513) (lf 13134568224772871192612) (lf 10469687324) (lf 11879653513)) (node (lf 4094124085) (lf 8523833403) (lf 12080627764) (lf 4094124085))) (node (node (lf 110510650499205) (lf 15906513101) (lf 3260741) (lf 110510650499205)) (node (lf 2214830097) (lf 6510321755) (lf 3252619) (lf 2214830097)) (node (lf 7449485359) (lf 57731273269289) (lf 131951999451166) (lf 7449485359)) (node (lf 8523341855) (lf 8658083937) (lf 13422477384) (lf 8523341855))) (node (node (lf 3556941843) (lf 62127843434569) (lf 3375445) (lf 3556941843)) (node (lf 811043) (lf 53332690001999) (lf 9664225296) (lf 811043)) (node (lf 132503030833297) (lf 139104396091597) (lf 1335398) (lf 132503030833297)) (node (lf 1630403) (lf 3293455) (lf 1032278) (lf 1630403)))) (node (node (node (lf 1409359877) (lf 98531217821735768159698950) (lf 3457321) (lf 16108052592)) (node (lf 10268893321) (lf 5973254165) (lf 3490145) (lf 10268893321)) (node (lf 6912598055) (lf 123709958095008) (lf 10201423896) (lf 6912598055)) (node (lf 20804255794) (lf 111225898279995991998988336) (lf 11275321384) (lf 20804255794))) (node (node (lf 22541666164741) (lf 1794253) (lf 3506487) (lf 22541666164741)) (node (lf 103914386186381) (lf 53332287348809) (lf 3309933) (lf 103914386186381)) (node (lf 1532079) (lf 129757741613220) (lf 10469859356) (lf 1532079)) (node (lf 139100906021045) (lf 16980476092) (lf 1597526) (lf 139100906021045))) (node (node (lf 918828891648401540) (lf 15906611405) (lf 3408201) (lf 918828891648401540)) (node (lf 6509830161) (lf 6241755165) (lf 3416479) (lf 6509830161)) (node (lf 3288719401) (lf 893035) (lf 11275624488) (lf 3288719401)) (node (lf 4228358193) (lf 3227907) (lf 13422649416) (lf 4228358193))) (node (node (lf 1677893637) (lf 62128917192781) (lf 3539285) (lf 1677893637)) (node (lf 55528357437477) (lf 69825498701855) (lf 131951059927056) (lf 55528357437477)) (node (lf 434227) (lf 8855504637150434525356) (lf 2064419) (lf 434227)) (node (lf 6778593349) (lf 3408153) (lf 15772418144) (lf 6778593349)))) (node (node (node (lf 11074084997) (lf 57729259970569) (lf 3309867) (lf 1925246)) (node (lf 1269787) (lf 186923151458324) (lf 3375461) (lf 1269787)) (node (lf 22542605918217) (lf 6913040483) (lf 10201579544) (lf 22542605918217)) (node (lf 1482921) (lf 132507124990128) (lf 12080300084) (lf 1482921))) (node (node (lf 40134926016521) (lf 1053962173398220994) (lf 3408193) (lf 40134926016521)) (node (lf 10551960982613844549658) (lf 5973286937) (lf 3408241) (lf 10551960982613844549658)) (node (lf 4094009381) (lf 13208337187768711561254) (lf 10470015004) (lf 4094009381)) (node (lf 139100905906333) (lf 69827243532351) (lf 835651) (lf 139100905906333))) (node (node (lf 6493974569610265067656) (lf 7449731143) (lf 3539273) (lf 6493974569610265067656)) (node (lf 123705863954585) (lf 139103053766813) (lf 3441023) (lf 123705863954585)) (node (lf 26941055115281) (lf 1941739) (lf 13422362659) (lf 26941055115281)) (node (lf 1441222253663977504) (lf 3350935) (lf 13422805064) (lf 1441222253663977504))) (node (node (lf 3556941829) (lf 132505178595529) (lf 3473751) (lf 3556941829)) (node (lf 55528894341157) (lf 105785658228184424664121374) (lf 86871619387416) (lf 55528894341157)) (node (lf 417811) (lf 62129856897071) (lf 98967321215016) (lf 417811)) (node (lf 97926681079912863791333380) (lf 3522841) (lf 15301656676) (lf 97926681079912863791333380))))) (node (node (node (node (lf 9518817198302440767492) (lf 47834058006599) (lf 3178789) (lf 15301853284)) (node (lf 87421443301511) (lf 132506252353741) (lf 3342685) (lf 87421443301511)) (node (lf 6641602578041397330052) (lf 70925010313249) (lf 10201096216) (lf 6641602578041397330052)) (node (lf 1387141674136125460) (lf 132507191861423) (lf 123156577386536) (lf 1387141674136125460))) (node (node (lf 4764803079) (lf 114362699792580) (lf 3473717) (lf 4764803079)) (node (lf 981886983818403986) (lf 1540282755513507910) (lf 3359079) (lf 981886983818403986)) (node (lf 10920940892388331913224) (lf 13134568226422340206660) (lf 98966515908636) (lf 10920940892388331913224)) (node (lf 8254906427) (lf 811059) (lf 15772057652) (lf 8254906427))) (node (node (lf 110511187370119) (lf 7315497029) (lf 3547567) (lf 110511187370119)) (node (lf 2214846481) (lf 14967070875) (lf 3359091) (lf 2214846481)) (node (lf 1433647) (lf 57731273498665) (lf 10603905054) (lf 1433647)) (node (lf 516127) (lf 14093889002892771967038) (lf 2064579) (lf 516127))) (node (node (lf 1220629) (lf 16040714439) (lf 3293515) (lf 1220629)) (node (lf 303139) (lf 1826911) (lf 85771570872336) (lf 303139)) (node (lf 7583703057) (lf 13429734148749316948012) (lf 15301640227) (lf 7583703057)) (node (lf 581699) (lf 3383707) (lf 1925206) (lf 581699)))) (node (node (node (lf 1597575) (lf 56630687948871) (lf 3375401) (lf 2064486)) (node (lf 1261056275853246472) (lf 132505178546321) (lf 3408225) (lf 1261056275853246472)) (node (lf 2751782919) (lf 106390194929469984315408416) (lf 123155503644696) (lf 2751782919)) (node (lf 103366241058964) (lf 111225898279995991999184976) (lf 15771959336) (lf 103366241058964))) (node (node (lf 1122313) (lf 114362699776136) (lf 3408183) (lf 1122313)) (node (lf 33537319477269) (lf 6510288983) (lf 3506535) (lf 33537319477269)) (node (lf 10994736881380318609442) (lf 15839568068) (lf 123155772080156) (lf 10994736881380318609442)) (node (lf 4094124061) (lf 8255135803) (lf 13422362691) (lf 4094124061))) (node (node (lf 110511187370117) (lf 14832738501) (lf 3227975) (lf 110511187370117)) (node (lf 6509830173) (lf 6241869853) (lf 3449251) (lf 6509830173)) (node (lf 7449600047) (lf 62129454227497) (lf 16912728094) (lf 7449600047)) (node (lf 8523341883) (lf 8657969249) (lf 123158724870216) (lf 8523341883))) (node (node (lf 29139004497941) (lf 62128917192783) (lf 3391829) (lf 29139004497941)) (node (lf 1351843) (lf 69825498701911) (lf 109960827043856) (lf 1351843)) (node (lf 132503030800529) (lf 139104396091565) (lf 1925155) (lf 132503030800529)) (node (lf 1613893) (lf 3391763) (lf 125359358771296) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 113263053914246) (lf 3522857) (lf 2064491)) (node (lf 10268876937) (lf 6241689621) (lf 3514795) (lf 10268876937)) (node (lf 6912532487) (lf 1013431976714698912) (lf 15771828248) (lf 6912532487)) (node (lf 20804157478) (lf 111225898279995991730552880) (lf 12080144436) (lf 20804157478))) (node (node (lf 40133852209157) (lf 1925325) (lf 3522871) (lf 40133852209157)) (node (lf 121508719730843) (lf 53332287348761) (lf 3285391) (lf 121508719730843)) (node (lf 1925295) (lf 57731273252903) (lf 15771861020) (lf 1925295)) (node (lf 139100906021021) (lf 16980345020) (lf 15033172035) (lf 139100906021021))) (node (node (lf 9961593105863934074886) (lf 6376005711) (lf 3424585) (lf 9961593105863934074886)) (node (lf 88521357631641) (lf 12839366271999406604316) (lf 3359103) (lf 88521357631641)) (node (lf 26941189333009) (lf 909419) (lf 12080021539) (lf 26941189333009)) (node (lf 4228358177) (lf 3252619) (lf 15772221512) (lf 4228358177))) (node (node (lf 3556974613) (lf 62128917192777) (lf 3359063) (lf 3556974613)) (node (lf 29139809902597) (lf 69825364451415) (lf 16912613392) (lf 29139809902597)) (node (lf 3959857203) (lf 1957999) (lf 2064547) (lf 3959857203)) (node (lf 4899512325) (lf 3424537) (lf 131956428636256) (lf 4899512325)))) (node (node (node (lf 13221568645) (lf 99135754527527676485877828) (lf 3326251) (lf 16913399920)) (node (lf 87421711769747) (lf 186922882859028) (lf 3391845) (lf 87421711769747)) (node (lf 26940786663433) (lf 106993846205060452603936802) (lf 86871887822876) (lf 26940786663433)) (node (lf 1482905) (lf 132507124760752) (lf 123157382692916) (lf 1482905))) (node (node (lf 40134926082057) (lf 5436448837) (lf 3440961) (lf 40134926082057)) (node (lf 10551960982613844549646) (lf 53332287234073) (lf 3441009) (lf 10551960982613844549646)) (node (lf 7315234853) (lf 13208364209916567142438) (lf 92369580261406) (lf 7315234853)) (node (lf 851282596235411612) (lf 69826438225983) (lf 1925187) (lf 851282596235411612))) (node (node (lf 7674638256168252850312) (lf 5302181903) (lf 3162443) (lf 7674638256168252850312)) (node (lf 123705863954577) (lf 139103322218701) (lf 3473791) (lf 123705863954577)) (node (lf 7583703085) (lf 1958123) (lf 13423108168) (lf 7583703085)) (node (lf 1441222253663879200) (lf 3416479) (lf 15033172054) (lf 1441222253663879200))) (node (node (lf 99516339626131) (lf 132506252353743) (lf 3490135) (lf 99516339626131)) (node (lf 55528894275589) (lf 123710025195679) (lf 10200834072) (lf 55528894275589)) (node (lf 1482805) (lf 69826572574799) (lf 11274838056) (lf 1482805)) (node (lf 125907571875973) (lf 3440925) (lf 15301697636) (lf 125907571875973))))) (node (node (node (node (lf 1106053) (lf 56630151028807) (lf 3227941) (lf 876646)) (node (lf 1253401) (lf 132505178579089) (lf 3211615) (lf 1253401)) (node (lf 8412490009117514285188) (lf 106390194929471084095537232) (lf 13087473688) (lf 8412490009117514285188)) (node (lf 1387137825643986964) (lf 131407344681134) (lf 125355600674856) (lf 1387137825643986964))) (node (node (lf 2617368583) (lf 936859236700815496) (lf 3506485) (lf 2617368583)) (node (lf 981886983952621714) (lf 188022797303895) (lf 3408231) (lf 981886983952621714)) (node (lf 11879653541) (lf 13134568226422340206628) (lf 10469531676) (lf 11879653541)) (node (lf 12685107355) (lf 203417839222834) (lf 131953475846196) (lf 12685107355))) (node (node (lf 110512261111943) (lf 7315628109) (lf 3178821) (lf 110512261111943)) (node (lf 6509830175) (lf 122060556427418) (lf 3391859) (lf 6509830175)) (node (lf 3288719399) (lf 62129454243913) (lf 125354929586206) (lf 3288719399)) (node (lf 1040447) (lf 14093884496544365527102) (lf 1032259) (lf 1040447))) (node (node (lf 1677893651) (lf 1712209) (lf 3342667) (lf 1677893651)) (node (lf 319523) (lf 53332690034775) (lf 9663963152) (lf 319523)) (node (lf 132503030849705) (lf 13429720636300764741676) (lf 15302156388) (lf 132503030849705)) (node (lf 811075) (lf 3178761) (lf 16107044950) (lf 811075)))) (node (node (node (lf 1597587) (lf 56630687883271) (lf 3408169) (lf 1032294)) (node (lf 1261056276323049480) (lf 132506252353681) (lf 3440993) (lf 1261056276323049480)) (node (lf 6912548903) (lf 123710025212065) (lf 125354526933016) (lf 6912548903)) (node (lf 4228276263) (lf 111225898279995991999184944) (lf 131952670539816) (lf 4228276263))) (node (node (lf 22541666164743) (lf 12175328519692063703106) (lf 3424567) (lf 22541666164743)) (node (lf 85837127663781805736280084) (lf 5973401673) (lf 3539303) (lf 85837127663781805736280084)) (node (lf 1433773) (lf 15839568036) (lf 125354795368476) (lf 1433773)) (node (lf 4094074925) (lf 139104127525053) (lf 13423370312) (lf 4094074925))) (node (node (lf 110511187435657) (lf 15906480325) (lf 3342663) (lf 110511187435657)) (node (lf 2214797329) (lf 6510321741) (lf 3187075) (lf 2214797329)) (node (lf 16040468655) (lf 57731139051561) (lf 10604232734) (lf 16040468655)) (node (lf 8523341871) (lf 3162371) (lf 125357748158536) (lf 8523341871))) (node (node (lf 1946361877) (lf 53331750395977) (lf 3473749) (lf 1946361877)) (node (lf 1351717) (lf 53332690001951) (lf 9664380944) (lf 1351717)) (node (lf 797232803100295312) (lf 139104127590605) (lf 16107044899) (lf 797232803100295312)) (node (lf 5167980613) (lf 3490067) (lf 15033221216) (lf 5167980613)))) (node (node (node (lf 2483200005) (lf 1646665) (lf 3162411) (lf 2064619)) (node (lf 10805780617) (lf 186923151458372) (lf 3539297) (lf 10805780617)) (node (lf 88859811084653856798556166) (lf 123709957996704) (lf 131951596797976) (lf 88859811084653856798556166)) (node (lf 20804255782) (lf 111225898279994892218925104) (lf 13087703092) (lf 20804255782))) (node (node (lf 22541666230281) (lf 1695939) (lf 3350935) (lf 22541666230281)) (node (lf 8117288054694580748428) (lf 48934106505241) (lf 3309935) (lf 8117288054694580748428)) (node (lf 1053944579064430754) (lf 13208364209916567371846) (lf 131951865233436) (lf 1053944579064430754)) (node (lf 139100905971885) (lf 139104060407996) (lf 15301640259) (lf 139100905971885))) (node (node (lf 87420906365063) (lf 5436465167) (lf 3457353) (lf 87420906365063)) (node (lf 88521357631633) (lf 139103322218715) (lf 3383707) (lf 88521357631633)) (node (lf 7583703087) (lf 876643) (lf 12080930868) (lf 7583703087)) (node (lf 1441185969645944864) (lf 3293443) (lf 131954818023496) (lf 1441185969645944864))) (node (node (lf 1946329093) (lf 62127843385361) (lf 3408215) (lf 1946329093)) (node (lf 55528894308389) (lf 69825364418639) (lf 9664708624) (lf 55528894308389)) (node (lf 3557187603) (lf 69826572574823) (lf 1032227) (lf 3557187603)) (node (lf 6778626117) (lf 3473689) (lf 16913268832) (lf 6778626117)))) (node (node (node (lf 13221601413) (lf 99135754527523827993837576) (lf 3375413) (lf 16107159664)) (node (lf 120407194837147) (lf 186923151294484) (lf 3457381) (lf 120407194837147)) (node (lf 10920940892388331929636) (lf 1876069) (lf 10469269532) (lf 10920940892388331929636)) (node (lf 1384601) (lf 132506990543024) (lf 125356405981236) (lf 1384601))) (node (node (lf 79791760533807327459983364) (lf 6241787981) (lf 3473729) (lf 79791760533807327459983364)) (node (lf 1318945) (lf 6376104027) (lf 3457393) (lf 1318945)) (node (lf 7315365933) (lf 13208364209366475784230) (lf 98966650126366) (lf 7315365933)) (node (lf 516155) (lf 14093889002893577404510) (lf 16107044931) (lf 516155))) (node (node (lf 7674638256168252833928) (lf 100949364644900102929432590) (lf 3195211) (lf 7674638256168252833928)) (node (lf 123705863938201) (lf 123709890863261) (lf 3506559) (lf 123705863938201)) (node (lf 3288670225) (lf 1941613) (lf 704547) (lf 3288670225)) (node (lf 1441222253529661472) (lf 3449251) (lf 15301640278) (lf 1441222253529661472))) (node (node (lf 86321931657349) (lf 123709085573265) (lf 3539287) (lf 86321931657349)) (node (lf 88255274378863047984037892) (lf 123710025097375) (lf 10939990040) (lf 88255274378863047984037892)) (node (lf 33538661834789) (lf 69826572574767) (lf 13087604776) (lf 33538661834789)) (node (lf 918844288368394372) (lf 3359007) (lf 15772450916) (lf 918844288368394372))))) (node (node (node (node (lf 1597573) (lf 56630687899719) (lf 3309861) (lf 1925222)) (node (lf 18143619751945) (lf 132506252353737) (lf 3318163) (lf 18143619751945)) (node (lf 3154452519) (lf 106390194929471084095537184) (lf 109961363914776) (lf 3154452519)) (node (lf 1387141674136010772) (lf 1974385) (lf 11275124776) (lf 1387141674136010772))) (node (node (lf 4765048839) (lf 110514207752328) (lf 3522869) (lf 4765048839)) (node (lf 1286173) (lf 188022394642502) (lf 3424615) (lf 1286173)) (node (lf 11342749833) (lf 13134550210374361710628) (lf 109961632350236) (lf 11342749833)) (node (lf 1548349) (lf 8523833435) (lf 16912908340) (lf 1548349))) (node (node (lf 84122371432581) (lf 14832771277) (lf 3227973) (lf 84122371432581)) (node (lf 2214830105) (lf 1810525) (lf 3539315) (lf 2214830105)) (node (lf 4228259887) (lf 62129454243881) (lf 10604036126) (lf 4228259887)) (node (lf 8523341871) (lf 8658083953) (lf 1597566) (lf 8523341871))) (node (node (lf 1946329107) (lf 53331750412361) (lf 3359055) (lf 1946329107)) (node (lf 417827) (lf 69825498701915) (lf 98965710602256) (lf 417827)) (node (lf 132503030833321) (lf 139104396091621) (lf 835619) (lf 132503030833321)) (node (lf 1614019) (lf 3326217) (lf 2064470) (lf 1614019)))) (node (node (node (lf 873787397950718084) (lf 98531217785703672605851654) (lf 3424553) (lf 16107044971)) (node (lf 10330573015638421438472) (lf 8855378520966094717072) (lf 3473761) (lf 10330573015638421438472)) (node (lf 56627600613383) (lf 123709958095056) (lf 10201382936) (lf 56627600613383)) (node (lf 170428463464486) (lf 111225344864161882050265136) (lf 16912810024) (lf 170428463464486))) (node (node (lf 40134925950983) (lf 1695949) (lf 3473719) (lf 40134925950983)) (node (lf 103914654638235) (lf 5973401625) (lf 3178861) (lf 103914654638235)) (node (lf 1925293) (lf 15369535652) (lf 10469818396) (lf 1925293)) (node (lf 4094074909) (lf 16980476124) (lf 704579) (lf 4094074909))) (node (node (lf 86321394720901) (lf 13758931085) (lf 3375433) (lf 86321394720901)) (node (lf 6509830169) (lf 6510321693) (lf 3219847) (lf 6509830169)) (node (lf 1450033) (lf 62129453998121) (lf 11274616867) (lf 1450033)) (node (lf 8523341855) (lf 3187075) (lf 13422608456) (lf 8523341855))) (node (node (lf 29138736029701) (lf 62127843418185) (lf 3490133) (lf 29138736029701)) (node (lf 29140078370853) (lf 69825498701903) (lf 9664512016) (lf 29140078370853)) (node (lf 1080961229026328744) (lf 139104127590573) (lf 16107462768) (lf 1080961229026328744)) (node (lf 42336097181701) (lf 3375385) (lf 15033262176) (lf 42336097181701)))) (node (node (node (lf 4630814725) (lf 40136939708425) (lf 3244331) (lf 1032299)) (node (lf 720660063086346376) (lf 1531274456746983444) (lf 3342691) (lf 720660063086346376)) (node (lf 1384489) (lf 123709823778976) (lf 16912678936) (lf 1384489)) (node (lf 170428463464486) (lf 132507124990160) (lf 109963242962996) (lf 170428463464486))) (node (node (lf 40133852274697) (lf 1794255) (lf 3375425) (lf 40133852274697)) (node (lf 8117414157133615890572) (lf 6510288921) (lf 3375473) (lf 8117414157133615890572)) (node (lf 7315267629) (lf 13208364209916567371814) (lf 16912711708) (lf 7315267629)) (node (lf 139100905971869) (lf 70927023726687) (lf 15302418532) (lf 139100905971869))) (node (node (lf 96217938927759) (lf 6375989319) (lf 3490121) (lf 96217938927759)) (node (lf 123705863954589) (lf 123709890977949) (lf 3408255) (lf 123705863954589)) (node (lf 3288703017) (lf 1007723) (lf 1335363) (lf 3288703017)) (node (lf 1441222253663977520) (lf 3326211) (lf 16913072200) (lf 1441222253663977520))) (node (node (lf 3557007381) (lf 123709085573321) (lf 3424599) (lf 3557007381)) (node (lf 55528088969221) (lf 69825364418591) (lf 85772107743256) (lf 55528088969221)) (node (lf 483379) (lf 62129856897103) (lf 1335422) (lf 483379)) (node (lf 6778560517) (lf 3490073) (lf 15033417824) (lf 6778560517)))) (node (node (node (lf 13221666949) (lf 99135754527527676485877768) (lf 3391797) (lf 2064510)) (node (lf 981871590655615122) (lf 52232775721031) (lf 3506533) (lf 981871590655615122)) (node (lf 10920940888539839889416) (lf 57731139018789) (lf 10940022812) (lf 10920940888539839889416)) (node (lf 12080971928) (lf 1007715) (lf 12080431156) (lf 12080971928))) (node (node (lf 79791760605864921497911300) (lf 7315529805) (lf 3506497) (lf 79791760605864921497911300)) (node (lf 2214846493) (lf 14967087323) (lf 3482023) (lf 2214846493)) (node (lf 12684992677) (lf 62129454243941) (lf 10603749406) (lf 12684992677)) (node (lf 8523341883) (lf 14093889002893577404478) (lf 16107724912) (lf 8523341883))) (node (node (lf 1234013787435204627) (lf 14966989007) (lf 3244363) (lf 1234013787435204627)) (node (lf 123705863938193) (lf 139103322218653) (lf 3539327) (lf 123705863938193)) (node (lf 7583703081) (lf 62129722662989) (lf 1335382) (lf 7583703081)) (node (lf 1597507) (lf 3514795) (lf 835670) (lf 1597507))) (node (node (lf 99516339626117) (lf 123709085556937) (lf 3178845) (lf 99516339626117)) (node (lf 88255274414894044026257412) (lf 122610177917086) (lf 92369177608216) (lf 88255274414894044026257412)) (node (lf 33538661720085) (lf 69826438291535) (lf 109962437656616) (lf 33538661720085)) (node (lf 1026932878448541828) (lf 3490079) (lf 131956697071716) (lf 1026932878448541828))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188610582e90541 0x12e424dc4d10935 0xf8c23982a28c47 0x142312c08d07de) (w 0x1cc0c14051849e 0x1354239424f82e2 0x10a2314c44f0c4f 0x18b61f7862b89aa)) (q (w 0x1cc0b880890322 0x734083818e8c5f 0x100c20b80fd0256 0xf341e883cf07a6) (w 0xabc04444038006 0xf1c1ba83be8c63 0x18d631383ee8c67 0xad40468637854a))) (q (q (w 0xe840c84639806e 0xf7c26c84310782 0xf7623b847b07ba 0xa6231dc1710321) (w 0x1354269463d855a 0x190615682a68c7f 0xbdc321c3dd0549 0x169c1b3859c8c8b)) (q (w 0xc6419a46478b4a 0x192e0ce85788c93 0x193623984d508d1 0xfee21084cb07f5) (w 0x1222210c4d10871 0x1946269864f89aa 0x130c1d246538612 0x12fc23c44c387c6)))) (q (q (q (w 0x18ac20e46558952 0x1966268846a8caf 0x1242327c64f08e5 0x108420f44918926) (w 0x192a32ec1d50cb7 0x7141e0465f8336 0x198e26a84368cc3 0x1482332c62b086d)) (q (w 0x10a40c74667833a 0x19ae14383168cd3 0x128c336c4d5096d 0x19c633281da8cdf) (w 0x118a339c4d10971 0x4ac1168419090e 0x96e12d82a08ceb 0x106e09583d90835))) (q (q (w 0xeca33bc3a3064d 0x134420f4679836e 0xb841b483b48cf7 0x11bc24984248cfb) (w 0xa6c340c1850cff 0x127425f846c8d07 0x1a1e193829b0d0b 0x11ba344c65b03b9)) (q (w 0xd741da446f8926 0x1a3626a84a28d17 0xc3a347c3a70781 0x1064095469185b6) (w 0x134e33684d28833 0x19e2336c2c10621 0x98c1c2469385be 0xafc1258238870b))))) (q (q (q (q (w 0x1a5618a831704c2 0x3d40af8689030d 0x1a5e0e2818e8d13 0x10ea34cc4d10819) (w 0x11f234dc40f0996 0x1a7621982a907c2 0xa8234fc0ed0239 0x63c21883df08f6)) (q (w 0x11da1efc1c505d6 0xa8423bc4d90996 0xf7c1d086610d43 0x132c22943df85d6) (w 0x10b2351c48d0cc3 0xf42216c4d90996 0x1a9600184170992 0x103a0dac1b50269))) (q (q (w 0x6c40da440f8996 0x6d6264845e8363 0x1142353c2eb0541 0x63a354c46b09a2) (w 0x6e409a46ab82e2 0x2de05b81b98366 0xf5a356c0f5064d 0x11ac14a43d787b2)) (q (w 0x124c23d43d987b6 0x472358c4310d5f 0x1aaa359c34b01ea 0x1dc14c46b5838a) (w 0xf7e1e483de8d6f 0x1ae60c1865b03b1 0xc1a35dc2730615 0x1ac40c946bd8c9e)))) (q (q (q (w 0x115e24984568d7f 0x23c1fcc3e107f1 0x1b0e0f882948d83 0xa362c06d0a45) (w 0x19a21e8c3d307a2 0x1a6423543d387c6 0x19a6235829887c7 0x87234cc265072d)) (q (w 0x1672363c03b069a 0x104a364c59703e2 0xf84219441387c2 0x1cc0b881848867) (w 0x109e1f084268d97 0xc2a352c6a50255 0x105c09546cd8d46 0x1b3e1d1818e882f))) (q (q (w 0x12f222fc45f0459 0xe5424784bd897e 0x13441f8448f8616 0x57c359441f883e) (w 0x1b4603685268d67 0x1302369c49b0819 0xf86220839507c2 0x1a5a36ac0730309)) (q (w 0x1152338c1c50ce2 0x1b5e1fa8455897e 0x23a362c0730d89 0x1aa414d46d78dae) (w 0x1b6621d81da8d53 0xfc236dc1eb0535 0xf3400146dd8cb2 0x73c0ca43cd879e)))))) (q (q (q (q (q (w 0xf6e1ed8668879f 0xa9a208c4bf0821 0x19a631886358c6a 0x22236fc6bf054d) (w 0x18ba370c2990dba 0x132c1f946e3838a 0x224372c43b07e7 0x1ba60e181948dcf)) (q (w 0x1af617586bd0d4d 0x11ca210c42108d5 0xbac2c844738cc6 0x26c03046638b02) (w 0x1bb626a840a8dd7 0x1ac415344298852 0x76a378c1970ddf 0xabc2cc46f38842))) (q (q (w 0x195c0c146f58a02 0x1b406386688def 0x1bee209811c8df3 0x1be20eec6e703b9) (w 0xe8c19246e7855e 0xabc33446f9830a 0xcd41cf83c48cd3 0xef61ba83bc8dfb)) (q (w 0x1362269c4d30725 0x7c414d46ff8996 0xa9432682988e03 0xcec32a82a68c9b) (w 0x1c1626884a48e07 0x12ea383c6290439 0x129c1c684bb8996 0xe840cb4709866e)))) (q (q (q (w 0x136421783c5032f 0x129c25484cb097e 0x188e311838c8e17 0xe8c24984ab0671) (w 0x11ee15386f108f6 0x1bc616d827f062d 0x127a385c70b066d 0x1a14191470d8926)) (q (w 0x1bfe37f84a68d0b 0x11aa254c4bf0951 0xab414d47058e0a 0x128a387c2150d92) (w 0xbdc2a544a38dda 0xa72376c5e70c3e 0x12fc24e47118cfe 0x114e25d8452893b))) (q (q (w 0xe413a8221072a 0x12fe10083388977 0xa389c3670761 0x58427a43d787ae) (w 0x81c23d47158c3a 0x15602a805a8e2f 0xdd41c98453043d 0xc6419b405b84ea)) (q (w 0xe34339846a84eb 0x1aa410e446b8532 0x57c0ae84f08ce7 0x1106221844089e3) (w 0x1aa610383190671 0x1c0e1ba82070e05 0x1c6627981610c35 0x1c6e304816109dd))))) (q (q (q (q (w 0x129a386c70d07ed 0xb8c18844a78996 0x1c7610382a08997 0x132a200c4430801) (w 0x6d42234443858e 0x18020dac1f9045a 0x142223c5d703e2 0x7a4109401d803a)) (q (w 0x7a60f381fe80a3 0xdc20fec1e703f9 0x3ac08241ff86b2 0x3ae0758102820b) (w 0xd92081c35b0709 0xd441b1421386a2 0x456072811486c7 0x8420fcc1e103f1))) (q (q (w 0x78c107421183c6 0xd961a98380841f 0x3f218dc3550635 0x38c07f40fd81c6) (w 0xdc615586a681ff 0x1a521c0c3410d51 0xbd412d41e783ce 0xe160b084ba84b7)) (q (w 0x16a25dc3450e05 0x38c201405b868a 0xe1ea80028807 0x17a1eac3eb00bd) (w 0x1054095405f87da 0xfae22d822c8257 0x8b21f6c45d0459 0x118c116441588c2)))) (q (q (q (w 0x8b6232822c88b7 0xc6a12ec46704b9 0x13141d2431b892e 0xe9626383a488bb) (w 0x9721fec4d507f9 0x13441ea425d89aa 0x1176268845c87ab 0xffa1fbc49307ed)) (q (w 0x124c02f43ff8926 0x4ae266812a80bf 0xfb21f5c4cd07d5 0x132420243ed899e) (w 0x112e264844a880b 0x1052224c4b30891 0x121c1f444158966 0xe243800287d3))) (q (q (w 0xf9a22dc48708b5 0x8d400743e7886a 0x77e0ef800e846b 0x3a21ac57d001d) (w 0x16b400744618b6e 0x11962e1800e88c7 0x3a233c5c7001d 0x16c400744878b7e)) (q (w 0x125e282800e8927 0x8e2007c595001d 0x1c11c400d801a 0x2e0058238800f) (w 0xc6a0efc55703bd 0x154421a423981d2 0x10d62b284608637 0x1192230c55b08c5))))))) (q (q (q (q (q (q (w 0x15dc23344638ae6 0x119e2b7848688cb 0x125a243c55f0925 0x1554007449389fa) (w 0xe161a78384801f 0x75224bc0f50df1 0x70c31d84b38cca 0x3d433b8180898b)) (q (w 0x13260d78536898f 0x13360ba81730d49 0x131e33d849b098d 0x133e14381fb0455) (w 0x642268c1c30321 0x5041d944d58866 0xa1c11441ff83fe 0x165c103859e8a0b))) (q (q (w 0x16941ba859e8ab7 0x180c0f885d88acb 0x7fe0ff83ae8adf 0x18ea262c1af0989) (w 0x15f60e181710dee 0xf2c06782bb0d75 0x16b613982208b2b 0x16c604786dd052d)) (q (w 0x8822dbc2cf00da 0x196414d45bf8d9a 0x42408786a48b87 0xdd408683368213) (w 0xb9c347410f8632 0x9ac138822c8b8f 0x1996086827484d7 0x19de18282c70765)))) (q (q (q (w 0x1a3e1a883530719 0x1a5607280e30239 0x84a352c2c90459 0x222109c45b0962) (w 0xb41eb44b180ca 0x12c404686a98062 0x171c32883068963 0x8b2328c2c905ce)) (q (w 0xe541c9835f06f6 0x106c0bb81908d77 0x48c09080f1020e 0x1bde0bc81908d9b) (w 0x1aa637b86a90d99 0x122a345c2c70d15 0x1be618386cd87b6 0x1aa42e3826b0d75))) (q (q (w 0x1aee08683388b8f 0x1aa2381c6a90459 0xe52354c4330826 0x9cc11081230642) (w 0x42c0c943218076 0x1c00584648e3f 0x12402e47218c32 0x10402a4049809e)) (q (w 0x156138830a8083 0x2e202ec02d0119 0x5241df47238802 0x78414a4147828e) (w 0xfac25783628e4b 0x72c0c7472786a2 0xd8e09b83628e53 0x47a394c1770e51))))) (q (q (q (q (w 0x9d2395c0e501c6 0x23a0a4c149028a 0xc8a396c03100e2 0x914191472f8632) (w 0x1cce1ae83ae8e63 0xc2210fc03b043d 0x2c21a425584aa 0x48a21ac007001a)) (q (w 0xf6239ac0f70062 0xea41df423b8476 0x5440ab841887b3 0x1c00584868e6f) (w 0x88239cc5e3001a 0x482351c3090d46 0x41c0e081db0d36 0x6fc1d483c08d37))) (q (q (w 0xfe425841bf8cea 0x5440df822d09be 0x103c381415782ae 0x1b9404741bf8c56) (w 0x6ac00187368783 0x110421981d90dee 0xc4016829908e2 0x1bfc1e141ab80da)) (q (w 0x128e25181208dcb 0x8861fa84550441 0xd92381c10d023d 0x14c1e283e9096a) (w 0x9408681070742 0x18fc05d83cf0322 0x2341f783fd0c56 0x96419c4025839e)))) (q (q (q (w 0x43418c83430cca 0x41e34684be80a7 0x10cc0ed811b079d 0x18b437b42598882) (w 0x117c11683d10962 0x6ac3798298878b 0xf040ed41ab80da 0xfa621984ac8783)) (q (w 0x12c617782e708b5 0x6520a8c1510d35 0x117a25fc08d0c5a 0x1cda316c2ef05ce) (w 0x113c354863f07b2 0xd9410886c708b2 0x18b411684b50896 0x7141e4834d0962))) (q (q (w 0xf12108c2e705de 0x2ea1b2c1f703ea 0xfcc1fe848d04aa 0x1be205dc08d07de) (w 0x1b6212ac2cf00da 0x23401283f302ba 0xf4c20540258176 0x1cac36983268177)) (q (w 0x55a1e9c0e301d2 0xb3410886a304ce 0x55e1a681f107a6 0x99c13680710789) (w 0xf1632885bf0b62 0x10dc21d8267037d 0x55c10881db0d46 0xf4c32883c5059a)))))) (q (q (q (q (q (w 0x1c820abc34d03e2 0x19f20dfc619001a 0x43425f4211836e 0x12fa0abc1c502ae) (w 0xc820abc1570216 0x10f42078661097a 0x2c23343218876 0x6421e2c611001a)) (q (w 0x12521e9c4370c56 0xbc4012830704b2 0xfcc36c4025839e 0xbc6145822884b3) (w 0x6e114801b0445 0x6521fec1e90445 0x103c34f44598c56 0xf6e03683da88cf))) (q (q (w 0x55a246c3e90329 0x17842d78151038a 0xd3401d82bb019e 0x17a41e485dd0b92) (w 0x7140ed4151870e 0x17940af832102af 0xd342f483c902a2 0x33c2ee85c90576)) (q (w 0xc86253843a82a3 0xb1c16786790a51 0x12d60db818a8963 0x12d403d8041090d) (w 0xa2c06a8049020a 0x42c1b2404186d6 0xbbc0d585b7097e 0xe74020852904aa)))) (q (q (q (w 0x53c0ae84ed0516 0x17842d7855d022e 0x150c0e286510bba 0x179c25885e9004a) (w 0x96067838702a2 0xc2c1e8823b0c59 0x1bdc396805d060e 0x10fc31583f30922)) (q (w 0x76c21b84390876 0x12c42f481c5004a 0x33c2f085af0aba 0x17a2012c2b70bce) (w 0x171a012c0250792 0x18ac31f840f097a 0x76c21b843b087a 0x57c1e585e9038a))) (q (q (w 0x157401285e50696 0x33c2ee85e10b5e 0x704088818e804b 0xc08981928083) (w 0x86c2d540498832 0xc5203dc1e303c2 0x14206ac2fd04ee 0xd9c1d7415184c2)) (q (w 0x8ee01081048357 0xa9202dc20700b5 0xcd212ac3070c9e 0xf0a102c377040a) (w 0x11140fc430b86ea 0x96c12e4365879a 0x96e313837b0406 0xa8c12ec6550669))))) (q (q (q (q (w 0xdde32a83388547 0xe7202dc03700b5 0x1bfc1df437b850e 0x1116342829a881f) (w 0x121e18c833f0649 0xa62258c2870629 0x39c0c744b5857a 0x33c04444bf81ca)) (q (w 0x16de039829a8b63 0xc422dfc06d0cd1 0xabc15345c781b2 0x171c281462d83c6) (w 0x78c1b885b30c5a 0xb3c06583068ca3 0xc1e15582eb0792 0x140c063806d0c61))) (q (q (w 0x122418385b30b8e 0x194423e862707f2 0xb04161809d0a4a 0x194618885b2813b) (w 0x100405c80bd018a 0x14fc17b82a908fa 0xb0c04c81e3013a 0x16bc2e281c50582)) (q (w 0x100633f8182813b 0x2da330c28d0625 0x16ec2ab804f00ae 0xaa4391847c809f) (w 0x1c0ef405783c6 0x155e13d80b7801a 0x60a33ec5bb048e 0x26c292469b80ee)))) (q (q (q (w 0x7940f186ba8d47 0x155e14185568d53 0x11f21fec01b07f9 0x1a8c29f46bb89aa) (w 0x1a9c17583dc8d47 0x10840ec46c783c6 0x78403b81af053a 0xadc36385ae8843)) (q (w 0x10842c9819b0a06 0x32c2e281c50792 0x92369c525059e 0x15ec15b86c70202) (w 0x1fc0cc85030316 0x1b660e281b70336 0xa5426ac4d508e1 0x1bce0b881c503c2))) (q (q (w 0x164c37982ab0b5d 0x1ab236cc6d30db2 0x1282379c1e503c2 0x19a42d746f98df6) (w 0x1712390c0730df7 0xf242e246d98db2 0xca236cc6d90e47 0xed423a835d0936)) (q (w 0x140c2da80250c5a 0x66c07681010af6 0x6dc03f818b0332 0xeca03fc1e503c2) (w 0x406213824f034e 0xadc039829b08e2 0xdc42d7432983c2 0xdc423981d88b6b)))))))) (q (q (q (q (q (q (q (w 0x16bc39185c5038a 0x189c2da437183c6 0x78c0e281d7086e 0x13c02c814f0b8a) (w 0x34418184e9008e 0x2c405780a506e2 0x1f41d981a7034a 0x1fc2c983290a06)) (q (w 0x77c36986d9058e 0x9240034047813a 0x13e2e3831705fa 0x1074313862d0b5d) (w 0x13c1d74059849e 0x6dc2c980590a06 0x29405180d705be 0x13e2dd81a7034a))) (q (q (w 0x13c02cc2df0765 0x140c15c838480fb 0x164c0cc819b0af6 0x13a41e380c90842) (w 0x16ac33e827d0b7a 0x7140f080d5062a 0x1bea03fc2c705fa 0x2f406c850300da)) (q (w 0xb6c1ae800700fe 0x27c2e283b30762 0x16cc027807d0a4a 0x2742dd81e3008e) (w 0x9f418a404783be 0x1f621384a0809f 0x1fe1d982510761 0x28e0f186bd0b89)))) (q (q (q (w 0x28c06280cb0d45 0x28e16382ab0e46 0x14fc27482fd009d 0x13e05e80bf0192) (w 0x1dc0c183fb0159 0x66c2c98171035e 0x149402785bf0a06 0xb1c05185b305be)) (q (w 0x341d9809903c6 0x13e2dd85af00fe 0x1fe261841d0305 0x11bc051c2c70539) (w 0x1dc0c18425075e 0x164c0b881a703c2 0x1c440c140a58336 0x292056c1e100ee))) (q (q (w 0x14940cd81bb0282 0x194204dc1a50136 0x1abc15482e305da 0x164c0b884d10862) (w 0x2840db80af0166 0x6940f1809b0a7e 0x149204dc04f0b5e 0x164c0db80a18dce)) (q (w 0x18b423e8427049e 0x140c2d781a703c6 0x274023804f0136 0x13e1a486a8808f) (w 0x15ea04dc3d303b1 0x16ec2ab409d833a 0x2c634e863a814b 0xdd431986ff0669))))) (q (q (q (q (w 0x15a059c1e503c6 0xaa202bc1cf05ee 0x73c31d40c583c6 0x11e02385c08197) (w 0xc42059c3470165 0xb7c2e040d181ba 0x70c06180b88283 0x69631482a68173)) (q (w 0x16da0efc0d70621 0x624196425183c2 0x140a181c3670762 0x78c0cd86930142) (w 0x1902194c5b30143 0x274281437183c6 0x19642548251009e 0xab41b8847508f2))) (q (q (w 0x2762dc83290b26 0xc5c161825f05fd 0x2742e042518622 0x15c2e2409d8b5e) (w 0x16cc04c8251017a 0x27a02bc5af0a7e 0x2402b82c10282 0x10cc34b40098b66)) (q (w 0xcf41d084ad00af 0x7940f183750166 0x8aa04fc1c5021a 0x10c06c822903ce) (w 0x10c4357862c8167 0x2cc0a0c5030322 0x5c402385bb050e 0x6740a040b38b26)))) (q (q (q (w 0x2cc2de809f0af6 0x2842c98171038a 0x2742d580090b82 0x11c2d785b90b66) (w 0x11e161866c8013 0x1b1a004c0090b89 0xaac1ef409d8566 0x140c0ce857b021a)) (q (w 0x17141e481c5013a 0x16e42d7809d83c6 0x3040ec40098012 0x29600580a4813f) (w 0x292059c00b016d 0x2ca052c27b0b76 0x12c26740b38b76 0x50616a82c4816f))) (q (q (w 0x75a128c4010535 0xb6c2e042c1838a 0xbfa19ec30f0653 0xca418b837181b2) (w 0xca6118822f067a 0x16bc0b886bb0189 0xc3c17185c5038a 0x1c921c2c5c105b6)) (q (w 0x15ea1fdc2c7055e 0x37c2748199006a 0xabc2df86250a4a 0xfec18b80bd03c6) (w 0x140c06284750cb2 0xcf417185af0652 0x64206fc3850b26 0x2c2194c171038a)))))) (q (q (q (q (q (w 0x2c62e2853f039e 0xcf617181e305f6 0xcf405982fd0161 0x2c62d782e303c6) (w 0x10cc0ca81c50b89 0x15ec08680c508fa 0x16bc05885930332 0x2842e040b185c6)) (q (w 0x1c8428140a18b5e 0x3162c980bd03c6 0x37429281af0159 0x164c0b882c7018a) (w 0x2c418783150142 0xe3a050c0df0b72 0x5841ba804f0cde 0x16f42d584e9069e))) (q (q (w 0x2cc052827704fa 0x241d782c506ba 0xe425140ad84ca 0x13a41a78161009e) (w 0x9dc13e85bd0b56 0x2b416a80b3014a 0x17042e285b9021a 0x4342dc40398142)) (q (w 0xaa423e8433032a 0xbec2e2853f039e 0xb8c12f85af0166 0xe605081e30072) (w 0x13e0cc833d0b25 0x12ac22b82ad00f5 0x78c10a8345066a 0x17141ba85af03ca)))) (q (q (q (w 0xb542e0407b8b72 0x9dc05980ad858a 0x994004807b0b56 0x2b4052407b8142) (w 0x284004807b0b7a 0x97c02780b28013 0xe42bd85af0012 0xebc2e040098142)) (q (w 0x2840048249048e 0xe60af83928013 0x16e2027c6530785 0x16bc00485b3013a) (w 0x7141e483dc8013 0x1b74045407b85d6 0x2860768330813b 0x1cca052c2870455))) (q (q (w 0x7a2056c323058e 0x2c6111801b049a 0x142059c0730c61 0x88c11582630052) (w 0x7e00f81e8818b 0xe0410381190439 0x91415e822c81bf 0x4fc01080ea82c3)) (q (w 0x812075c32d0656 0x1e41eb413f868a 0x34249420580d2 0x91e28980070016) (w 0x93613b827f0015 0xf12198c6270549 0xa6219ec611000e 0x13340c1438589aa))))) (q (q (q (q (w 0x101438f80fc871f 0xf1620c84170006 0xf76205862b0325 0x8042b682f109c9) (w 0xce4087815d0056 0x10442548695023e 0x159c34b8343085e 0x38c07380e50aea)) (q (w 0xbc60cc854f01d2 0xf021fdc43703ad 0xce21e0c03502ba 0x3a607480e5040e) (w 0x10062ac83490acd 0x15b2202c1990a9e 0x1c4c2b38421868e 0x153c20282f10ac6))) (q (q (w 0xd9c21044058332 0xbc42b1832d0ace 0x10140c481990a9e 0xbc60cc854f0802) (w 0x102c31586970ae9 0x38c07380e5023e 0xbc60cc854f05e2 0x157405e85bf0a39)) (q (w 0x8ac10081e70d26 0x156427282890452 0xbc4015803b006a 0x13ec2b581990a9e) (w 0x1afc15240358336 0xa94175857485e3 0x1abc01a85610566 0x39c07281930862)))) (q (q (q (w 0xd62ae819b09f6 0x15c2159c6e5066d 0x3940c94035806a 0x38c365865701ce) (w 0x152200c0350aa6 0x7440c04055859a 0x104c21384bf0d2a 0xd2407484ad0866)) (q (w 0xd42a980e301ce 0x99411140e98ace 0xbac33b81eb0402 0xb1c2b0829507be) (w 0x69c28e83b305be 0x12440c2818100ee 0x10ac218867b0cb2 0x3a42ac85750d6a))) (q (q (w 0x154c07180e701ca 0x6742a78571006a 0x1472074c40109f6 0x60403b81a700b2) (w 0x154c07180e7030a 0x1ad42ba40e3806a 0x38e071841d0c56 0x154c07282ab0ac2)) (q (w 0x38a073c571006a 0x15c401a855301ca 0x15841e48574806b 0xd607380e9006a) (w 0x1172071c25f062d 0x19fc14c40e5874e 0x3a6100822681cf 0xe720e8c02103f9))))))) (q (q (q (q (q (q (w 0x15720fec3690506 0x79411c4035806a 0x7e125801e83cb 0x43a0b0c35102c1) (w 0x2fc262410f868e 0x84e1a88212844f 0xf0211cc2ad0975 0xbd412d425f819a)) (q (w 0xa0e1a1866484b7 0xa5212dc26904b5 0x99c01782050d4a 0xd410d821d04da) (w 0xb24166822c84d3 0xf0618c86ac84db 0x4340b884330325 0x52c05d811c87bf))) (q (q (w 0xa0c08683430292 0x4340b883dc8177 0x90c1c483628293 0xf7c2508327064a) (w 0x4ac2578149023a 0x2ec18c810d0686 0xa0c1a980f502e2 0x90c39340bb806a)) (q (w 0x4ac1d583a48257 0xc941c481370176 0x241ef84a1064e 0xd0c08e828300a6) (w 0x130a095c319021a 0x3ec0c2413783ca 0x52e01a83648293 0x5a61b581690739)))) (q (q (q (w 0x69c14c867f030d 0xd8e1d783b1058e 0xe0216cc2d90cf1 0x37c19343658e0a) (w 0x1a3422a849d01bf 0xab4361846908da 0x18d404543898632 0xf7601d83ab840e)) (q (w 0x1f60c2807d064d 0xcda1efc6370111 0x81c19a44018d9e 0x10d2202c319066b) (w 0x121417c44218bfa 0x81c15342f987da 0x10d60bc819287db 0x75a071c0e30621))) (q (q (w 0xf4e0e2817107a6 0x19d222bc4d30785 0xc9c192824306c2 0x11341074243806a) (w 0x7fc1b783ae889b 0x42601a810886df 0xf5a1e6c0350799 0xd41e843d7806a)) (q (w 0xe01a800287a3 0x106a20cc0350831 0xd420b441b806a 0x11ce01a8674882f) (w 0xe3a024c0350091 0xd4102438f806a 0xd601a83c4840b 0x45204fc1c9013d))))) (q (q (q (q (w 0x142208ac0030812 0xcfc15943c5833a 0xf92204c31906ea 0xc20343cd879a) (w 0x9cc1c940fd81fa 0x17dc1e5861c8727 0xf1c1e485f287cb 0xa041cb43e587ca)) (q (w 0xf5c116448586d2 0x99c101821a8923 0x124e15782a484cf 0x81c104820503c9) (w 0x128e06083de83cb 0x4b609681310375 0x1242098c1af0d35 0xd641d841bb83da))) (q (q (w 0xcac0e8832c8957 0x83a0e8c3590466 0x1aaa107c45f0896 0xfe40454233821a) (w 0x112e1d183348657 0x6040e5813d0175 0x18ac33d81710466 0x126c192840b0d1a)) (q (w 0xd0c18c80f5081a 0x4f637c83248177 0x113222fc1f10711 0xd641d7444d87ae) (w 0x106a257c2c70c2a 0x75a25fc1a9035a 0x12bc1c244c58cb6 0x6642d1807302e2)))) (q (q (q (w 0x144a1c2c619038a 0xe161c284cd833a 0xe1426682af0bc5 0xf060f883c0870b) (w 0xa9a01ec3cd0079 0x117c2f143cd841a 0xd2425781d10bfa 0xe5c14586070ba6)) (q (w 0xe142c5816d02de 0xd64099835b025e 0x4ce084811c825f 0x181a0b6c3490711) (w 0x66c2c585a30466 0xbac2f1416f833a 0x184430383750786 0xd641ad812f0732))) (q (q (w 0x1b431885e283a3 0x7442f882df0a66 0x18fc1f9816f0a26 0x76421b843b0c56) (w 0xd641d784ab034e 0x74630a8619038a 0x162c315815f07f5 0x5be0d3819d02de)) (q (w 0x31c2f882df0a65 0x7440b78513019e 0xebc30c81c5078e 0xe6430886150956) (w 0x4be1ac835b025e 0xfb20b7c35f091d 0x43411c41d18c4e 0xac417583048473)))))) (q (q (q (q (q (w 0x1cc2e1428b84e6 0x19bc19a42b18572 0xcd635083bc860b 0x60210fc453043d) (w 0x7dc193435981ea 0xb3423940f781ee 0xd6e01383d6864f 0x10621c2c39f066d)) (q (w 0x2ac0eb40f181e2 0xe261e683d68157 0xef60fa87310529 0xb4a01fc0cd007d) (w 0x12421f9c4150902 0x434141843506a6 0x4c10b81b487f7 0x12d4153808b04ae))) (q (q (w 0xa6414d82410926 0x85e08486b2836b 0x10560d680f9030d 0xe7201fc023007d) (w 0x80c248445386ce 0xb44248445f83e6 0x48a03ac0750596 0x105a008c011002a)) (q (w 0x6b40c3401582a6 0xe9c261412381de 0x7c40f6845f03ca 0x3bc201415380d2) (w 0x7e20f2c0f502e2 0x12041f584490406 0x7e612082d308fe 0x52168c0dd0cd5)))) (q (q (q (w 0xb7c296401582b2 0xb7c29341598bd6 0x6a409943eb8b96 0xf408f4133835a) (w 0xf4420b8015028a 0x24084811d0012 0xa6c120814a828b 0xbec0df414b8532)) (q (w 0x63c0d184c28807 0x17bc16f8530831f 0x7b4104845e8347 0xb4616f82d08893) (w 0x4820bec17d0985 0x7e4153445f8056 0x8cc1dd833a88ff 0xee409b43bb821a))) (q (q (w 0x4de0c98191021a 0x872169c2bd05a5 0xcea017c209005e 0x19c03a421d821a) (w 0x1bdc1dc84c280cf 0x4c08f407582f2 0x5e621a83d7002e 0x79a09ac12f0269)) (q (w 0x4bc0dc41e7825e 0x6c609781b08373 0x2a003c12f000d 0x4bc006400b825e) (w 0x4be097824c801b 0xf408d87290029 0x63a00ac00907a2 0x4ec07f403d82ee))))) (q (q (q (q (w 0x1c007411b823a 0x4ee0068462801f 0x9fc13b812f000e 0x3c600180f0825f) (w 0x5de13f8277037d 0x63e14383730735 0x93612b82530435 0x3e006800b001d)) (q (w 0xc6a129c4bd0719 0xc9218dc007001a 0x1cc29e433b8632 0xd6c15343b989f2) (w 0x8b40e186e90dee 0x2c09d42f985f2 0x6b420c413b800e 0x1cc2cd435b8352))) (q (q (w 0x82415344638a16 0x12ae14483148903 0x12be28a80730b49 0x1b1427b80770a01) (w 0x1674039850c896b 0x5940b381348987 0x5960a781d4826b 0xe740a6c14d0361)) (q (w 0xda414084850762 0xa06143839a82cf 0xc6a266c0170295 0x133e378831b8016) (w 0x3f600b81ad01f9 0xe62269c1f70921 0x6ea1ccc5a50c8e 0x1c41eb41bb83e6)))) (q (q (q (w 0xc641de41f380ca 0x3a1dec49b0cb2 0xc4a26ac2fb05fa 0x51c0eb44e584f6) (w 0x13a61be838c828f 0xe0227dc2fb048d 0xfb21c0c3ed0caa 0x167c2ad86490caa)) (q (w 0x1b428c4503842a 0x1b428545138a72 0x1b427c451d8a56 0x9041f9451b8a36) (w 0xc1c16786cc8a4b 0xa6c36e8630859f 0x14ae1bb82a6860f 0x1392299c1f507e5))) (q (q (w 0x31c37044e585fa 0xbac03d82a48a7f 0xfdc35781b480f7 0x153e21584310cb2) (w 0xaa22a9c3670659 0xe2411645578402 0x74422745598c42 0xc3a0e8c2070436)) (q (w 0x8c4124831706e2 0x8be0ff83af045e 0x1a9a1b8c4410981 0x1a622aec28b0c9e) (w 0x81c202821b06e6 0x1136013844c880b 0xa9a2b0c42b0321 0x1abc044808b007e))))))))) (q (q (q (q (q (q (q (q (w 0x11dc319403f87ee 0xdf408a408987da 0x22c24083bf0066 0x11a41fc86270c7e) (w 0xcac23e411588e2 0x1b406383068657 0x6541d0811486fb 0x10cc0e286f70322)) (q (w 0x1d41eb411588e2 0xfbc106822d0c56 0x19a437082bd05ea 0x1d606383df0c62) (w 0xb2c315862705f1 0x19a437083ef0416 0xb2e063863107be 0x11ea12cc2590c61))) (q (q (w 0xefa17cc20d0226 0x18fc23bc1910742 0x9d61f482748903 0xf5c01f84310ded) (w 0x156631385588ac7 0xe24106811306ed 0x7d4122844486ef 0xde40888336848b)) (q (w 0x156c38383ec866f 0xa521bcc5970b3e 0xdc40ed43898d0a 0x3340b183950acf) (w 0xe56132828909ce 0x99a1bbc31906ed 0xa5212dc25b089e 0x45414d40ad815a)))) (q (q (q (w 0x10c40ca4267855e 0x16fc01f8563004e 0x8b41f983e7018e 0xabc0fa81f70526) (w 0x9e0138194807f 0x69610181a50499 0xa6a101c0cd0c71 0x88404640138026)) (q (w 0x8f40e8859e8443 0x2415e81a507e6 0x664280806d0dea 0x8f614981170cbe) (w 0x7fa126c6430b51 0x165c187828704fe 0x1bd412682e3047a 0x166c2d381170cbe))) (q (q (w 0x91211ec2c70332 0x10cc1f981910746 0x93423882bd034a 0x16740f8870f06fa) (w 0xc6401f8444834b 0xd7432182f505e6 0x6941d785a90b3e 0x1bd400482c7047a)) (q (w 0x167408b865f0a02 0x77a0d2c1990b4e 0x1914321853d05c6 0x1bd425a82df0b52) (w 0x18cc08a8596847b 0x16941d082890b52 0xb7c33081910626 0x148c27384330c7e))))) (q (q (q (q (w 0x334171847108d2 0x193414c80bd018e 0x169c0d2823d0dc2 0x197c28086f50012) (w 0x4560cc859b022e 0x4540d2c1c50b51 0x77c29e41158332 0x197c25a86f50c8a)) (q (w 0x166c17185a9022e 0x1bd41268199058e 0x8f60cc81170cbe 0x6441d0808904cd) (w 0x139c33085a50a9e 0xb1c18e80bd019a 0x166c32f85010dea 0x140437a830705c6))) (q (q (w 0x1bdc22440898cbe 0xfcc2a780c70b7e 0xc7417a808903da 0xaf432f85010dea) (w 0x45411e824d0b52 0x45c004865f0dea 0xe5418740898332 0xebc17185a506ba)) (q (w 0x165c2d486430356 0x4542d382c70112 0x45c32f85010dea 0x6640d281990b36) (w 0x189c2ad82a68113 0xb7c0ef411588d2 0x148c362853e83bf 0x14f417185a703be)))) (q (q (q (w 0x1bd42d486450c86 0x166c08b865f0a02 0x6640d280890332 0x22403d85a88113) (w 0x45c32f81990dea 0x12a426e86fc8113 0xdfc15084790d5e 0xe220d2c20b05ea)) (q (w 0x7c418c840506ba 0x11b422a84690d1a 0xbcc01f41ed8d86 0x31c1be83df0dc2) (w 0x8f60fa82ca807f 0x139a122c1990b4d 0xdc132839b02d6 0x140c1bc81d106e6))) (q (q (w 0x165c28086f50b3e 0x139a0e8c59d0d92 0xedc1cc816b0406 0x642101c38706e6) (w 0x11e421984a90896 0x167c126c3ed08fa 0x165c0e8831d0406 0x45c32f85010dea)) (q (w 0x63c15141d1838a 0x2c417181350402 0x1641d7830f0366 0xfa0c7c28705be) (w 0xc640c785230d8a 0x14042aa85930b3a 0x167c0d282150602 0x22432f86f503a2)))))) (q (q (q (q (q (w 0x66412281c5022e 0x154c092837a807f 0x9140e8803f06ce 0x6642d480890332) (w 0x166c1e485a8807f 0xfe0cc8089007e 0x4962d283c70b51 0x3e16a82db001d)) (q (w 0x2240cc803f0249 0xbd4011820e807f 0x11d40458493054e 0x71c0a3402387e2) (w 0x61c20a80fb071e 0x10e426b8471084e 0x13a2044c29b0b86 0x5f4234412582aa))) (q (q (w 0xa8a0a3c29b0d0e 0x145a0bec2f50416 0x11bc0da418f833a 0x1074212862707ee) (w 0x15320e3c24f036b 0x95c22641d18afa 0x80e15382a50326 0x11ca122c67f0261)) (q (w 0x6f40e0867b082a 0x9fe219863a84cf 0x6d212ec39f04b9 0x1cc127825103e2) (w 0x1b0423842a382e2 0xac10082248597 0xa9c14681eb088e 0xc74279829b0116)))) (q (q (q (w 0x33432c83f70d5e 0x18bc21584310a9e 0x170430f81c50c76 0xfc0ce851700e6) (w 0x190435884d0844b 0x71e03981c686f3 0xc1c23881d304fd 0x1cc0f882a30536)) (q (w 0xb8c25584f284ff 0x18bc32180bd019a 0x18ba1bdc3c7038a 0x187a060c0c10386) (w 0x904169437b86f6 0x1b8418383df0906 0x18ec0e081d30836 0x6bc0d681a90a9e))) (q (q (w 0xdec2eb82a304fe 0x63c03985c10c36 0x89601f8301044a 0x7d412b82e504cd) (w 0x19a41ef862f07e2 0x1cc2e080b3060e 0x17d40c780cf007e 0x7041934267844a)) (q (w 0x95c17281ad0352 0xf7c0e3862f0dc2 0x1cc06782670cd2 0x8942fa85c1031e) (w 0x82c24841c7807e 0xabc0c7420b841a 0xdd412641c7838e 0x3e41214225838a))))) (q (q (q (q (w 0x116c1d483370832 0xb2424d845d0952 0x5f423a8479059a 0x5c417582a50c9a) (w 0xa6a0bec3750632 0x19640c2814b002e 0x1ac415242438cf6 0x99e17684d1049b)) (q (w 0x190a151c3e103ad 0x14cc14c42d3838a 0x19ec32c81310536 0xc9e0fa84d285db) (w 0xa64153801703f1 0x1abc09881850536 0x10ac218867b0cb2 0x135a00bc1710322))) (q (q (w 0x694185822d01ca 0x1aec15240e58632 0x7e613583088323 0xe8c1d081470111) (w 0x492044c175064e 0xf44116841706be 0x6a4213814907ae 0xa6c1288471035a)) (q (w 0x149414c4125864e 0x3f436a41478536 0x49207ec0730306 0x22604482ed0972) (w 0xbcc0e282ed0ac1 0x1b7a092c17105ea 0xb4a176c113041a 0xef426b42d3878e)))) (q (q (q (w 0x5a072c30b01ca 0xc2a00bc2f3038a 0x4c20e4c1c9078e 0xbdc251430981ce) (w 0x170c2668186864f 0xeba1afc67b0cb2 0x109c127437b86da 0x124c0c881d308fa)) (q (w 0x74e0b8807307be 0x31c098841f0165 0x6b412740b382e2 0x6f40e0867b0836) (w 0x18bc37083f104da 0x70606785b105d2 0x143a00bc125002d 0x77c27c4125833a))) (q (q (w 0x5ec0ce846309ee 0xfc03b8073038e 0xdfe17b82eb05c6 0x86c14a826f07e5) (w 0x642137c469089e 0xe3e01f8171038a 0x974150437f86fe 0x9761ba8207066a)) (q (w 0x241bf8017007d 0xc2427b4335871e 0xc3c27c80d7058e 0xa1c17182f70962) (w 0x154c0fe81e88613 0x6c11181270252 0xcd200dc2870a0a 0x126c056412780f6))))))) (q (q (q (q (q (q (w 0x67428c40ad8cb2 0x7f603b85388253 0x77a094c1270251 0x2cc29c81d305c6) (w 0x702059c0c10a9a 0x7060e980730012 0x2ce0e080b30bed 0x71c01f81270252)) (q (w 0xc640f880ac824f 0xb1c080847c815b 0x406039864d054a 0x4aa094c0bd01a9) (w 0x61420e81c18d1a 0x2ee0b880f50176 0xa820e3c0f303c9 0x18ac313868d0776))) (q (q (w 0x3d40f8868283cb 0xa942218298866b 0x1074212862708de 0xe3e340829886ff) (w 0xe5621981c50465 0x109400a846f0025 0x71c0c2811d023e 0x10ac20682330396)) (q (w 0x4340b880090486 0x2a423f40138176 0x1abc0c182990536 0xbcc33d865907aa) (w 0x10d4178842b0862 0x702000c1710002 0xc9425084990826 0x560b8831901ea)))) (q (q (q (w 0x18ac01e41c186ba 0x115425480de807b 0xc6423a84790936 0x166c2ce86c90d4e) (w 0x37e10382150af2 0x1a1a0e3c1cf0c89 0xe6619a83258746 0x11bc01181f50535)) (q (w 0x8e36584250cf6 0x153c33d80f50d95 0x1cc31d83a98856 0x3d419a8022876f) (w 0x22a011c17100e6 0x11f436583f90232 0x5c415281b505e2 0xcac152433580e6))) (q (q (w 0x22c09b83ee8657 0x1b2c07781190836 0x6d40e581cd0326 0x1cc0b883b70a9e) (w 0x3d40f883988233 0x46608c8334826f 0x8e03980bb0045 0xe0205dc2d50635)) (q (w 0xf742cb41b5821a 0xbcc01141cd8b3e 0xc42011c1190202 0x1bc426a80d5001e) (w 0xbdc0e781908203 0x109c24e8496866b 0x64a1c0c47108da 0xe6603981710752))))) (q (q (q (q (w 0x11e17d80470281 0x39e03c80e70291 0xcd20a0c10b05e1 0xc94073414982e2) (w 0x60a073c07903ee 0xc962f9817106fe 0x90c0c180a900bd 0x19640b880770532)) (q (w 0x1044254812a80bf 0x2a60b880f5085e 0x10d2074c1fb01d1 0x60c009841d0c56) (w 0x4e086817105da 0x126c14c868b092d 0xe620fdc67b0cb2 0xa1c229437f821a))) (q (q (w 0x1c00584608733 0xd3409b4007801a 0x360b5839c8017 0x2c20b5c3690739) (w 0x7041d8439d8402 0x706301860d0686 0x16a200ac3430029 0x2a411941c18382)) (q (w 0x143c1ddc1c50753 0x3d40b8838e87a3 0x17341dd85ce87ab 0x17b402c852e87af) (w 0xf5403b801507c3 0xec41d9835d058e 0xf9e32b823287ab 0x5640b881c50262)))) (q (q (q (w 0x1ec1d983d50bf2 0x25405243d58382 0xe2413081eb0962 0xd7405882c7001e) (w 0xa1c0cf83b10766 0xd0c18c807b0b36 0xf542cb859d0b3e 0xd0c19d40958382)) (q (w 0xd8c211835d093a 0xe5a0e0c0f5030e 0x2a40c9433b8706 0x180c0c9c171021a) (w 0x64c2e743898c1a 0x14bc16386b687ab 0x364168846f0cd6 0x6042a383d1084a))) (q (q (w 0x5c40e28149076e 0x3d400486050bda 0x19ec02f43b78776 0xb4421584310a5a) (w 0x71428682ed0466 0x17ec2f5837f02e2 0xf5c03d83b70bf2 0x2540d380090712)) (q (w 0x19ac06a800e80bf 0x9341e7409581b2 0x25429e824d85ee 0x16a403d859b033e) (w 0x17c2cb859f021a 0xd9c075871280bf 0x10d40de803481d7 0x3cc21982330082)))))) (q (q (q (q (q (w 0xa641c7847101de 0x17a01ac10d02e2 0x1ec2c8405f81d6 0x35437880ba81df) (w 0x52429d80d90cd6 0x2ee2bc8591033e 0x15fc05d80ef0b05 0x11bc134405f80be)) (q (w 0x2b4103849f08a2 0x183430b856f0782 0x2ee00482150c06 0x2ea077c00b0c05) (w 0x1ec0778603069a 0x16a406f859e8177 0x6d42cf40df8602 0xd3406f40ef8b3a))) (q (q (w 0x2ee02f80bb0b3a 0x17b206fc0c70595 0x7b2079c1c50752 0x1dc1d983e1058e) (w 0x183209bc34d026e 0x10ac19481bd8326 0x7c409b81a7098e 0x4de02f80bb069a)) (q (w 0x4c415081590995 0x794218841d0d5e 0x17e41a482070466 0x524286854501b2) (w 0x5c43018119038a 0x2409b85fb0bd6 0x17c07780bb00be 0x1a9c2c840bb81d6)))) (q (q (q (w 0xd0410380ad08ea 0xb8c18a40ef8b0e 0x86c15080d904ca 0xde422884750a76) (w 0x161c1a08207015a 0x9fc27f80ef0b06 0x16242bc81f102e2 0x3ac2c240ad8af6)) (q (w 0x17e02f80bb015a 0x18342e28617042d 0x3d40c381a90c3a 0x11c421381230826) (w 0xd0c30440ad8532 0x5d405680e70696 0x3ca056c0f5071e 0xc2a05dc1bd00f6))) (q (q (w 0x714077c39509be 0x17e41e5860305d6 0x17c05d85ff0bd6 0x46625c838c8177) (w 0x182209bc4390581 0x64c29741bd8776 0x69c0e041ed8a5a 0x180c30680590383)) (q (w 0x18142dc8022842f 0x7ec1ae81188047 0xdd40e0834b076a 0x143a08cc3c702be) (w 0x46401181c1845e 0x8e10b82df037a 0x35437882fb0841 0x15120fdc0d703be))))) (q (q (q (q (w 0x7ee2e681fb0292 0x2ec02f82170046 0x1acc086860c8047 0x69c0c384230822) (w 0x2b4163861d0766 0x14ba056c60301ea 0x61c37981af0212 0x12741a883610d66)) (q (w 0x5d40b98413084e 0x39c238846d0702 0xd2c07a8299071e 0xc5c14484ee81cf) (w 0x6bc34480bd0192 0xb1c08c852f0b9e 0x3260de83c701ce 0x4c0d780c703b9))) (q (q (w 0x57c1e38347035e 0x17ec2ff85f90a5a 0x17c01180ad0192 0x8bc28c40138176) (w 0x1cc02f802385be 0x702056c0bb0026 0x188c24340c985be 0xf1c1ba873301cf)) (q (w 0x3d40de815f0696 0xb7c05680c903f6 0x2ec009807300be 0x4e009807703da) (w 0x161c19f817d0b21 0x16342c2857b0b12 0x38c17d831a815b 0xb7c06b81df0de2)))) (q (q (q (w 0x2ec0a4853a8177 0xc3a08cc5910213 0x2220b9c27705fa 0x10741d3862b0dee) (w 0xbb4098807f034a 0x16441e38171038a 0xcfc08c8521035e 0x2b42c185870632)) (q (w 0x16342bd85890afe 0x714072407f8b0a 0x16241e585910cc6 0x161419f81710af6) (w 0x1bc40ff40898b1a 0x2242c180dd05be 0x161c0b882ed040a 0x1cc03b84ff0a42))) (q (q (w 0x4c2bf857b00fe 0xf8c14d401380be 0x107203fc1f70e6a 0x2841b140898662) (w 0x2861bd836d0496 0xcba044c0890305 0x108c0f584110d3e 0xecc0d3818304a2)) (q (w 0xd40868171058e 0xc743068617068e 0x17c30e800902be 0x1bac23240ad8026) (w 0x34c04b804b0086 0x1b7c07484648097 0x12c04080910106 0x4340b882670a9a)))))))) (q (q (q (q (q (q (q (w 0x176428c85390c1a 0xdb417083ae8097 0x1cc031804a8103 0xb8c178404b80ee) (w 0x3743068311021a 0x146429c817105be 0x1cc009804b0bee 0x12e2c880ad00ee)) (q (w 0x10aa041c0cf07bd 0x8cc0a080010486 0x18240b881c5021a 0xd2000c0090c1e) (w 0xecc1f082c70346 0x4da01ac1a7035e 0x5c40a0409786be 0x25c0ba8088815b))) (q (q (w 0x40af83c7015a 0xc7403d8009006a 0xc9406c85488003 0xf1c1e940898be6) (w 0xbdc044815f012f 0xc740cf80350002 0x4c025800900f6 0x11c18d400180be)) (q (w 0x52429d80d901aa 0x15fc2c1819f0142 0x12c009807b0002 0xc4417d833c8003) (w 0x374040854902e6 0x17cc29a814905be 0x68c2148144806b 0xecc1a382ed0466)))) (q (q (q (w 0x5fc0d681a907c2 0x7141e98171034e 0x67c01a815f078e 0x1cc034807900ee) (w 0x424290403580f6 0x1ec03b80350b06 0x7141718456806b 0xd1c1ba831104ca)) (q (w 0x57c1e380dd062e 0x141c29383eb0b9e 0xd42bf85d50b96 0x4039807700f6) (w 0x6025801300be 0xe41c6823f0425 0x3dc078811c8027 0x16a201ac3cd066e))) (q (q (w 0xe8c02b404b8002 0xf0c040c2b309be 0xd1c1e381c5021a 0x402044c5790b3e) (w 0xbdc29e819f01b2 0x1ec2b2859b0112 0x17c2d285970096 0x43436f40018002)) (q (w 0x1644306820702e2 0x22606e83168097 0x117a050c1b90765 0x6ec13740d38826) (w 0x12f4091801281cb 0x57c238846d084e 0xd3c11285ec8027 0x3a6025807b0be6))))) (q (q (q (q (w 0x5c40e284c50261 0x4c0a340f1878e 0x1452009c2f505e6 0x1812084c60907ba) (w 0xd4c1aa868f060a 0x27604e81468233 0x2740f181e10ce5 0xec0e982f505e6)) (q (w 0xf1c08c80a70602 0x97204ec34f02be 0x2428783750026 0x57c1e38119013a) (w 0x29c0058109069e 0x15c23e400b8602 0x182438e8171021a 0xc4417182d30027))) (q (q (w 0x2e16f800b01ba 0x5c40f2841d0261 0x182429a8349040e 0x14bc0b8813080af) (w 0x6bc0e284c4813b 0x89404ec52f013a 0x15c1a7815f078e 0x2e02580e90016)) (q (w 0x196414a817102a5 0x157424584890412 0x1a9a02bc0090516 0x814104802f0c52) (w 0xb34164825b045a 0x4a017c0570526 0xba02bc5f305d6 0xd3c0af81190012)))) (q (q (q (w 0x79417680e4805f 0x97417a82f302e2 0xbc2f680a7840e 0x15c1a7815f0232) (w 0x1a403b804b07ca 0x12da017c00b0012 0xc4c132803903ca 0xb8c17b83b901ae)) (q (w 0xb7c103837504ba 0x12d4287834f078e 0x132a02bc073095e 0x14d400982df01ba) (w 0xd6c39982a28027 0xc05081c50286 0xb8c12e80ad0ad2 0x374044831104ca))) (q (q (w 0x24034807905be 0xd3c1e3815f0232 0x1e4053852e80f3 0xd3c0af83c70232) (w 0xbc18080570026 0x2c03b80690012 0xd14112400b8096 0x12c005858d0b0e)) (q (w 0x4e346821c8017 0x732017c039096e 0x2c2d4404b842a 0x135202bc00100be) (w 0x36418b831505b6 0x1e4132802e80f3 0x99410f8038805f 0x12d406d82df0626)))))) (q (q (q (q (q (w 0x140402d804b09ce 0xb8c17b853d005e 0x15942cf855b04ba 0x15c1e3807b0b36) (w 0x16942bc834f02be 0x17c00082150016 0xe60bf81328017 0x5c40e284c50305)) (q (w 0x15e15783de8097 0x112202dc1e3041d 0xaac167405f83c6 0x29e0f1820a8143) (w 0xc1a03dc2ab00f5 0xad41d540ad855e 0x39e19f80e681cb 0xe2074c0f50255))) (q (q (w 0x14c1fd40118022 0x14e00482028073 0x5b2017c347005d 0x66c283410983e2) (w 0x22e01d808a8233 0x13fa091c19b0a31 0x7dc01c412b8336 0xef4315868d041a)) (q (w 0xfc41f78669015a 0x20c2d880cf05ca 0x80411140398686 0x31c1be866903d6) (w 0x187414386930a72 0x2f41718056815b 0xb640bb8317061e 0x8f41be413385be)))) (q (q (q (w 0x57c03f81330a72 0x185c01c85f7015a 0x180c09183430bb2 0x1b8416381aa8073) (w 0x5341d8407f819e 0x17dc1cc8287072e 0x15dc30e836700fe 0x154018855880ff)) (q (w 0x104424a84350242 0xfbc1fa83f90c56 0x20c06785b105ca 0x43430b85f707ca) (w 0x2b60af8347070e 0x10d409080310295 0x83432c862b0822 0x19a41f883ef07ea))) (q (q (w 0x4cc29c80c70c62 0x1fc1a3815f015a 0xe418e85d9021a 0xec07240318246) (w 0xc441b684028073 0x48a03fc3af01c6 0x18342c880310072 0x10d401a40318012)) (q (w 0x189c346803d093a 0x11a423684330826 0xd618c810d08e2 0x87201ec3650e01) (w 0xc400540ad8952 0x10f41ae82528063 0x9c02d4123865a 0x7d41f782f30c56))))) (q (q (q (q (w 0xdf4318805704ae 0x9e0e280c70b7e 0x1d415282bd07e5 0xef4357829901ee) (w 0x10ac21886590936 0xc641a18195034a 0x17b42f785eb021a 0x14ba03ac07b038a)) (q (w 0x9e30285f9004e 0xa9405e82e30961 0x10c41fb86af0c62 0x1a4c013810d032a) (w 0xb8c32140f7838a 0x151c30481df078e 0x2f42654133838a 0xfdc3578631054a))) (q (q (w 0x4cc08681950862 0x4ce19381c505be 0x31c17184ab09c5 0x18c415280bd019a) (w 0x65421883f70d5e 0x4cc0138137821a 0x9e0e2807501ee 0x17bc086854f0329)) (q (w 0xc7403d81c50bda 0x57c1e3825880eb 0x7142978609018e 0x1d43498303026e) (w 0x9e0e28009004e 0xb6410884e5000d 0x9f4003407581ae 0x13ac17183130492)))) (q (q (q (w 0x17541e3825f0c86 0xb6406b83b500ea 0x71429383eb036e 0x1ec2e583270a82) (w 0x42c120805a800f 0x6541be86e1021a 0x95c1f782f30c56 0x31c2df863100ae)) (q (w 0x71401385d1000e 0x66c03d850a800f 0xb5418740278d26 0x1b6c111405785f6) (w 0x11ec21582010cb2 0x2842858287032a 0x14341a1802709ee 0x66c287810d038a))) (q (q (w 0xc0c0058031000e 0x5e40b040278016 0xa6414d84330826 0xbe401a84ad0e12) (w 0x43c1ba8409034a 0xc641a1815f078e 0x14442868515021a 0xd60cd81c50a1e)) (q (w 0x16e1ba80810615 0xecc1ae82c708d5 0x48c0eb40758762 0x1d4040c1a70312) (w 0xd1c0af83c706ea 0x7140cd850f0a2a 0x240038027006a 0x1c08c800b0062))))))) (q (q (q (q (q (q (w 0xff2003c00b0062 0x16fc0b383030402 0xa1c05d8521018e 0x9e2a8807b0b06) (w 0x18c41f7862b0901 0x161c2908375018e 0x190c2c182e303be 0x16341e381c500f6)) (q (w 0x4ac193853b004e 0xc400580070afe 0x9e06f8700800f 0xa9c14d860500bd) (w 0x196431586270dee 0xcac1f883ef05e6 0xec0e2808b0072 0xe608684ba806b))) (q (q (w 0x143c286810d0079 0xf618180350336 0x66c28a80390a1d 0x4aa01ac035007a) (w 0xe601a82eb0106 0x19a406386930a41 0xe42c18587040e 0x1c01a812b006a)) (q (w 0x16a2003c00b0062 0x1464018c6170166 0xe6003819d006b 0x10cc1ab83550749) (w 0x5c40e9863b002e 0x5e03d8009038a 0x19a41f7833308b1 0x167c08080bd0c62)))) (q (q (q (w 0x16842cb853d007e 0x1ec19380170b36 0x5c40c8403d838a 0x2f425584e080bf) (w 0x6bc02586b902c6 0x77c28a84f7078e 0x13e402f82e30612 0x7140ce85070a16)) (q (w 0xf403d8171066a 0x140202fc0070072 0xe401e805f033a 0xf60038199000e) (w 0xde0668037011d 0xa6a006c28d0019 0x4542cf80e50432 0x85400b85a1007e))) (q (q (w 0x10cc1948500802f 0x5c3808471033a 0x6ac163863c80bf 0x69c0c1842508de) (w 0x143428a81710e26 0x17c09283450a02 0x5c0ce8511024e 0x664003803d0072)) (q (w 0x64c2d44007800e 0x74200bc60d0b22 0x37402c807f034e 0xb540df403985be) (w 0x36403f80d50de2 0xe429c82270a9a 0x180c075861d02be 0x14642c885a90bb2))))) (q (q (q (q (w 0xabc15685f7002e 0x3ca00bc0070556 0xbdc0e440398556 0xecc0f580a2807b) (w 0x6140d380ed065e 0x10ac33d86590306 0x5c42f6805f8466 0x166c01c85eb038a)) (q (w 0x13ea01cc2ab0b06 0x35c0ef80e30de2 0xf4427f407585be 0x322041c2af0dea) (w 0x18ac194408b85a2 0x5c40c2808f883a 0x28e2c380a181ea 0x15c059c0d5099d))) (q (q (w 0x6bc2be853b01b2 0x32616882870cce 0x15f435c81290a75 0xf1c333831b035e) (w 0x163416f82d505b6 0x5c41dd80c9045e 0x28e18e80a3038a 0x12a41cb839d0671)) (q (w 0x1ba4385842f06e6 0x254143853d05ee 0x1e429e4095838a 0xf1c02d827705ee) (w 0x25411785a5001e 0xd0c0e2810d0632 0xc7405185790b3e 0x1c00b80390106)))) (q (q (q (w 0x1e616a822e801f 0xf2041c0d90165 0x165a01ec63b085a 0xab4007857f0142) (w 0x162007c007002e 0x27402580a1834e 0x3ac30483c702be 0x60a04ec5870bf2)) (q (w 0x6bc0e2817107ce 0x28e16880eb0a5a 0x57c0ac81af0095 0x12e2ff822f078e) (w 0x12c0e2817100bd 0x12e0cf809d0146 0x69c0d780590a41 0x2f4023808280bf))) (q (q (w 0x17c2be86b90a76 0x16340e28171078e 0x67c155804b0192 0x1c00b8039001e) (w 0xa7c017853c8097 0xf1c1a3805b05ee 0x43407585650b4a 0x15e42cf859d038a)) (q (w 0xe4007819f0096 0x2b2007c007002e 0x284293402f853e 0x10ac33d81310306) (w 0x5c40e285cf0466 0xe4007857f0b2e 0x3e00382ad002e 0x5c4346841101d1)))))) (q (q (w 0x29200bc41d0846 0x48414e802b03d6 0xe6c2098659029e 0xce413184ad094a) (w 0xb1c16a8201048e 0xc741d883b30162 0xe614383430632 0xe5a025c42b0329)) (q (w 0x91c0b98383075a 0xe6a02fc28700ae 0x18ac1b9843702ca 0xbdc37480bf0e16) (w 0x69c0d8805f09f2 0x13f414381670072 0x7141a18319021a 0x73)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9334863241594842832968),(1,1823994134176776196),(3,139094127206420),(4,67),(5,1139509673046245463),(6,1085497267669246097),(7,1139509673046237204),(8,402911936814960925253344788205450859552786),(9,15237506058024617820201),(10,486445391383273513),(11,1391668916484743209),(13,9335137992515778035881),(14,108313439240333),(15,125359158239381),(17,76473413554725096520663064),(18,8412530502476195242009),(19,30528623901005076936949768),(23,1052282282689999326292541628457),(24,9334863218505098649625),(26,9334863232801299955799),(27,10330573038178409807889),(28,189339092470815589072204144802302308433330101945565204),(30,38387564200843729191739423),(31,761166618121920564),(32,170431214927919),(35,1139534415481012383),(36,51509735027119074660946957828498800644),(37,27917795366),(39,2596462899286431431994423353262112),(40,13826056326),(41,6937351638104083639743167588352004),(42,106390195001530327132381216),(43,1139534415481405599),(44,139103321948317),(45,316951037621262706501235490854),(46,10330573020586693566471),(47,42041723984547124844818933540193501208),(51,32039965665502439871258630),(58,76472860030769411411607576),(60,9335133490567028891801),(61,8523620439),(62,257522057164172478927826354196),(63,76473007712841927450943614),(64,4645139795279698613839910226346032),(68,1013430876397346969),(69,626466576952060595978246078488),(71,20737679413),(74,189339092504299377300862450918426007346019713761574950),(75,572019279109988400),(77,576494841190826016),(79,11806492737749431607321),(82,1085491218744901768),(83,262474421489161483201370275844),(84,1400676115739484201),(85,96718788214902771012575253),(88,1067478469972664518),(91,8892362091551219982469),(92,1288081172555055121),(93,76472860030774359348191272),(96,48382068645913),(98,131405599809732),(101,170432825565215),(104,1013431976714281113),(105,15975497418159247663142),(106,1013423729102028959),(113,123709823770784),(115,316946806270231605255845838884),(116,108209781791927237704302633),(117,1139543212245287080),(119,316951037621258197951658237993),(120,4685981934469024972829),(126,51177306249535300926825159649875083270),(127,10773348927599370608644),(128,76472860030780956485083188),(129,16040648878),(130,1026915284316102788),(131,15237906878391454023718),(132,3800484193329905999913),(135,13208440776058035019817),(141,49187358577548517910310562427864137732),(146,11342233624),(147,761166618121928791),(148,1013423729102020641),(150,103915929854108),(151,1135030815786934473),(152,169328347856925),(154,1085469776657326242),(157,138553096519884),(158,267426484283635801780595769380),(159,13208377720165357969481),(163,6896281737547436925804364555321364),(164,572005537026580511),(168,14966907014),(171,1441222258025955360),(176,15053034108739421585474),(179,9335137981520661618850),(180,1139543210835943569),(181,1139543210836205744),(183,174243349318581647217507659110908426584096),(185,1013430876330598559),(199,16912818200),(203,170432557203494),(210,38387232159450953853558846),(213,139104396026076),(216,1139514621721690274),(218,3800484191130882744361),(223,119860593524862),(227,576530577198080031),(228,14093884491596093440031),(243,1013424278723928224),(244,125358017388676),(249,1842008533156143110),(252,555399311443214344427040748572495107866656),(254,85770363117589),(264,1139543210634682525),(270,13208364209916567142441),(272,257518127491198470972730712072),(278,15053020595190753755202),(281,1396172513494868009),(282,932334193106534532),(284,4685981958110806876201),(285,1026929028479910053),(290,187470289715229),(291,981897982155882520),(294,572005537026457631),(295,169328817643545),(298,38689205319407381657608224),(309,123314603042287727034376258),(310,15053020599040051101762),(314,11474370266987869544486),(320,1085498367181136048),(321,1612349146651205673),(344,1878041181351747609),(364,139102919237789),(380,3837386686477556498439),(385,139104396026037),(400,2941249),(404,20804788277),(413,1085497266528706735),(414,1080983771162443888),(428,11363649245956354228265),(439,1139542661885690029),(440,3023169),(443,67958890910148780492683638912401334276),(450,13208422760010325221414),(457,911162558709727164257830248496),(460,9335137994716411928752),(468,463926291117547561),(476,810734804546076693),(477,572013784303312937),(478,15385052988466640126029),(482,11342102552),(489,576530575318753328),(490,900775455643574313),(492,14093889002892771704891),(493,1878051628054192153),(498,16107962497),(500,2941239),(507,3514649),(508,3547417),(510,1026935077941616838),(511,3514655),(512,108210298332288151586324518),(519,13245338775502938030142),(520,3481897),(521,3547433),(528,1026940575633997924),(531,3547445),(537,3547447),(544,3547457),(561,1008905282778824725),(563,15532901661179784798246),(567,3514709),(569,262470492037476332793191841836),(571,14094708658575850192958),(573,31435871735624143372533798),(578,1139543212849471689),(582,24092590118),(583,21269940112270350741253668589885849632),(589,3416421),(595,3449191),(596,3481959),(599,1080962876816883733),(600,1085491220154228896),(601,1400653572999610400),(602,98966516727829),(607,1842030525804879918),(609,1026919681288339477),(612,138548934582325),(616,20804157471),(626,8892344074404334141599),(632,131951059410985),(649,85772108546069),(653,711654513232298005),(654,1008892088639291413),(661,31435871780660690542968870),(679,770030744659471498002689105940),(681,139104396026020),(683,188029843783767),(690,1080962875139153972),(691,1661898635405033504),(702,32988905857044),(714,12987016787981905764377),(726,812122821762973238486863740936),(787,3383639),(789,3383607),(793,14093884496544566927422),(797,20804255797),(799,3383679),(803,1067452075250319412),(805,98966314582056),(812,3416405),(814,1391646373744869408),(821,1085491220020011168),(824,4722938467513333497888),(829,3416373),(831,2793781),(833,3246933230887956152340),(838,3383655),(840,1139534415682732237),(841,139103321890973),(843,170432825540646),(855,3514711),(858,170432825565222),(860,38687913894178391631069204),(869,169328347742233),(872,900805692213108757),(875,12138353934861957496840),(879,396364600662442022),(881,572005534744707097),(884,20804059167),(886,16912728159),(887,170979964411974),(888,1139534414541824160),(890,98966247776308),(891,20804255763),(896,1531279404549349396),(897,10920940922624901677064),(900,2596428236965737314760591606677542),(901,314470019275912684102266372134),(902,2924825),(905,139104396026044),(906,1080943083862237225),(907,31435871735624143573860390),(908,1135039057156775977),(909,1080943082251624489),(919,13134568226422474448964),(924,119860593524822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x20e086848d021d 0xe427b409d838a 0x146404e85150d26 0x142c15685070a1e) (w 0x87201cc2af0556 0x16c14f819507d2 0x14541e3834706ea 0x146428681c50606)) (q (w 0xabc287810d0072 0x1c15784ff000e 0x4c21b4039801e 0x66c01c4013853e) (w 0x2f40ea400f801e 0x10e414084b1029e 0x91c33d826304c2 0xb5416d81af0262))) (q (q (w 0x5c402c83b309ee 0x91c1d681728073 0x4b40818485072e 0x15f427c807500ae) (w 0xa1c00d8039034e 0x13e201cc519038a 0x91c2be86b90252 0x13dc16a82db035e)) (q (w 0x2860b880590766 0x2840d3808f0305 0x71401c8515078e 0x141c28581710a32) (w 0xaac15782ad0dea 0xf2003c00f000e 0x6740034039838a 0x1e0078199001e)))) (q (q (q (w 0x6fa007c3470239 0x1ec29c403d80f6 0x1ec28c408f80da 0x29c17982a48143) (w 0x10ac21883bd0d5e 0x4341a1847b032a 0x17bc2f585ed0147 0x6340ed40ad838a)) (q (w 0x104421f80530242 0xfd41fb862b0c4e 0x8b2029c08d07de 0x2ce136826b02de) (w 0x7cc1bb802d00a5 0x14ac1d186de805b 0x123c209811a80a7 0x9c41668407092a))) (q (q (w 0x834053800300aa 0x4e407f405580a6 0x104421b811d03ae 0xc217862b080e) (w 0x4341a382f9032a 0xaac28540038bda 0x8411540a7855e 0x62c1b581050032)) (q (w 0xf413c87130762 0x6dc031821105b2 0x12240fc4019811e 0xa9412a86270592) (w 0xba417280b28043 0x1c41a5802d0042 0xb60af8065019e 0x11f40f983f900b9))))) (q (q (q (q (w 0x152010c2a50042 0xb94306810d068e 0x18740af802d0042 0xf9403d85910c2e) (w 0x1c406780650032 0x284004817b042a 0x1c4c0564019814e 0x20c2f64021836e)) (q (w 0x7142c185f30bd6 0xb418e8002805b 0x841f285f302be 0x17dc0388065038a) (w 0x64285851d0b06 0x854000817b0012 0x1832000c0a7000e 0x16442ec8603036a))) (q (q (w 0x23c0db871300f6 0xa4c24a85948007 0x9cc046822107f2 0x176430e834f0076) (w 0x33c001807b0b22 0x17b2001c0a70142 0x172c38985eb036a 0x17cc11c85ec8033)) (q (w 0x160c2fb81b70032 0x2c00185cb0a3a 0x600380a70002 0xe000819b0015) (w 0x17b407583bb0bd5 0x4200cc59b0b06 0x10bc20885ed068e 0xf940af832907a6)))) (q (q (q (w 0x166c2c185ef0012 0x1a400c85f30bee 0xaac0cd85f70b36 0x600080070006) (w 0x147a001c0ab03b5 0x141a008c4fd00da 0x1b429040198da2 0x28c297402189fe)) (q (w 0x1b403285310a5a 0xd7409e402d80e2 0xf60c583b101da 0x57401e805f0361) (w 0x91c06a80db09c2 0xf60b3828700ae 0x57c08783210005 0x146c01e8515078e))) (q (q (w 0x19c0848507049a 0xc6408682f9034a 0x143427b850f0686 0x714010802d0a22) (w 0x66c00880090a26 0x400380630d26 0x81c029402d8016 0x21c0ed4053821a)) (q (w 0xd1c20884370242 0x10bc31583c702be 0x43418181950a6a 0x1c5a02ac1c50a5e) (w 0x15202bc10d0692 0x119c0c5405580da 0xdd400180810876 0x14541e3815f068e)))))) (q (q (q (q (q (w 0x18c287810d0606 0x15402ec4f7038a 0x1c34985130042 0x66c016800b0002) (w 0x73c1d4400b8016 0x12d403a850f0772 0x13fc283850d0a02 0x1e417f402d8a32)) (q (w 0xcf404e842080ab 0x1bc404580790046 0xb7c06e80e30cd6 0x17341ea85968047) (w 0x8e15682af0046 0x15fc33580bb00a9 0x37418880e30046 0xabc156802d05be))) (q (q (w 0x149c03b85968047 0x17e0fe85a880ab 0x1962cf80770a5d 0xd0c18c83bb0129) (w 0x1dc2964067821a 0x19c03240698b3a 0xeec2d2406780d2 0x1540328067013a)) (q (w 0x192a02ac069055a 0x154033c52100ee 0x1c016802300be 0x2c15682af0002) (w 0xe5c1b9870a8047 0xc8c28d835d05ee 0x145424d8287007a 0xa440e2809d0096)))) (q (q (q (w 0x43418c80630022 0xab400c850f0686 0x842868519055e 0x401186930336) (w 0x46003800b055e 0x167c304871b012d 0x30c25940198c1a 0x13d42a681c30dd2)) (q (w 0x2d2010c07f0e2a 0xcbc19e801d0586 0x6040eb80ed078e 0x10ac315867b086e) (w 0x760e281710d6a 0x191c1a383c700b5 0xc740e284f1003a 0x434010810d05c6))) (q (q (w 0xa2418880e30032 0x374378836f0112 0xb7c1d78059034e 0x14ec01c858c8033) (w 0x16442c3864b0176 0x67c16f81ab0032 0x7141e380ee8033 0x165c2e785d5003b)) (q (w 0xb8c00c85d90afe 0x6ac0cf80dd0622 0xbc00e401985be 0x14d4217834706ea) (w 0x7608680770d6a 0xf1c001801300b5 0x16942b2834702be 0x4340e2801d0a46))))) (q (q (q (q (w 0x17c075806700ca 0xab40318019096a 0x2c0008011000e 0x13fc02e85188007) (w 0x44001819b0d26 0x4003800b055e 0x118c03d80348003 0xd042cf4003800e)) (q (w 0x2e00085a1007e 0x7a2008c3410a1d 0xa0402880c5000a 0xda409a830f04c2) (w 0xcfc25782870036 0x4e25a82df0986 0x71c29e80d70201 0x4c18e8647078e))) (q (q (w 0x167c02c83af0366 0x155425a82df0062 0x1c03985a1007e 0x130a009c0030002) (w 0x1cc00985970016 0x191c1d7400b800e 0x6625a831d05be 0x2c00c83450b3d)) (q (w 0x168401f80130b2e 0x1c001800100e6 0x14640a483b88017 0x4e28084b500ea) (w 0x49c00980110a0d 0x1c00180010a22 0xd1428740118016 0x4428681ab095e)))) (q (q (q (w 0x144409380130a0e 0x400182df0016 0x6a001c007096a 0x10c425786af0aae) (w 0x146417b84d10072 0x1d409281710772 0xab405386f50a0e 0x1c25a8003055e)) (q (w 0x664000819d0002 0x5c41ac40018002 0xd2415a80528007 0x2e06d8312800f) (w 0x4611580290445 0x104408e80ed0659 0x1cbc38680368027 0xae403681f10682))) (q (q (w 0x13b428485df0bba 0xa3c0d585290b92 0xebc1ae8231046e 0xdc41c8401985aa) (w 0xf1c0b181c503b6 0x179427685df06ea 0xd7413282870bd2 0xb5400c801d875e)) (q (w 0xc3c05e80010033 0xc4406d80d901ae 0x2bc162402185aa 0xa3400c40238622) (w 0x110404f4019817a 0xf1c1ba838b0982 0x17942ef85e9068a 0x69c1ae80230032))))))) (q (q (q (q (q (q (w 0x14242e483b3075e 0xc3c13283110a86 0x66000802105aa 0x7614480bd0039) (w 0xb5418783110032 0x7418840198002 0x7616a8001061e 0xd7400a819b0b31)) (q (w 0x6741d785810bbe 0x7414781ab0bba 0x8dc000801901c2 0xb5418783110462) (w 0x7600085988033 0x12c2010c0010e71 0x159c1c94023817a 0x72c1ec402d8796))) (q (q (w 0xae40398700805f 0xc433f86ca8063 0x57c007403181ea 0xd601d8702801f) (w 0x5c4063806b0d71 0x7600e85a68073 0x4340cb840f0505 0xf614184ad0866)) (q (w 0x100201fc28502d5 0x137c26c8433094e 0xe7c384404b877e 0x7141e383750096) (w 0x1560c7858e80a7 0x65202dc0010a11 0x3a202ec2af0dde 0xd2401a405f82e2)))) (q (q (q (w 0x18e0f080fc806b 0x169a032c2af0a9d 0x1772033c51700e6 0xb5c06840698002) (w 0x172400085d680d7 0x1d600085de80e3 0x11da03bc19b0039 0x12b4254843309b6)) (q (w 0x58c0ab4079838a 0x19203fc3c7019a 0x1b2c14d8127063e 0x19ec32c82af00ce) (w 0x170430983290856 0x1540cc85a7033a 0x15630f858f0bce 0x15415680570c15))) (q (q (w 0x8cc3054057838a 0x14dc098841d0c56 0x4bc09d831705ba 0x66c2d3817100aa) (w 0x3c2032c61f038a 0x1324144861b0e32 0x1ac18a84b10a6e 0x187c02a806505f6)) (q (w 0x36406a819b0b4e 0x187c02b85d680cb 0x19603280678bce 0x13cc03080990171) (w 0x2440268043046a 0xafc11482ff0126 0x12c433580b7050e 0x2a40e486010c36))))) (q (q (q (q (w 0xaa406e82010c16 0x5c42b981310a6e 0x19ec02b85d70dda 0x10c435783ff0856) (w 0x179c31d843309be 0x73c02a819b0b4e 0x10e032854b0c3e 0x57c029835d0025)) (q (w 0xf2009c347021a 0x4c217403d86ea 0x12c30083a10d2e 0x4341ba8347007a) (w 0xff2009c3c7038a 0x182a01ec2230496 0x4e30f80550026 0xac17180230119))) (q (q (w 0xfdc3578229054a 0x65402e84310402 0x179c0e2810d055e 0x186c143861f0c16) (w 0x10c28b80550026 0x1ec30f401380ce 0x72011c0130bea 0xec01340438332)) (q (w 0x176c34985e6804f 0x1cc2cc831d004a 0x166201dc06d0a52 0x1362f380310d26) (w 0x176c02680270a51 0xae418e803b004a 0x1ce2013c0310b32 0x60a018c6f1008e)))) (q (q (q (w 0xee0b881af0cba 0x11e16a82db0e71 0x292011c0010045 0xa1c0f381510052) (w 0x13616f83b48053 0x4a029c0010a51 0x42c740558002 0x9400e40578b02)) (q (w 0x17601185e8804b 0x1792030c0bd0135 0x9c2ee4065878e 0x19e0bd819e804f) (w 0x172201cc1af0071 0xbf4018405580aa 0x32c276854301b6 0x137c220843300fe))) (q (q (w 0xf1c0e283750786 0x17942f485090bbe 0x67400e800105c6 0xc600980550332) (w 0x6ac052836903d1 0xc340028045075e 0x6c130802900a2 0xa603880310026)) (q (w 0xc6009819d00b5 0x14a41cd814f0075 0xc3c01082df04c6 0xa1c348801b017a) (w 0x18200cc0190962 0xb7c02c8311034e 0x17941e3803900a6 0x40e281710032)))))) (q (q (q (q (q (w 0x17402a80290026 0x4e021803100e6 0x56c1b080f901cd 0x6e13a86b48033) (w 0x1f2007c10d001d 0x72010c1f701f6 0x6dc00e40298316 0x760d8801c8077)) (q (w 0x16b2022c17b01d5 0x1142f340518dae 0x4440aa867080ab 0x1bdc017804880b3) (w 0x84158842b09ae 0x16bc2f0807303e2 0x6c088831902e2 0xdd41a28019038a))) (q (q (w 0x11bc09f81468033 0x93c20e84250d1a 0xe7c1d383b3034e 0xa6a00dc2b900e6) (w 0x109c32c86f700c6 0x135c08681130866 0x6c319804b09be 0xae401c852905be)) (q (w 0x16bc2f0801900e6 0x7141ba834502e2 0x14200dc5db0bce 0x11cc037803303de) (w 0x18fc37b802f0092 0xbbc0b883450c56 0xaec139804f05ce 0x12fc0b0402f86ea)))) (q (q (q (w 0x12dc0ec85950716 0xbbc01784370912 0x164016804f02b6 0xdd41a280cf0576) (w 0xb60b88273038a 0x6bc294804d0bcd 0xd74001802f834e 0x177c2c08015002e)) (q (w 0x1dc04280310bba 0x12c25483848007 0x1ad41ba83c7085e 0xd1c2f48015838a) (w 0x160408680450bca 0x5e03b85e70bbe 0xc608681c50095 0xe0ce80170005))) (q (q (w 0x12a402f80450bb9 0x5421785e50822 0x177c08685e90d6a 0x562f3819d0b02) (w 0xd0c2f280550bb9 0x16042ef8015068e 0x7200ac077033a 0xa3400540178676)) (q (w 0x7603980368017 0x17a2001c0010005 0xf1c00c4033838a 0x6742f285090bd2) (w 0x1ce200cc00100ea 0x2c01f84e505f6 0x684276813501b6 0x10437b8049003a))))) (q (q (q (q (w 0x24158842b07e2 0xc64010855f0bc2 0x1a0c07c80c10a86 0x1cc1a0817103e2) (w 0xa5c12285288013 0xcc00482c705be 0x16c00081f100e6 0x1a403a8019033a)) (q (w 0xf12004c04302e2 0x24000c0010572 0x9c00380748013 0xc004805700b6) (w 0x18fc1c286328007 0x1d2003c3750d1a 0x10e2005c0690686 0xec0ec805307b6))) (q (q (w 0x71406782b7034e 0x1c20540198792 0x1e0e28347001e 0x3b400387130bc9) (w 0x45c033400780ea 0xeb400b8046801f 0x7a400840218abe 0xda40588151000a)) (q (w 0x1614383af061e 0x12b40a780d30455 0xa419c839b003e 0xf4010820104c6) (w 0x17241438005008e 0x1a4001800b0632 0x542ef800f0aa6 0xc403c83848017)))) (q (q (q (w 0x17941a38375078e 0x8ec05240118bbe 0x13b41cc828702d2 0x53c0ae802b0b92) (w 0x177c08e811f006a 0x3b408b80150a12 0xf4083840a803f 0x4340058005003e)) (q (w 0x177c2ee83430632 0xe00185c9050e 0x3c13d80170e25 0xc1b381ab008e) (w 0x13b2001c0150abe 0x10941fb801d001a 0x10c000802f049e 0x15c009800906ce))) (q (q (w 0x600a85090006 0x92001c015001d 0x176c00a85090aa6 0x1a002c0030002) (w 0x6ac16385e90032 0x176c00a8509004a 0x177c001810d0002 0x1b8c2f44003800a)) (q (w 0x5428482b7019e 0x15c02180010bb6 0x442f440018006 0x42ef8057021a) (w 0x192002c0430007 0x1b8a003c5e90002 0x142400985db019e 0x4c2ed82b7002a)))))))) (q (q (w 0x17a400280150a12 0xb428440038006 0x17842d785df002a 0x1c00085e50bd2) (w 0x17a400d8003000a 0x1c00a8509000a 0x42f285df0006 0x230bce)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h11 h27 h32 h41 h42 h58 h59 h62 h92 h107 h122 h123 h124 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u116 := (R u124 (R u123 (R u92 Z3087 92) 123) 124)
  have u108 := (R u124 (R u123 (R u92 Z3088 92) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1765,Z3467,(R Z4146 u62 62)⟩,⟨Z539,Z2049,Z3746,Z539⟩,⟨Z929,Z2435,Z3923,Z929⟩,⟨(R (R Z1310 u28 28) u58 58),Z2829,(R Z4024 u107 107),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),Z1844,Z3566,(R u65 Z71 65)⟩,⟨(R Z668 u69 69),(R (R Z2191 u41 41) u59 59),Z3783,(R Z668 u69 69)⟩,⟨(R Z1014 u28 28),Z2560,Z3943,(R Z1014 u28 28)⟩,⟨Z1447,(R u57 Z2925 57),Z4044,Z1447⟩⟩,⟨⟨Z174,(R u37 Z1910 37),Z3619,Z174⟩,⟨(R u32 Z783 32),(R u101 Z2311 101),Z3832,(R u32 Z783 32)⟩,⟨(R u85 Z1111 85),Z2650,Z3969,(R u85 Z1111 85)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z3234 u59 59),(R Z4099 u62 62),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1995 101),Z3666,(R (R Z455 u89 89) u105 105)⟩,⟨Z821,Z2375,Z3895,Z821⟩,⟨Z1201,Z2766,Z3999,Z1201⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3339,(R Z4127 u107 107),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1774,Z3505,(R Z4150 u115 115)⟩,⟨(R (R Z588 u11 11) u28 28),Z2055,Z3758,(R (R Z588 u11 11) u28 28)⟩,⟨Z943,Z2460,(R Z3930 u107 107),Z943⟩,⟨(R u92 Z1325 92),Z2863,Z4028,(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1869 u108 108) u116 116),Z3572,(R u65 Z118 65)⟩,⟨Z681,(R (R (R Z2196 u11 11) u41 41) u59 59),Z3789,Z681⟩,⟨(R u92 Z1032 92),(R Z2566 u58 58),(R Z3951 u107 107),(R u92 Z1032 92)⟩,⟨(R u32 Z1501 32),(R u57 Z3118 57),(R Z4049 u127 127),(R u32 Z1501 32)⟩⟩,⟨⟨Z180,(R u101 Z1934 101),Z3637,Z180⟩,⟨(R u32 Z791 32),(R u42 Z2330 42),Z3854,(R u32 Z791 32)⟩,⟨(R u21 Z1133 21),Z2657,Z3977,(R u21 Z1133 21)⟩,⟨(R u32 Z1563 32),(R u32 Z3274 32),(R Z4104 u107 107),(R u32 Z1563 32)⟩⟩,⟨⟨(R u42 Z469 42),Z2017,Z3707,(R u42 Z469 42)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2387,Z3904,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1224,Z2793,(R Z4004 u115 115),Z1224⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3388,(R (R Z4132 u107 107) u127 127),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1791,Z3512,Z4155⟩,⟨(R u92 Z599 92),(R u42 Z2132 42),Z3762,(R u92 Z599 92)⟩,⟨(R u27 Z954 27),(R (R Z2484 u108 108) u128 128),Z3934,(R u27 Z954 27)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2883,(R Z4033 u127 127),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z155,(R u101 Z1891 101),Z3578,Z155⟩,⟨Z705,Z2228,Z3816,Z705⟩,⟨(R u85 Z1066 85),(R (R Z2593 u116 116) u122 122),Z3955,(R u85 Z1066 85)⟩,⟨Z1533,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4084 u107 107),Z1533⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1939 101),Z3653,(R Z296 u69 69)⟩,⟨(R u32 Z797 32),(R u42 Z2347 42),Z3875,(R u32 Z797 32)⟩,⟨(R u32 Z1187 32),(R u37 (R u21 Z2710 21) 37),Z3982,(R u32 Z1187 32)⟩,⟨(R u32 Z1608 32),Z3321,Z4108,(R u32 Z1608 32)⟩⟩,⟨⟨(R u42 Z474 42),Z2025,Z3715,(R u42 Z474 42)⟩,⟨Z896,Z2392,Z3914,Z896⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2802,(R Z4013 u62 62),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u42 Z1726 42),Z3433,Z4136,(R u42 Z1726 42)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1834,Z3524,(R Z4161 u127 127)⟩,⟨Z618,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3775,Z618⟩,⟨Z992,(R u57 Z2490 57),(R Z3939 u127 127),Z992⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R Z2907 u116 116) u128 128),(R Z4040 u107 107),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z160,(R u101 (R Z1904 u69 69) 101),Z3615,Z160⟩,⟨(R Z747 u11 11),(R u42 Z2238 42),Z3827,(R Z747 u11 11)⟩,⟨(R u21 Z1081 21),(R Z2618 u59 59),(R Z3960 u127 127),(R u21 Z1081 21)⟩,⟨Z1546,Z3227,(R Z4089 u115 115),Z1546⟩⟩,⟨⟨Z400,(R u37 Z1970 37),Z3660,Z400⟩,⟨Z810,Z2365,Z3883,Z810⟩,⟨Z1194,(R u101 (R u85 Z2736 85) 101),Z3993,Z1194⟩,⟨(R u32 (R Z1629 u28 28) 32),Z3328,(R Z4113 u127 127),(R u32 (R Z1629 u28 28) 32)⟩⟩,⟨⟨(R u42 Z479 42),Z2043,Z3721,(R u42 Z479 42)⟩,⟨Z901,Z2406,Z3919,Z901⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2813,Z4017,(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1735,Z3439,(R Z4141 u115 115),Z1735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1770,Z3488,(R Z4147 u127 127)⟩,⟨Z543,Z2051,Z3749,Z543⟩,⟨Z930,Z2451,Z3926,Z930⟩,⟨(R (R Z1311 u28 28) u58 58),Z2842,Z4025,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1865 u108 108) u116 116),Z3568,(R u1 Z92 1)⟩,⟨(R Z669 u69 69),(R (R Z2192 u11 11) u41 41),Z3784,(R Z669 u69 69)⟩,⟨(R Z1015 u28 28),(R Z2562 u58 58),Z3944,(R Z1015 u28 28)⟩,⟨(R u21 Z1462 21),(R u57 Z2927 57),Z4045,(R u21 Z1462 21)⟩⟩,⟨⟨Z176,(R u37 Z1911 37),Z3620,Z176⟩,⟨(R u32 Z785 32),(R u101 Z2317 101),Z3833,(R u32 Z785 32)⟩,⟨Z1129,Z2651,(R Z3971 u107 107),Z1129⟩,⟨(R u32 (R u27 Z1559 27) 32),(R Z3236 u59 59),(R Z4100 u62 62),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨Z459,(R u101 Z1996 101),Z3668,Z459⟩,⟨(R u21 (R u1 Z836 1) 21),Z2382,Z3896,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1202 32),(R Z2777 u62 62),Z4001,(R u32 Z1202 32)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3341,(R Z4128 u107 107),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1782,Z3508,(R (R Z4152 u62 62) u115 115)⟩,⟨(R (R Z589 u11 11) u28 28),Z2056,Z3759,(R (R Z589 u11 11) u28 28)⟩,⟨(R u27 Z944 27),Z2461,Z3931,(R u27 Z944 27)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2880,Z4029,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z141,(R (R Z1870 u108 108) u116 116),Z3574,Z141⟩,⟨Z683,(R u42 Z2224 42),Z3791,Z683⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3952,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1503 32),(R u57 Z3124 57),Z4079,(R u32 Z1503 32)⟩⟩,⟨⟨Z182,(R u101 Z1936 101),Z3645,Z182⟩,⟨(R u32 Z793 32),(R u42 Z2336 42),Z3861,(R u32 Z793 32)⟩,⟨(R u21 Z1144 21),Z2660,(R Z3979 u62 62),(R u21 Z1144 21)⟩,⟨(R u27 Z1566 27),(R u32 Z3284 32),Z4105,(R u27 Z1566 27)⟩⟩,⟨⟨Z471,Z2019,Z3708,Z471⟩,⟨(R u85 (R u65 Z862 65) 85),Z2388,Z3906,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1227,Z2794,Z4006,Z1227⟩,⟨Z1712,Z3403,Z4133,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1817 u107 107) u115 115),Z3515,(R Z4158 u62 62)⟩,⟨(R u92 Z605 92),(R u42 Z2135 42),Z3763,(R u92 Z605 92)⟩,⟨(R u27 Z956 27),(R Z2485 u128 128),Z3935,(R u27 Z956 27)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2884,Z4036,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z156,(R u101 Z1892 101),Z3579,Z156⟩,⟨Z707,Z2230,Z3823,Z707⟩,⟨(R u85 Z1068 85),Z2604,Z3956,(R u85 Z1068 85)⟩,⟨Z1536,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4085,Z1536⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1960 37),Z3654,(R Z323 u5 5)⟩,⟨Z804,(R Z2353 u62 62),Z3880,Z804⟩,⟨Z1188,(R u37 (R u21 Z2716 21) 37),Z3983,Z1188⟩,⟨(R u32 Z1609 32),Z3322,Z4109,(R u32 Z1609 32)⟩⟩,⟨⟨(R u42 Z475 42),Z2028,Z3716,(R u42 Z475 42)⟩,⟨Z897,Z2394,(R Z3916 u62 62),Z897⟩,⟨(R u57 Z1242 57),Z2806,(R Z4014 u62 62),(R u57 Z1242 57)⟩,⟨(R u42 Z1727 42),Z3434,Z4137,(R u42 Z1727 42)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1839,Z3525,(R Z4163 u62 62)⟩,⟨Z645,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3776,Z645⟩,⟨Z995,Z2511,Z3940,Z995⟩,⟨(R u124 (R u92 Z1436 92) 124),(R (R Z2910 u116 116) u128 128),Z4041,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z161,(R u37 Z1906 37),Z3616,Z161⟩,⟨(R Z749 u11 11),Z2241,Z3828,(R Z749 u11 11)⟩,⟨(R u21 Z1083 21),(R Z2619 u59 59),Z3963,(R u21 Z1083 21)⟩,⟨(R Z1547 u96 96),Z3231,Z4092,(R Z1547 u96 96)⟩⟩,⟨⟨Z404,(R u37 Z1971 37),Z3661,Z404⟩,⟨Z812,Z2369,Z3884,Z812⟩,⟨(R u32 Z1197 32),(R u101 (R u85 Z2742 85) 101),Z3994,(R u32 Z1197 32)⟩,⟨(R u32 (R Z1631 u28 28) 32),Z3331,(R Z4124 u107 107),(R u32 (R Z1631 u28 28) 32)⟩⟩,⟨⟨Z491,Z2045,Z3722,Z491⟩,⟨Z903,Z2412,Z3920,Z903⟩,⟨Z1288,Z2814,Z4020,Z1288⟩,⟨Z1754,Z3454,Z4142,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1771,Z3491,(R Z4148 u115 115)⟩,⟨Z565,Z2053,Z3752,Z565⟩,⟨Z932,Z2456,Z3927,Z932⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2858 u115 115) u127 127),Z4026,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1867 u116 116),Z3569,(R u1 Z100 1)⟩,⟨(R Z670 u69 69),(R (R (R Z2193 u11 11) u41 41) u59 59),Z3786,(R Z670 u69 69)⟩,⟨(R u92 Z1026 92),(R Z2563 u58 58),Z3947,(R u92 Z1026 92)⟩,⟨(R u85 Z1481 85),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4046,(R u85 Z1481 85)⟩⟩,⟨⟨Z177,(R u37 Z1913 37),Z3632,Z177⟩,⟨(R u32 Z787 32),(R (R Z2325 u105 105) u125 125),Z3835,(R u32 Z787 32)⟩,⟨(R u21 Z1130 21),Z2653,Z3973,(R u21 Z1130 21)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z3237 u59 59),(R Z4101 u127 127),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨(R u42 Z463 42),Z2011,Z3670,(R u42 Z463 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2383,Z3898,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1215,(R Z2778 u62 62),Z4002,Z1215⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3351,(R Z4129 u107 107),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1785,Z3509,(R (R Z4153 u115 115) u127 127)⟩,⟨(R (R Z590 u11 11) u28 28),Z2057,Z3760,(R (R Z590 u11 11) u28 28)⟩,⟨(R u27 Z945 27),Z2465,Z3932,(R u27 Z945 27)⟩,⟨(R u27 Z1352 27),Z2881,Z4030,(R u27 Z1352 27)⟩⟩,⟨⟨Z149,(R u37 (R Z1888 u5 5) 37),Z3575,Z149⟩,⟨Z694,(R u42 Z2225 42),Z3792,Z694⟩,⟨(R u85 Z1060 85),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3953,(R u85 Z1060 85)⟩,⟨(R u32 Z1511 32),Z3204,Z4080,(R u32 Z1511 32)⟩⟩,⟨⟨Z185,(R u101 Z1937 101),Z3651,Z185⟩,⟨(R u32 Z794 32),(R u42 Z2340 42),Z3866,(R u32 Z794 32)⟩,⟨(R u85 Z1159 85),Z2663,(R Z3980 u127 127),(R u85 Z1159 85)⟩,⟨(R u27 Z1571 27),Z3317,Z4106,(R u27 Z1571 27)⟩⟩,⟨⟨(R u42 Z472 42),Z2022,Z3712,(R u42 Z472 42)⟩,⟨Z883,Z2389,(R Z3908 u107 107),Z883⟩,⟨(R Z1229 u96 96),Z2796,Z4009,(R Z1229 u96 96)⟩,⟨(R u42 Z1723 42),Z3408,(R Z4134 u115 115),(R u42 Z1723 42)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1818,Z3517,(R Z4159 u62 62)⟩,⟨(R u92 Z608 92),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3764,(R u92 Z608 92)⟩,⟨Z959,(R (R Z2486 u108 108) u128 128),Z3936,Z959⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2885,Z4037,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨Z158,(R u101 Z1894 101),Z3613,Z158⟩,⟨Z719,Z2232,Z3824,Z719⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2615 u59 59),Z3957,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1544,(R (R Z3210 u122 122) u128 128),Z4087,Z1544⟩⟩,⟨⟨Z331,(R u37 Z1962 37),Z3656,Z331⟩,⟨Z805,Z2358,Z3881,Z805⟩,⟨(R u32 Z1191 32),(R u37 (R u21 Z2719 21) 37),Z3984,(R u32 Z1191 32)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z3325,Z4110,(R u32 (R Z1627 u28 28) 32)⟩⟩,⟨⟨(R u42 Z477 42),Z2030,Z3718,(R u42 Z477 42)⟩,⟨Z898,Z2399,(R Z3917 u127 127),Z898⟩,⟨(R u57 Z1245 57),Z2811,(R Z4015 u127 127),(R u57 Z1245 57)⟩,⟨(R u42 Z1729 42),Z3436,(R Z4139 u62 62),(R u42 Z1729 42)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1842,Z3563,(R Z4164 u127 127)⟩,⟨Z648,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3780,Z648⟩,⟨(R Z1011 u28 28),Z2541,Z3941,(R Z1011 u28 28)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R (R Z2911 u116 116) u128 128),Z4042,(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z163,(R u37 Z1907 37),Z3617,Z163⟩,⟨Z777,(R u37 Z2278 37),Z3829,Z777⟩,⟨(R u21 Z1085 21),(R Z2620 u59 59),Z3964,(R u21 Z1085 21)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z3232 u59 59),Z4095,(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨Z405,Z1983,Z3663,Z405⟩,⟨Z816,Z2370,Z3885,Z816⟩,⟨(R u32 Z1199 32),Z2753,(R Z3997 u107 107),(R u32 Z1199 32)⟩,⟨(R u32 (R Z1632 u28 28) 32),Z3333,(R Z4125 u107 107),(R u32 (R Z1632 u28 28) 32)⟩⟩,⟨⟨Z496,Z2046,Z3724,Z496⟩,⟨Z906,Z2417,Z3921,Z906⟩,⟨Z1293,Z2815,Z4021,Z1293⟩,⟨(R Z1760 u106 106),Z3460,Z4143,(R Z1760 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1773,Z3495,(R Z4149 u115 115)⟩,⟨Z576,Z2054,Z3756,Z576⟩,⟨(R u27 Z941 27),Z2458,Z3928,(R u27 Z941 27)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2859,(R Z4027 u115 115),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1868 u108 108) u116 116),Z3570,(R u1 Z104 1)⟩,⟨Z671,(R (R (R Z2194 u11 11) u41 41) u59 59),Z3787,Z671⟩,⟨(R u92 Z1029 92),(R Z2565 u58 58),Z3949,(R u92 Z1029 92)⟩,⟨Z1500,(R u57 Z3117 57),(R Z4048 u62 62),Z1500⟩⟩,⟨⟨Z178,(R u101 Z1933 101),Z3635,Z178⟩,⟨(R u32 Z789 32),Z2329,Z3841,(R u32 Z789 32)⟩,⟨(R u21 Z1131 21),Z2654,(R Z3974 u115 115),(R u21 Z1131 21)⟩,⟨(R u32 Z1562 32),(R u32 Z3273 32),(R Z4102 u127 127),(R u32 Z1562 32)⟩⟩,⟨⟨(R u42 Z466 42),Z2016,Z3680,(R u42 Z466 42)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2385,Z3901,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1221,Z2790,(R Z4003 u115 115),Z1221⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3359,(R (R Z4131 u62 62) u107 107),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1788,Z3510,Z4154⟩,⟨(R Z591 u28 28),Z2060,Z3761,(R Z591 u28 28)⟩,⟨Z946,(R (R Z2482 u108 108) u128 128),(R Z3933 u115 115),Z946⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2882,(R Z4032 u62 62),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z151,(R u101 Z1889 101),Z3577,Z151⟩,⟨Z700,(R u42 Z2227 42),Z3810,Z700⟩,⟨(R u85 Z1064 85),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z3954 u115 115),(R u85 Z1064 85)⟩,⟨(R u32 Z1512 32),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4083 u107 107),(R u32 Z1512 32)⟩⟩,⟨⟨Z284,(R u101 Z1938 101),Z3652,Z284⟩,⟨(R u32 Z796 32),(R u42 Z2342 42),Z3868,(R u32 Z796 32)⟩,⟨Z1182,Z2666,Z3981,Z1182⟩,⟨(R u27 Z1572 27),Z3318,(R Z4107 u115 115),(R u27 Z1572 27)⟩⟩,⟨⟨Z473,Z2023,Z3713,Z473⟩,⟨Z894,Z2390,(R Z3911 u115 115),Z894⟩,⟨(R Z1230 u96 96),Z2797,Z4010,(R Z1230 u96 96)⟩,⟨Z1725,Z3432,Z4135,Z1725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1822,Z3521,(R Z4160 u127 127)⟩,⟨(R Z613 u108 108),(R u42 (R Z2139 u41 41) 42),Z3774,(R Z613 u108 108)⟩,⟨Z989,(R (R Z2487 u108 108) u128 128),(R Z3938 u62 62),Z989⟩,⟨(R (R u27 (R Z1367 u11 11) 27) u59 59),(R (R Z2906 u116 116) u128 128),Z4038,(R (R u27 (R Z1367 u11 11) 27) u59 59)⟩⟩,⟨⟨Z159,(R u101 Z1895 101),Z3614,Z159⟩,⟨Z723,(R u42 Z2236 42),Z3826,Z723⟩,⟨(R u21 Z1080 21),(R Z2616 u59 59),(R Z3959 u62 62),(R u21 Z1080 21)⟩,⟨Z1545,Z3219,Z4088,Z1545⟩⟩,⟨⟨Z334,(R u37 Z1969 37),Z3658,Z334⟩,⟨Z807,Z2359,Z3882,Z807⟩,⟨(R u32 Z1193 32),(R u37 (R u21 Z2720 21) 37),Z3991,(R u32 Z1193 32)⟩,⟨(R u32 (R Z1628 u28 28) 32),Z3327,(R Z4112 u62 62),(R u32 (R Z1628 u28 28) 32)⟩⟩,⟨⟨(R u42 Z478 42),Z2042,Z3719,(R u42 Z478 42)⟩,⟨Z899,Z2401,Z3918,Z899⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2812,(R Z4016 u127 127),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u42 Z1732 42),Z3437,(R Z4140 u127 127),(R u42 Z1732 42)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1843,Z3564,(R (R Z4167 u62 62) u127 127)⟩,⟨(R Z666 u69 69),Z2175,Z3782,(R Z666 u69 69)⟩,⟨(R Z1013 u28 28),Z2557,Z3942,(R Z1013 u28 28)⟩,⟨(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u57 Z2923 57),(R Z4043 u115 115),(R (R u92 (R Z1441 u91 91) 92) u96 96)⟩⟩,⟨⟨Z164,(R u37 Z1908 37),Z3618,Z164⟩,⟨(R u32 Z780 32),(R u101 Z2304 101),Z3830,(R u32 Z780 32)⟩,⟨(R u85 Z1107 85),Z2648,Z3967,(R u85 Z1107 85)⟩,⟨(R u32 Z1557 32),(R Z3233 u59 59),Z4096,(R u32 Z1557 32)⟩⟩,⟨⟨(R (R Z429 u11 11) u41 41),(R u101 Z1986 101),Z3665,(R (R Z429 u11 11) u41 41)⟩,⟨Z818,Z2371,Z3886,Z818⟩,⟨(R u32 Z1200 32),Z2765,(R Z3998 u107 107),(R u32 Z1200 32)⟩,⟨Z1659,Z3337,(R (R Z4126 u107 107) u115 115),Z1659⟩⟩,⟨⟨Z502,Z2048,Z3742,Z502⟩,⟨Z908,(R (R Z2434 u107 107) u127 127),Z3922,Z908⟩,⟨Z1305,Z2823,Z4022,Z1305⟩,⟨(R Z1763 u106 106),Z3465,Z4144,(R Z1763 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
