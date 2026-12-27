import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2756141 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 15101206673) (lf 3326221)) (node (lf 95118293082253) (lf 3959840787) (lf 53332555702301) (lf 3342667)) (node (lf 1677910023) (lf 139100905971885) (lf 108202919607636519910162470) (lf 16644177936)) (node (lf 88521223381137) (lf 56630687883271) (lf 1007699) (lf 123157382692916))) (node (node (lf 13221568645) (lf 12684992677) (lf 1531270608053633044) (lf 3522847)) (node (lf 7674638256168252833928) (lf 103366241173668) (lf 123709890928797) (lf 3277149)) (node (lf 153933305790484) (lf 12953575599) (lf 7047258153) (lf 16644243480)) (node (lf 1351717) (lf 745551) (lf 16712007896) (lf 15772155968))) (node (node (lf 13355786375) (lf 11745419407) (lf 118761685827734) (lf 3309867)) (node (lf 46730922074117) (lf 12685107355) (lf 794711) (lf 3424615)) (node (lf 3959660571) (lf 869299194305052832) (lf 68726792429613) (lf 11274616867)) (node (lf 98967590576260) (lf 7315628109) (lf 1711436586065559612) (lf 16912449603))) (node (node (lf 84122371432583) (lf 11879702697) (lf 761947) (lf 3440961)) (node (lf 117108525703317) (lf 33538661785629) (lf 123709823844560) (lf 3449251)) (node (lf 88521223397525) (lf 6778626117) (lf 16040714415) (lf 13087604776)) (node (lf 22542605918217) (lf 14027448463) (lf 3195139) (lf 14362173526)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 5704933395) (lf 3178773)) (node (lf 3154255887) (lf 12148170899) (lf 68725718556701) (lf 3244369)) (node (lf 5838659591) (lf 9298023808194401697964) (lf 131407277777063) (lf 92369177608216)) (node (lf 123705863938193) (lf 127007486173319) (lf 679987) (lf 15772057652))) (node (node (lf 13221666949) (lf 15906349229) (lf 121510599237781) (lf 3227943)) (node (lf 10403094675) (lf 103366241058964) (lf 139103053717709) (lf 3440993)) (node (lf 119307280507029) (lf 17114325167) (lf 16712016041) (lf 92369446043676)) (node (lf 55528894308389) (lf 1695939) (lf 8389615675) (lf 14227767363))) (node (node (lf 13355901063) (lf 16040452239) (lf 119311441764505) (lf 3211569)) (node (lf 46732801187861) (lf 16845856923) (lf 8523571287) (lf 3178861)) (node (lf 120407060603027) (lf 106115624206496) (lf 16980484269) (lf 14227767331)) (node (lf 56627600613383) (lf 15906513101) (lf 139105000063196) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 16846119067) (lf 3342663)) (node (lf 99516339626117) (lf 106115557187741) (lf 123709555343520) (lf 3416479)) (node (lf 121506840682645) (lf 55531042086981) (lf 16040960233) (lf 11275108392)) (node (lf 10920940892388331913224) (lf 1712209) (lf 3293443) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 16912449643) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 14295916691) (lf 3408153)) (node (lf 1187857) (lf 1482805) (lf 123709890978005) (lf 3424597)) (node (lf 118207768879239) (lf 4362592315) (lf 1071984270166999206) (lf 13087473688)) (node (lf 123708011454617) (lf 5436399685) (lf 2056371) (lf 12885450816))) (node (node (lf 4764803079) (lf 3288719399) (lf 990909030104334484) (lf 3408169)) (node (lf 7748434236364146507923) (lf 12752142486) (lf 9298167940976811344076) (lf 3375461)) (node (lf 119307280490633) (lf 1441187619047702576) (lf 876643) (lf 116558702215196)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 17114816731) (lf 15033172035))) (node (node (lf 1677795335) (lf 26941189333009) (lf 136904298930389) (lf 3424565)) (node (lf 86321931657363) (lf 68723839311931) (lf 712783) (lf 3211631)) (node (lf 119857237680274) (lf 680003) (lf 69826438291535) (lf 15435874339)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 2089087) (lf 14227955796))) (node (node (lf 756683911430455428) (lf 11879686289) (lf 68725987057755) (lf 3457353)) (node (lf 6641530511650192507012) (lf 139100906021021) (lf 128658297348290) (lf 3539325)) (node (lf 8117414155484147122316) (lf 116561454579844) (lf 15906709681) (lf 16644374568)) (node (lf 792726454291169416) (lf 6510223377) (lf 3449251) (lf 15772418144)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16913465468) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315234829) (lf 1744981) (lf 3522841)) (node (lf 7674566190327676371080) (lf 1387141674136125460) (lf 121510733455517) (lf 3359063)) (node (lf 963853893275631750) (lf 8523358271) (lf 1908841) (lf 10201366552)) (node (lf 303139) (lf 1477237857080344584) (lf 16712007896) (lf 123158187999296))) (node (node (lf 79187223900077411688054791) (lf 11879702695) (lf 1540278906820018198) (lf 3522857)) (node (lf 46732801122323) (lf 4228341787) (lf 8523620443) (lf 3506533)) (node (lf 972861642219094152) (lf 106115691421873) (lf 1925347) (lf 126454307012636)) (node (lf 99517145063557) (lf 7315529805) (lf 68727732019293) (lf 15435874371))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 1008925627905638552) (lf 3359035)) (node (lf 117108525670547) (lf 35738221977629) (lf 6510321745) (lf 3359091)) (node (lf 33537050976269) (lf 1728707) (lf 16040911055) (lf 17046683683)) (node (lf 15503515783) (lf 7449747535) (lf 17114710206) (lf 139652204838996))) (node (node (lf 9887797121270329483268) (lf 7084346957107568115856) (lf 53332555767885) (lf 3195211)) (node (lf 7822230220957885309060) (lf 106115557073053) (lf 13134550210374361710628) (lf 116557896908816)) (node (lf 516123) (lf 6912925767) (lf 130857723101360) (lf 12080144436)) (node (lf 1044931881915957384) (lf 14027448465) (lf 3358983) (lf 15435874404))))) (node (node (node (node (node (lf 1106053) (lf 17046683748) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 1728595) (lf 3457297)) (node (lf 112710479126669) (lf 11289668610479358230546) (lf 68725987057693) (lf 3490125)) (node (lf 5838675991) (lf 139100905971869) (lf 13208337187768711561254) (lf 139647641436176)) (node (lf 106113677893785) (lf 98531217821735768159698950) (lf 1007667) (lf 12080414772))) (node (node (lf 11074117765) (lf 11611185293) (lf 12544200348022960848916) (lf 3178789)) (node (lf 1543675923) (lf 103366241173652) (lf 139103322218701) (lf 3342685)) (node (lf 1261021641035644936) (lf 17114341567) (lf 16712016103) (lf 138548666662936)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 2056315) (lf 16644571200))) (node (node (lf 11208351879) (lf 16040452263) (lf 118211594469526) (lf 3326251)) (node (lf 46732801155093) (lf 16845873339) (lf 8523620431) (lf 3457383)) (node (lf 6107144219) (lf 106115624304816) (lf 13429720636300764741676) (lf 12080021539)) (node (lf 1368103) (lf 7315496973) (lf 14020088513050138345532) (lf 16913031292))) (node (node (lf 92918464454791) (lf 106114751783057) (lf 745555) (lf 3506497)) (node (lf 99516071190661) (lf 68723570810925) (lf 1013430876934635680) (lf 3187075)) (node (lf 103914654638235) (lf 6778691653) (lf 140203773452495) (lf 116559507521576)) (node (lf 10920940892388331929636) (lf 16040714439) (lf 3227907) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 5839151123) (lf 3277077)) (node (lf 5301985295) (lf 1532083) (lf 68725718491165) (lf 3342673)) (node (lf 10268893331) (lf 9298023808194401632412) (lf 128108608413863) (lf 98966247473176)) (node (lf 123708011454621) (lf 127008023044231) (lf 1666398938913718322) (lf 16644472884))) (node (node (lf 13221798021) (lf 15906218125) (lf 990910679573217476) (lf 3309863)) (node (lf 14161191059) (lf 12819259543) (lf 121510330736797) (lf 3490145)) (node (lf 119307817394327) (lf 1144019871287689390) (lf 136355080093864) (lf 98966515908636)) (node (lf 55528088969221) (lf 1794255) (lf 17114833147) (lf 14228676692))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 136904298930391) (lf 3277107)) (node (lf 46732801122309) (lf 9224227824150620029082) (lf 745559) (lf 3244397)) (node (lf 120409073885339) (lf 106115489988768) (lf 15906480301) (lf 14362001443)) (node (lf 10846892702916925472774) (lf 14832738501) (lf 139105000063164) (lf 123159530176596))) (node (node (lf 92919001325701) (lf 11879686313) (lf 1126020867820241050) (lf 3375433)) (node (lf 117108525670533) (lf 139101174472891) (lf 1013430876934635680) (lf 3441021)) (node (lf 103914654638221) (lf 55531042021381) (lf 16040960177) (lf 126455112319016)) (node (lf 128104447402149) (lf 6510223439) (lf 3326211) (lf 15033204832)))) (node (node (node (node (lf 872488965) (lf 16913358972) (lf 872488965) (lf 872488965)) (lf 3288702989) (lf 14698602707) (lf 3424537)) (node (lf 44533509398541) (lf 29140480991253) (lf 139103322218715) (lf 3473749)) (node (lf 14429659287) (lf 69823350956091) (lf 1044962122311188646) (lf 116558433779736)) (node (lf 123708011454609) (lf 4765294601) (lf 1859763) (lf 13087801408))) (node (node (lf 2617434119) (lf 4228259887) (lf 990910679573102740) (lf 3424553)) (node (lf 1220629) (lf 11946737814) (lf 8265136760400524181660) (lf 3391845)) (node (lf 720660063086346376) (lf 175926223028284) (lf 1007723) (lf 117658213859356)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 17114816699) (lf 15033983072))) (node (node (lf 2751537159) (lf 35737416622097) (lf 123709622493337) (lf 3473717)) (node (lf 99516071190675) (lf 33539064504349) (lf 1040471) (lf 3244399)) (node (lf 119859250954395) (lf 811075) (lf 61029808201775) (lf 1925155)) (node (lf 11342766215) (lf 1695823) (lf 17114808558) (lf 15772319828))) (node (node (lf 15944059559941) (lf 12953460905) (lf 68725718605909) (lf 3490121)) (node (lf 7822122132367603810436) (lf 106115557138605) (lf 59930162274341) (lf 3383707)) (node (lf 8117414157133615890572) (lf 1630279) (lf 15906513073) (lf 138549740404776)) (node (lf 1044931881915957412) (lf 12396644407632502292496) (lf 3514795) (lf 16644833376)))) (node (node (node (node (lf 9463472261) (lf 17047683198) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 51132995510293) (lf 3440925)) (node (lf 7674638247921714299016) (lf 1387137825643986964) (lf 139103053766813) (lf 3408215)) (node (lf 1253401) (lf 8523341883) (lf 7047274597) (lf 126454038577176)) (node (lf 319523) (lf 1477237857751449608) (lf 2040040) (lf 12885721152))) (node (node (lf 9597689991) (lf 12819243183) (lf 118761685926086) (lf 3162411)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 794715) (lf 3539301)) (node (lf 972865490711134344) (lf 106115691421857) (lf 2056427) (lf 16644276252)) (node (lf 99517413499013) (lf 5436448781) (lf 68726792364093) (lf 15436636262))) (node (node (lf 1677860873) (lf 11215841098488869093392) (lf 1117012018962530456) (lf 3350935)) (node (lf 117110136283283) (lf 68723839311925) (lf 193520556802128) (lf 3391859)) (node (lf 10478164980977407000588) (lf 1859779) (lf 16040911023) (lf 98967321215016)) (node (lf 1035923583082487942) (lf 647239) (lf 140204511707326) (lf 123159664394326))) (node (node (lf 9887797121271134814221) (lf 1466419) (lf 68725987057749) (lf 3244363)) (node (lf 1237015) (lf 139101174472877) (lf 13134568226422339960868) (lf 117657408552976)) (node (lf 188431) (lf 5839052807) (lf 130857454665904) (lf 13087703092)) (node (lf 1044931881915941000) (lf 15101206733) (lf 3383707) (lf 876644))))) (node (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 5839167571) (lf 3490065)) (node (lf 112711552966797) (lf 1482931) (lf 68725718556749) (lf 3178833)) (node (lf 47830433718279) (lf 139100905906333) (lf 13208364209366475784230) (lf 85772107743256)) (node (lf 123705863938201) (lf 127008023109831) (lf 811091) (lf 126455917625396))) (node (node (lf 13221601413) (lf 15906218149) (lf 1531274456545656852) (lf 3227941)) (node (lf 3422740499) (lf 99517749035156) (lf 123709890863261) (lf 3318163)) (node (lf 153933305790472) (lf 140200686117039) (lf 15638257833) (lf 139648178307096)) (node (lf 55528357437477) (lf 1695949) (lf 8523849851) (lf 138551351017536))) (node (node (lf 13355835527) (lf 12819226767) (lf 123709622509781) (lf 3440943)) (node (lf 29139004465157) (lf 12819325083) (lf 794703) (lf 3506535)) (node (lf 50029725442067) (lf 106115624304800) (lf 13429788191944845393964) (lf 12885426211)) (node (lf 25841275035655) (lf 100344827939109294114897932) (lf 1711436585126035516) (lf 17046683715))) (node (node (lf 92919001325703) (lf 12953460911) (lf 745499) (lf 3522881)) (node (lf 117108257235077) (lf 68723570810909) (lf 123709823844512) (lf 3219847)) (node (lf 88521223348365) (lf 5704818693) (lf 140203773452463) (lf 117659019165736)) (node (lf 10920940888539839889416) (lf 13893165199) (lf 3252619) (lf 16644751446)))) (node (node (node (node (lf 1597587) (lf 2031723) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 14430150867) (lf 3293461)) (node (lf 96216999387271) (lf 1466515) (lf 105180088500219139439820828) (lf 3375445)) (node (lf 118207768879251) (lf 9298010295745849426076) (lf 131407143297191) (lf 105563317338136)) (node (lf 106113677861009) (lf 963883583311200390) (lf 2056419) (lf 138550545711156))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 990910679573217428) (lf 3326247)) (node (lf 10403111059) (lf 12819161239) (lf 139103053717661) (lf 3514795)) (node (lf 119307280507017) (lf 1581121) (lf 893035) (lf 105563585773596)) (node (lf 55528894341157) (lf 1925327) (lf 16980599003) (lf 14362001475))) (node (node (lf 1122313) (lf 1450033) (lf 123709622509721) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 1548349) (lf 1040475) (lf 3309933)) (node (lf 120409073868947) (lf 565315) (lf 1135037413930401964) (lf 15033172003)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 139104999932092) (lf 14227898452))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1810525) (lf 3408201)) (node (lf 117110136348821) (lf 103916399665309) (lf 1859683) (lf 3473789)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 16040927409) (lf 11275165736)) (node (lf 128104447402121) (lf 5436465169) (lf 3350935) (lf 126458870415456)))) (node (node (node (node (lf 2483134469) (lf 17046683755) (lf 2483134469) (lf 2483134469)) (lf 7315267629) (lf 14430134419) (lf 3473689)) (node (lf 10035389090457605750792) (lf 33538661720085) (lf 123709890977949) (lf 3490133)) (node (lf 14429642899) (lf 4362592303) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 864779649611399312) (lf 5436399625) (lf 1728691) (lf 116561118134336))) (node (node (lf 4764917767) (lf 7449468967) (lf 1761367) (lf 3457321)) (node (lf 29138736029715) (lf 12752044182) (lf 9298154428528259072156) (lf 3424613)) (node (lf 7969714099905612644488) (lf 175926223028272) (lf 1941739) (lf 123155772080156)) (node (lf 99517413531813) (lf 5436448837) (lf 9372081034554964132026) (lf 819267))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 136903762026649) (lf 3506485)) (node (lf 117108257235091) (lf 68723570860085) (lf 1040463) (lf 3285391)) (node (lf 119859250946194) (lf 1614019) (lf 13503584176538449985582) (lf 2031651)) (node (lf 15503532199) (lf 5436465223) (lf 140204511707326) (lf 16644735060))) (node (node (lf 24740957921293) (lf 11879653521) (lf 51133398294557) (lf 3539273)) (node (lf 7822230220957885309074) (lf 106115557138589) (lf 13134568226422340206660) (lf 83572547584016)) (node (lf 1812127759) (lf 5839118407) (lf 130857723298000) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 3522821) (lf 138553498501216)))) (node (node (node (node (lf 10000343173) (lf 139654889193596) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 1531274456545771588) (lf 3490077)) (node (lf 7674638256168252850316) (lf 11363464594523139899412) (lf 123709890928845) (lf 3473751)) (node (lf 1261021641035644936) (lf 12953575611) (lf 57731273498665) (lf 10201423896)) (node (lf 417827) (lf 1477237857751433224) (lf 2040024) (lf 126456722931776))) (node (node (lf 10134560903) (lf 16040468655) (lf 118761685926038) (lf 3195179)) (node (lf 46731190542357) (lf 12819341499) (lf 6510272591) (lf 3359079)) (node (lf 972865490711117960) (lf 106115691323553) (lf 1941613) (lf 138548935098396)) (node (lf 94569275629700) (lf 6241755205) (lf 1711436586065690716) (lf 2031683))) (node (node (lf 2751602697) (lf 11215908654132681342992) (lf 1117015867454554264) (lf 3375425)) (node (lf 86321931657349) (lf 68723839311917) (lf 123709890961569) (lf 3506547)) (node (lf 10478164998020038606868) (lf 1613893) (lf 17114718415) (lf 105564391079976)) (node (lf 1384489) (lf 909391) (lf 3162371) (lf 14362116182))) (node (node (lf 86321394720901) (lf 3959857203) (lf 53332555767837) (lf 3260747)) (node (lf 1677910035) (lf 139101174472861) (lf 1892455) (lf 123154966773776)) (node (lf 516119) (lf 6912794631) (lf 129757943038128) (lf 116560312827956)) (node (lf 483373) (lf 123709085556881) (lf 3178765) (lf 1925220))))) (node (node (node (node (node (lf 1597573) (lf 16644882534) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 6107603027) (lf 3522833)) (node (lf 1171471) (lf 12550840499) (lf 51132995575837) (lf 3211601)) (node (lf 5838659603) (lf 7084401006900703232156) (lf 128108608643271) (lf 10200834072)) (node (lf 106113677893777) (lf 118211393151111) (lf 811059) (lf 12080472116))) (node (node (lf 11074183301) (lf 12684992653) (lf 119311307530389) (lf 3211559)) (node (lf 10134659219) (lf 846776247694688404) (lf 139103322218653) (lf 3408225)) (node (lf 153933305774088) (lf 17114325179) (lf 136904835915945) (lf 10469269532)) (node (lf 29139809902597) (lf 1679555) (lf 8389615707) (lf 139650862661696))) (node (node (lf 11208417415) (lf 16040583343) (lf 136903762043093) (lf 3178801)) (node (lf 46731190509573) (lf 16845889723) (lf 1040481) (lf 3539303)) (node (lf 102814874558611) (lf 869299194305052832) (lf 16980484301) (lf 1597475)) (node (lf 56628003282983) (lf 14832771277) (lf 139105067180253) (lf 17047249022))) (node (node (lf 84122371432581) (lf 11879702673) (lf 14832853147) (lf 3547567)) (node (lf 117110136316053) (lf 106115557187765) (lf 123709823778976) (lf 3391869)) (node (lf 103914654638229) (lf 6778560517) (lf 9372022478413690945710) (lf 123156577386536)) (node (lf 10920940892388331929608) (lf 16040714383) (lf 3260675) (lf 138552827412566)))) (node (node (node (node (lf 106662426886276) (lf 2031851) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 14698586323) (lf 3375385)) (node (lf 113261375774854) (lf 12550824083) (lf 105181121531399715726917660) (lf 3391829)) (node (lf 10268893319) (lf 1564735) (lf 1071984270166999238) (lf 10201096216)) (node (lf 123705863905425) (lf 1035941177349128326) (lf 2056403) (lf 139650057355316))) (node (node (lf 1543577607) (lf 1433647) (lf 972894631594852500) (lf 3375401)) (node (lf 12013756563) (lf 12752142502) (lf 139103053652125) (lf 3539297)) (node (lf 119307817394325) (lf 1441187619047702576) (lf 909419) (lf 13087506460)) (node (lf 55528894275589) (lf 1794243) (lf 16980598971) (lf 14362894422))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 136903762043033) (lf 3391797)) (node (lf 83418980840616371454885892) (lf 35738222026805) (lf 8523538511) (lf 3342701)) (node (lf 102265051635858) (lf 581699) (lf 1957999) (lf 819235)) (node (lf 11745435815) (lf 13758931085) (lf 139104060407996) (lf 126458065109076))) (node (node (lf 684626317392527492) (lf 12953460909) (lf 53332555817045) (lf 3424585)) (node (lf 117110136283269) (lf 139100906021045) (lf 6913040483) (lf 3506557)) (node (lf 8117288054694580748428) (lf 112163408068740) (lf 15906709713) (lf 15771959336)) (node (lf 128104984289445) (lf 6510223437) (lf 3416479) (lf 15033262176)))) (node (node (node (node (lf 4630683653) (lf 17047576702) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 14698569875) (lf 3490073)) (node (lf 6493974569610265067656) (lf 1387141674136125476) (lf 139103053766869) (lf 3539285)) (node (lf 14429642887) (lf 69823350956079) (lf 1071983720075411622) (lf 123155503644696)) (node (lf 1008894837687255184) (lf 1477237857751449668) (lf 137454121795762) (lf 117660629778496))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 5839052823) (lf 3506473)) (node (lf 46730922074131) (lf 104465551376534) (lf 6510305367) (lf 3457381)) (node (lf 972865490711134356) (lf 175926223011888) (lf 1958123) (lf 10469802012)) (node (lf 95119098552453) (lf 6241787981) (lf 2072701) (lf 1597540))) (node (node (lf 1677795333) (lf 26941055115281) (lf 136904298930329) (lf 3522869)) (node (lf 99516339626131) (lf 35738221977645) (lf 1843297) (lf 3482023)) (node (lf 1286173) (lf 1630403) (lf 17114718439) (lf 16912449571)) (node (lf 15503581351) (lf 663631) (lf 17114808510) (lf 138552693194836))) (node (node (lf 42333143965709) (lf 12953460881) (lf 68725718605853) (lf 3162443)) (node (lf 7822230220957683957892) (lf 139101174472885) (lf 13134568226422340206628) (lf 92368640737296)) (node (lf 221207) (lf 6912860231) (lf 130857723297968) (lf 105565196386356)) (node (lf 1044928033423917192) (lf 123709085573265) (lf 3547567) (lf 139653010145376)))) (node (node (node (lf 11074084997) (lf 15906250925) (lf 1531274456545771540) (lf 3522845)) (node (lf 7674638256168252850312) (lf 1387141674136010772) (lf 139103322218709) (lf 3178845)) (node (lf 1261021641035644936) (lf 140200686117051) (lf 7047274537) (lf 15771828248)) (node (lf 811043) (lf 647245) (lf 16712007896) (lf 12885778496))) (node (node (lf 11208302727) (lf 12819226791) (lf 972895731106496662) (lf 3244331)) (node (lf 29138736029701) (lf 12685107379) (lf 8523620439) (lf 3408231)) (node (lf 1946378259) (lf 106115557105825) (lf 68726792429645) (lf 139648446742556)) (node (lf 98967322140804) (lf 7315497029) (lf 1711436586065690684) (lf 2031811))) (node (node (lf 2751668233) (lf 106114751783081) (lf 1794139) (lf 3408193)) (node (lf 99516339658901) (lf 68723839311901) (lf 123709890896033) (lf 3252619)) (node (lf 10478164998020038557708) (lf 5704884293) (lf 17114718383) (lf 11274838056)) (node (lf 26940786663461) (lf 14027448519) (lf 3187075) (lf 126458199326806))) (node (node (lf 95117487743109) (lf 3557187603) (lf 68725987057741) (lf 3293515)) (node (lf 47830433718291) (lf 103915996946589) (lf 13208364209916567371846) (lf 9664495632)) (node (lf 1288063580033433614) (lf 56630687948871) (lf 1007715) (lf 117659824472116)) (node (lf 876603) (lf 14027432081) (lf 3244301) (lf 2031716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207e30986e10d51 0x3a40dd82ff0551 0x208e14282b09043 0x20962de85810839) (w 0xc7e18f83250415 0xa62413c6e90d65 0x1bcc34c48298186 0x1b9a416c66b1057)) (q (w 0x20c6353882f8dd2 0x174a419c5930a21 0x2a40a748358b1e 0x20ac30740a982c2) (w 0x17242c7842c82c3 0x20e62d585c8906f 0xa6241dc405083d 0x162416c883d8176))) (q (q (w 0x1e3441c878e907f 0x210e27784fe9083 0x10b2422c5ab0b99 0x1bcc346484781ce) (w 0x1ba432f48498d32 0x213617b88449097 0x162a427c8490841 0x1a722fdc5fb0db2)) (q (w 0x13e236cc6c30dae 0x1ba434748518b0a 0x1aaa42ac6a710a7 0x215e33186ab8d5a) (w 0x1a4242cc84b0c9d 0x108c30d885b8dc2 0x1bbc2e0485d82be 0x21862d585ca90bf)))) (q (q (q (w 0x218e39580e70e61 0xd2a432c2690415 0x39c3ad486784e6 0x17cc30e48698ec6) (w 0x1904352867e8c3b 0x82a435c2010746 0xaca436c5370abe 0xa24151486f83a6)) (q (w 0xd0a439c0db10e3 0x6d4154487584e6 0x21e617b85cc90ef 0x186c2f886910849) (w 0x190a0adc47d02b6 0x10b2321c2010bda 0xc8c158487b881a 0x21fe2c384f890fb))) (q (q (w 0x82a440c3030b99 0x3843be48838b5e 0x10b2431c86301be 0xa141514885895a) (w 0x222610d820a910f 0x3a445c6e90c9d 0x151c2e747bf8f7e 0x1952447c4af111b)) (q (w 0xa6c448c6950d5a 0x1b5c34948938842 0x13e421088958d6e 0x215642a84da912f) (w 0xad244cc3030545 0xc9c105489b839e 0x227e42c8336913b 0x228614e85890845))))) (q (q (q (q (w 0x1a5242ac8550849 0x11ec39148a38d5a 0x1e040c88776914b 0x22a613981fa914f) (w 0x1af2455c53d0b9d 0x22be35888ad8de6 0x140a458c5950565 0x16b423548b3915e)) (q (w 0x22de25184e0916b 0x80245cc5890841 0x129c44046418c82 0x22f613983489177) (w 0x226245fc48302bd 0x42c00748c1850a 0x9cc0fc48c3821e 0x1f1e3e388c2918b))) (q (q (w 0x230e0c182fd0695 0x1702463c6e10dd5 0x8e41a048c98906 0x212c37348cb847e) (w 0x18c2466c3331097 0x234632788cf8dd2 0x234e31986e10cc1 0xcd246ac5890531)) (q (w 0x1b8433748d78632 0xe6c46cc6a90cdf 0x23762d585d291b7 0x178a46fc05d0de9) (w 0x431f88e18dbe 0x2396180820a91c7 0x2392319c6e10c65 0x238433d42ef85de)))) (q (q (q (w 0x1702470c3a30002 0xa92472c4db1062 0x1ba433648e7850a 0xc1410548e98d1e) (w 0x6a427c42f185e2 0x17ae2f685ea91d7 0xe8c2fe86e30ced 0x23b62c284f48bdb)) (q (w 0x17bc34786b3083a 0x21c606b88708d67 0x82a477c1a903c5 0x3a446048f18516) (w 0x23d62d6859691e7 0x23de23e80c9083d 0x1702285c50b0b35 0x20c426d48f98b4a))) (q (q (w 0x6a429084f89063 0x23f618e834491f7 0x170247fc3630f35 0x21641994901919a) (w 0x152c1d848598532 0xd5c2bd857707be 0x15ec10f85749207 0x241e2238598920b)) (q (w 0x15d62ba89050a99 0x16fa484c5b30415 0x1ab4339490b9096 0x18662fb86188ce7) (w 0x1caa486c3630839 0x216c375490f817a 0x17042c0841e9223 0x17cc37586951227)))))) (q (q (q (q (q (w 0x17ce32886550be2 0x178e2f285e30001 0x16242f88691083d 0x17cc2e082990dd6) (w 0x17c630881268bcb 0x10940f288cf0d1d 0xd2a328c3630a42 0xd0a467c277030e)) (q (w 0x153248ac23f0472 0x245e2bb857b0792 0x246602f85210731 0x179248dc3630f05) (w 0xcd248ec0c305b6 0xa14150491f849a 0x18e62fb86389243 0x8022fbc5f70cad))) (q (q (w 0x236426d465791c6 0x248e2f9829891c7 0xb6c06189258b06 0x1d743ad891d923a) (w 0x18fe31f8200924f 0xe62494c911083d 0x19ec1d1492b80be 0x24b6173820a8cf7)) (q (w 0xbb617f82ed0415 0x1702497c7a10e5a 0x1b9c20e89318b02 0xe5a499c5ef0d1e) (w 0xa9a46cc4db11b2 0x24d618188810b22 0x24de32786e90c21 0x18c249cc8270cd9)))) (q (q (q (w 0x9c151493b904e 0x24fe11082a2927b 0x19c24a0c0c30535 0x250e30a86718dae) (w 0x49a487c0c3121d 0x23a421049459286 0x25263308334928f 0x252e02f805b0ded)) (q (w 0x49c4a6c81f09b5 0x25464298610929f 0x24a9c4790839 0xcda2eec5df0bba) (w 0x1b5c31a45df8cbe 0x4824aac6150c6b 0x17dc4a049578206 0x242629d890892b3))) (q (q (w 0x256e20f89510241 0x25024aec951083d 0x184a4a0c199033a 0x257e33086138dc2) (w 0x17524b0c28b0595 0x24dc14d49638b56 0x257c0924965824e 0x25a602f833712cf)) (q (w 0x16f24b5c05f0249 0x49a4b6c5ef0dce 0x14840f2496f817e 0x20404e49718352) (w 0x25d62c185c092e7 0x193c37389778532 0x250c09245ef8bde 0x1b9e0be83328c9f))))) (q (q (q (q (w 0x165a4a1c05f12e1 0x25da4bcc411051a 0x167a4bbc6ef0caa 0x1bcc335497b88aa) (w 0x1ab435c84fa8cd7 0x25fe227859e92fb 0x248a317c6f30c5d 0x10f2491c2e50192)) (q (w 0xb041844981881a 0x261612c83369307 0xc2a496c2f31259 0xd7421949878442) (w 0x1714488841c9313 0x1224491498b86c6 0x263637986b09247 0x263e14d858709ed))) (q (q (w 0x122441d89110b81 0x15da4c8c2e50192 0x23a4c9c57b0792 0x161427f42418482) (w 0x112c2ce49958872 0x164410d82a0932f 0xd224ccc21f0b96 0x122420f499b84ca)) (q (w 0x5040a1886a933b 0x26864a8811e933f 0x166a4d1c4510b39 0x81419549a58a46) (w 0xc08c49a78406 0x88444349a9800a 0x26ae4d481bf037a 0x10824d6c8e90739)))) (q (q (q (w 0x1ad24d7c0bd1342 0x26c62df88c7918e 0xa1449ec93d1241 0x26d6209843a9367) (w 0x26de1b188510841 0x47a4dcc1150f7d 0xc8c2eb49bb81f6 0x26fe269881a937b)) (q (w 0x270617b88131259 0xba617482f90415 0x47a4e1c26f0415 0x23fc210495d92ba) (w 0x24a649485c0938b 0x81414381bd0541 0x272637486be938f 0x272e024804b0565))) (q (q (w 0x248405380270f7d 0xe624e6c2850546 0x148c2d049cf9272 0x274e416839893a3) (w 0xde441d88490871 0x7c15249d5880a 0x22824ebc0e3027a 0x228606482e50912)) (q (w 0xd241a5832105d1 0x82c17488fc93b3 0x23f64ec826f04ca 0x170a4edc2651259) (w 0x1ad24eec4231222 0x1ab435c46b58dc2 0x278644a84f493bf 0x172a4f1c14302b9))))))) (q (q (q (q (q (q (w 0x1b5c36149e58a7a 0x1a3e4e4868e8d87 0x13924e4c3f509d1 0x18bc35e49e7892a) (w 0x27a61b985168c5f 0xc8c2ea8509055d 0x25f64be86948a13 0x228634986531141)) (q (w 0x27ae0e180fb0565 0x4da4f6c6d70d6d 0x261a00ec13b003a 0x261e15282a3057a) (w 0xa8a4f7c2390691 0x2cc2e689f18b22 0x27ce20e842108da 0x6842c889e509f5))) (q (q (w 0x270a4f2c2a90546 0xd141a5831d0642 0x161c32a829c9387 0x1adc34a88fb0d5a) (w 0x122406486d7083a 0x1a560d483631142 0x82a35bc1d7055d 0xc8c15749f5863a)) (q (w 0x27e626e843c93ef 0x1a624fdc4451301 0xd8c21c84f9131a 0x222234cc4ef06f2) (w 0x10428948898476 0xaa41438888931b 0x10ba4fec34b0546 0x155c2e949ff81ce)))) (q (q (q (w 0x280e20689fe9403 0xc7c1a4823d0ba9 0x17ae2f58000940b 0x5740af8075133d) (w 0x281e02e839c80eb 0x27be19089ef055d 0x24b2504c1d90565 0x282e1a583490642)) (q (w 0x572506c2bd0655 0x1b8430d817782ee 0xca444e461b8d22 0x227612182ae8d23) (w 0x283e2d583290baa 0xa14411823f0565 0x16bc509c20b1423 0x208c5088a0c942b))) (q (q (w 0x24fe49f82a4941b 0x19924a3c9470731 0x8e415a46658cce 0x28663488822942f) (w 0x140a50dc4010141 0xa8a50ec37909de 0x208a506c285141a 0x283c1774a1f8646)) (q (w 0x24242ea4a21850a 0x277e4ef86169447 0x165a4d0c9a10849 0x19ac1cc40ab8156) (w 0x28741b1866b8d7a 0x2400180f28d7b 0x289e02382ae944b 0x10b2360c6e10d81))))) (q (q (q (q (w 0xc844cd46e1893e 0x266e17d82eb0416 0x28a617d82eb0415 0xc32515c0c91339) (w 0x258a186c2030412 0x175211eca29047a 0x285c1a44a2d8b22 0x842174a178642)) (q (w 0x18863338620945f 0x24224bec97d0839 0x28c62ec85d70abe 0x276e50589db1385) (w 0x27f42c885350b95 0x27f617b83450546 0x6f2505c3631001 0x902111c0230446))) (q (q (w 0x14ec2da42418086 0x159e29b85668b6b 0x13c21c7c357071d 0xd5c1c6435b86b6) (w 0xdbe1aa836e871b 0x15321b8c35506e1 0x112450144f18a6a 0x151629685448a9b)) (q (w 0x72a2a1c52d0a85 0x66c0e641cb8336 0xa0e0ce8282839b 0x6c21c1c34f0705) (w 0x14bc2aa41b18332 0x6ce0cc81b28aab 0x2662501c51b1439 0x81c48149998602)))) (q (q (q (w 0x17a62f48000840f 0x22f0c5e10001 0x17d400c40018bce 0xe62fc80388033) (w 0x8022f3c63b0401 0x191411b42018c7a 0xa0e3258282846f 0xe8a15dc6590575)) (q (w 0x19e41d145f58cee 0x18ee33e83a28bf3 0xe8a31ec67f0745 0x1a0c1e243a38d02) (w 0x191636d858a878b 0xe22c5c6dd0b15 0x1bcc15d40398de6 0x191637486448577))) (q (q (w 0x1812301c6d70c05 0x1ab430b46058d5a 0xf1635683c48c2f 0x181a30fc6670c3d) (w 0x199c00c46078cce 0x179e37185e68033 0x17822fac6e30be9 0x1b9410045e18dca)) (q (w 0x17e637285f88403 0x18a2312c6df0c49 0x1b5400046298dbe 0x18ee36a863a8003) (w 0x17a2306c6a50c19 0x1a9431e45e98d4a 0x18b632d862c8c7b 0x3a300c65b0c01)))))) (q (q (q (q (q (w 0xd6400743a98752 0xd561aa800e86b3 0x3a325c747001d 0xe9c007435786ae) (w 0xebe1d7800e874f 0x3a32cc761001d 0x1eac007465b8f6e 0x19de3c9800e8ccf)) (q (w 0x3a33cc7c3001d 0x1eec007467d8f5e 0x1a06388800e8cff 0x3a341c7b3001d) (w 0x1cbc00746a58ef6 0x3600683b0801f 0xec2003c0070761 0xce411e400b8016))) (q (q (w 0xec61728694847b 0x263a34ac51b0d31 0x42c33b46998352 0x6a427d46ad821e) (w 0x6a443f82968dab 0xb6416d873c8daf 0x9fc13e86568db7 0xa7c14c81a70dbb)) (q (w 0x24fc00f81bc8dbf 0x209c36b46e3854a 0x343df46d79116 0x1b9640780070016) (w 0x1ba6087810b0f7d 0x2752289c1d50a25 0x3241728a2b0c36 0xa8a30dc489080a)))) (q (q (q (w 0x16442d9893f0616 0x1bce34882b08617 0x1c4606a80e50cb1 0x14b410a83bf10d5) (w 0x1e12397c4f709f2 0xd8c401474786f2 0xa140dc82a48ec3 0x1e4e1fa84e08ef7)) (q (w 0x7dc15783271111 0x155c292883303f2 0xc941a447ab83aa 0xa5a11eca29047a) (w 0x9b44fa4325913e 0x1ebe1a5834504c6 0x98c3d9c3210691 0x10c23d7c7af1452))) (q (q (w 0x8f41a247b786ba 0x8ec1228096847b 0xa1c01382a0848b 0x8ec10587bb938e) (w 0x27f41a583451332 0x102420388e08f87 0x240e05e8424913f 0x49c4c7c9510849)) (q (w 0x11f44fac0bd138f 0x238e471839c943b 0x161415481a109f1 0x209c212841d0166) (w 0x22e414c4a2b90a6 0x220a45cc88b10a6 0x220e2e785cd043e 0x16722f2c9250bc9))))) (q (q (q (q (w 0x72432b4925888e 0x16ac2eb4a33838e 0x1f0e17b87c2946b 0xa8c01382250379) (w 0x173c2e685910542 0xa1c3dd82a2946f 0x9b4131820a8f77 0x28e62c7843e84db)) (q (w 0x78e0cd819903c5 0x1c0251dc46f0745 0x1072136c80f04da 0x3f40904a3d88de) (w 0x6841534a3f816e 0x290e1428a418166 0x7a2522c5af0b99 0x18cc30981271482))) (q (q (w 0x182e000860a948f 0x19da524c0ef0859 0x292e003800b001a 0x293602f83630739) (w 0x293e02781010249 0x136a528c1a11241 0x14cc2de4a5388f6 0x295e2d485c094ab)) (q (w 0x23824dcc1171371 0xa141534a598202 0x49401981e494b7 0x297631c8619009e) (w 0x14b42fa86c90a89 0x29860d081e494bf 0x97612e85e70c8d 0x1512323c5f50d09)))) (q (q (q (w 0x5c0934685842a 0x298e29884f6802f 0xc8c1a182f31461 0x29562968a5494cb) (w 0x299e0cd819903c9 0x1aca534c2110b89 0x295a535c53f06d2 0x182c0674a6d85a2)) (q (w 0x29be01a85028c17 0x29c602a80c1024d 0xf6c1eec3dd09fd 0x5e02a801694e7) (w 0x29d617b82f50e79 0x29ba53bc2f7110d 0x155c2bd4a6f8066 0x29ee27784f494f3))) (q (q (w 0xd0a53ec2f71241 0x16442e64a7f8646 0x190c3674a81854e 0x1732342c52d0d0a) (w 0x10342184a839442 0x2a1e29e85c8950b 0x298a544c05f0735 0x28c3054a638a5a)) (q (w 0x189c18882009517 0x13bc2dd81cd0666 0x5c0f284f909f6 0x49a100ca6300aa) (w 0xc441994a8d80be 0xfc41ce4a8f85a2 0x2a4e0eb82b69523 0x13c52e8a41024d)))))))) (q (q (q (q (q (q (q (w 0x2c32d404f8c32 0x29a2520c007001a 0x1540f44a5d842a 0xc5419a4a698356) (w 0x49c0198a8a952b 0xce0f181e7024a 0x7a20f1c6170241 0x1452545c12712aa)) (q (w 0x290c0f44a978aae 0x140aa4a43824e 0x2a6611181bd02e2 0x2a6e20680ed0861) (w 0x290a54eca690065 0x292a521c6190c72 0x131c3ec4a4b8f42 0xed41dc86b2953f))) (q (q (w 0x2a8e25d83a29543 0x2182552c55d11b9 0x82a553c3010a92 0xee44124aa98f76) (w 0x28fc4704825876a 0x238653884bb149e 0x2aae31e86cd0a85 0x29c45278a3f0cad)) (q (w 0x93c3328619151e 0xf5c435465784aa 0x136c25d8a6d104a 0x195c34b86af0de2) (w 0x195e23d8255049e 0x209612782550c81 0x2ab62ad81d70a21 0xc8c532826f1461)))) (q (q (q (w 0x1c005867c94cb 0xd0a557c7e3001a 0x6841004ab18642 0x296c12782550c16) (w 0x19941488a43009e 0x28c33688270c72 0x19d430c8125024e 0x13c16686e6809f)) (q (w 0x19d43328619024a 0x11ec14284d9073a 0x2a72027c05f0906 0xcdc33086130c66) (w 0x1ef43aa804e8403 0x3b454d835d0f46 0x1f9423684830e76 0x13e3ff847b0faa))) (q (q (w 0x49c00b80a3019d 0x17c52688e3024a 0x1abc30c829102ae 0x209430686a90cde) (w 0x136c353882f14da 0x21aa00bc755101a 0x170429f85a7098a 0x5c39d82df0b8a)) (q (w 0x136c353882f14da 0x93c3de880d0eaa 0x212c547401784aa 0x12ec067c86b14da) (w 0x1ef4406875507de 0x5c1eb8255049e 0xca306c7ff0c17 0x29a416f805f149a))))) (q (q (q (q (w 0x186431c866f066e 0x136c35786a90cca 0x33a019c7bd0522 0xcdc19a82dd062a) (w 0x33e47086130cc2 0x291c43586611529 0xa4410082d105ba 0x33c3de880d0eaa)) (q (w 0x20343aa81570976 0xcc1eb82850f7a 0xcdc5238660819f 0xfbc067873b05be) (w 0x1ffc306803300be 0x5c01940cf850a 0x169c0518a58802f 0x1704092812714d2))) (q (q (w 0x198441786130c66 0xcdc02f83ef0cbe 0xb3400b83d70c16 0x1ef44068755019e) (w 0x234c0f340178ffe 0x13c00b4033866a 0x16342ed40178f46 0x28e263881a809f)) (q (w 0x5c067c5210ffd 0x8064dc843c802f 0x16ac55386910bad 0x183620684428c17) (w 0x140a319c8db09b5 0x182c05146e78392 0x5e00b8819101e 0x2aa246dc4070839)))) (q (q (q (w 0x198419948e185de 0x257c0934a438c26 0x296618f8a30948f 0x5e00b8a651035) (w 0x296e30a86710739 0x170a54dc12507e2 0x83c10884f70afe 0x2a764178827042a)) (q (w 0x9bc132831f1445 0x2aa61c285169447 0x5a559c3670731 0xca45184017898e) (w 0xdba55ac2ed05fe 0xf2e216842f0796 0x23e255bc00501b6 0x45c0ed48cd919a))) (q (q (w 0x176441182af0abe 0x249454f4ab9850a 0xb34528872e9577 0x2a3c19a8333049e) (w 0x184430988270cc2 0x1a4449f80b3024e 0x2ae43eb84ef061e 0x182c25d84c50f9e)) (q (w 0x1d243e987a90a46 0x77455d89250b36 0x2cc4e34a51850a 0x29340d084d911ce) (w 0x185431a867103ca 0xabc07d81c3024a 0xd8c29082851046 0xccc499865e89b3)))))) (q (q (q (q (q (w 0x2cc15182cd1577 0x207255ec47b138e 0x277c0934abf898e 0x68405984f91583) (w 0x13bc49082a31587 0x1cf44098809156a 0x14dc3054ab5850a 0x2ad655a8ac591ba)) (q (w 0x23cc18181bd1241 0x23cc263873e91e7 0x2af455a89a7157e 0x1364187859b0a46) (w 0x7745288363143a 0x6f226cc521050a 0x259a528c9211366 0x291c19a4ab581f6))) (q (q (w 0x24fc32b80b3157b 0x182c348830f1002 0x1ff414281dd1572 0x195e3da874f0ff6) (w 0x148c32b84c71005 0x136449287cd0b36 0x28fc53885e289b3 0x17c26c4657949e)) (q (w 0x7140f344d9802e 0x18d453088e6838b 0x49433b861501d2 0x3ec08b81150386) (w 0x293e1428823055e 0x1a44530c4c70f4d 0x11ec4e380b3127e 0x23ca55fc2850f42)))) (q (q (q (w 0x2afc3d2860b134e 0x293c50e872d0f42 0x1e5447f8a1d0e5a 0x13643cd8521124a) (w 0x136600b805f03ba 0x174c305c58d0a21 0x143a479c5230aae 0x155c28585d30b1a)) (q (w 0x2402479c52311e6 0xcca480c48305be 0x12e433d490b9216 0x101c51e4a4f8986) (w 0x2afe469832e947b 0x67c533893b09f1 0x111c216493b8332 0xc0c4474ac7881a))) (q (q (w 0x2b2e4aa81249593 0x184c08e41e783ce 0x2b3e53287d8959b 0x2ae60ee83231571) (w 0xbd44908ac3110d 0x202c50e84ef0e7e 0x2b3c55c88030ec2 0x82a55cc05f0a32)) (q (w 0x2ae2561c26f04ca 0x166c2918925098e 0x3ca26cc01709b2 0x9dc1a54ab982d2) (w 0x212e4258336959f 0xd6a4a4c6131291 0x10541ac435b8a72 0x15d62ae85748a73))))) (q (q (q (q (w 0x2b462a384a91071 0x572569c59b002d 0x2cc37881790c3e 0x168c18585c11202) (w 0x1bca0bcc48305be 0xa14473893f1356 0x1ccc0bc85969203 0x1f8c48080ed084e)) (q (w 0x116414287e70f2e 0x77426b811b0b3a 0x148c1ad801709b2 0x294200bcad3002e) (w 0x5c0bccaa71442 0x5e26c87e303ba 0x109e07682ed0545 0x5c480c4c70fd1))) (q (q (w 0x2994480401789b2 0xe0a00bc4d9002e 0x16c54844d98cd2 0xfac1ed83969357) (w 0x94e1298a9487b7 0x2a461b0853f09e9 0x13fa1e6c3cd06dd 0x1552553c3d907aa)) (q (w 0x73c1574ad38da2 0x20bc498899c95ab 0x85c0d8493190a6 0xdac06084248363) (w 0x143c285851095af 0x2b6616d85be8a17 0x16722dac2c70b69 0x115c2ce4adb889e)))) (q (q (q (w 0x2b7e24f843295bb 0x270a11ec3230479 0x16144ee499b9336 0x228c21149c38afe) (w 0x13d42c086b90847 0x26324e1c9c30b86 0x44c21e498d807e 0xd0c2b5886093bb)) (q (w 0x15ae4b1855f1452 0x76a570c5490b9d 0x143602582430a1a 0x2b8e08988b1087d) (w 0x281617c8a0505d1 0x6f2418c8310b89 0x2b9e1528ae5927e 0x174a4bec36312f9))) (q (q (w 0x27b427c4ae98ad2 0x91c44e4aeb8d26 0x2bb6206843e913b 0x208a577c1c31405) (w 0x2a0a513c285144e 0x22b45014a838b56 0x240e1b1890295e3 0x75c2b28a2d13ed)) (q (w 0x2bce02381da945b 0xd0a57ac21714bd 0x189433d4af7843e 0x1b6636c850295f3) (w 0x17642eb889d1211 0xd8c44b4afb8d22 0x2bfe277851b15fb 0x265243dc44510f5))))))) (q (q (q (q (q (q (w 0x284a4cac82b115a 0x17342e785af044a 0xc744444a139242 0x127c2e74b019242) (w 0x1ebe0c987ae9607 0x1082582c11715d9 0xd8c2124b0791da 0x297652e83369613)) (q (w 0x78c32a4b0b85ba 0xa421641e38532 0x263c09040298856 0x2c3e05d8120961b) (w 0x139a423c453108d 0x15742ec4b118802 0x2c5606482989627 0x145a58bc2fd0b9d))) (q (q (w 0xbf42e645178ac6 0x2c6e1fb84e89633 0x48258ec5f70d75 0x111c21e4b1f82c2) (w 0x2c7e58f84389643 0x10ea591c63103d1 0x96419a4b25870a 0x2ca622b85a0964f)) (q (w 0x2cae36286731231 0x12621d80490879 0x1221c3c3870881 0x1662596c40d088e) (w 0x11c21f4b2f8896 0x2cce1fd84ea9663 0x1382285c5570a15 0x151c1b74b3587d2)))) (q (q (q (w 0x2ce628c859a966f 0x103422480e11109 0x2cf6166888e9677 0x2c259fc58f0091) (w 0x4340698289082a 0x2d0e11d85789683 0x13a21c3c111070d 0x14a42d04b458322)) (q (w 0x2d262098048968f 0x140a5a5c66f0cc1 0x20c0504b4d915a 0x7742954b4f87fe) (w 0x2d4e1c7843a96a3 0x26f25aac4130879 0xa341594b578b56 0x2d6e0ea81f696b3))) (q (q (w 0x16725aec3e909cd 0x11b45434b5f88aa 0xa4c3224a8789ea 0x2d8e19182b496c3) (w 0x13043d68adb0f79 0x2d9456e87b096cb 0x127c2154b658f7a 0x2da624f883896cf)) (q (w 0xa925b5c1d50565 0x1045714b6d81ce 0x9341984ae3807e 0x164c1594b6f861e) (w 0x2bde57b886096e3 0x52620b81490161 0xcca20bc1c30a09 0xfd42ba450585b6))))) (q (q (q (q (w 0x343334575874a 0x2dce3e9800b000e 0x110421e838b0a71 0x14e612f88648717) (w 0xbc42ad82610aed 0x7841cc48658b9e 0x16625baca0306f2 0x22043bb4b7788a2)) (q (w 0x2de605e80c30e5a 0x13fc28182350395 0x2e406585ea96f7 0x2dfe23d893296fb) (w 0x1c005800d0d01 0x104c45a4b818e3e 0x1a444b148b58926 0x8a415e820a9707))) (q (q (w 0x7c25c2c5cd0b92 0xa625c3c0230036 0xb9446446dd8dba 0x113422048c98b4a) (w 0x16444f74b898226 0xc8c1a282e9140a 0x80c1048308940b 0x1a5620286948613)) (q (w 0x16bc1128ab10415 0x17342e78a3703de 0x166c53e859d0852 0x7be3a98a7705ee) (w 0x49405980fb1419 0x2e2e31b8617024e 0x14a43a0805f03ca 0x17440cc819b0a32)))) (q (q (q (w 0x192a5c6c32d0b36 0xbbc4d982a3014e 0x208c51382af039e 0x1d2a5c7c2850ea6) (w 0x2e4e08b8b9189a6 0x1d325c8c9971721 0xca43ac8b91098e 0x29c5c9864a9723)) (q (w 0xbbc4d982850546 0x5e25cac7531722 0xbbc1508691036a 0x2e5e14287531722) (w 0x192c1ad82c70155 0x6d40e981d50416 0x76a055c2850ea6 0x2e5415980ab134a))) (q (q (w 0x26cc1508b970eb2 0x1d4c5c882ef0546 0x4bc55c42c7850a 0x16740f7834b1426) (w 0xa1415189b30ea6 0x284e5c6870683df 0x167422784bf0e95 0x284c5cccadd0e9a)) (q (w 0xb1c00481ef0e8a 0xacc05588e10436 0x26cc1508759172a 0x1d4c5c882ef0546) (w 0x299a055cb97050a 0x5e43a0805f1716 0x14640558b8f0ea6 0x2e6438381ef8b36)))))) (q (q (q (q (q (w 0x1d4c0bc875914ee 0x7ba10dc0ab171e 0x192c38389b305ee 0x167410d80a70252) (w 0x2ae0558823144e 0x214c0f7c3630841 0x10143a781210c22 0x1d2432581170e96)) (q (w 0x2cc07d80ed01d2 0x290c090421b814e 0x1a445c98758858f 0x23865138753036a) (w 0xb7c05980fb058d 0x2ac3ab821b0e4e 0x1842509ca27061e 0x122416f81211262))) (q (q (w 0x284c32580ef0e92 0x2cc053821b0e4e 0x86e07d80ab0eae 0x1d4c5c68afb0eb1) (w 0x86e10d8285127e 0x1d6602f8acb14cd 0x1d62498c95514cd 0x1d6607d859b0a32)) (q (w 0xa8405388e10c95 0x238614289b30546 0x24b44aac32115a9 0x1d143ac874111c2) (w 0x86e14287530436 0x1d3a3acc5290b35 0x66c244805f0ca2 0x2cc39387570332)))) (q (q (q (w 0x208c14282ed130e 0x24b43ac87410156 0x194610d8a110ea6 0x147c1bc8b4d0cb9) (w 0x66c483874b0666 0x24c4093465d833e 0x197428c872780be 0x3bc32581d90ea2)) (q (w 0x1d04328874901b6 0x1d144c380b30eb2 0x1d4c166892d05da 0xa141598a110156) (w 0x2ae10d8823061e 0x1d0428c80b30e4d 0x96455e41eb83d6 0x59404d464b80b2))) (q (q (w 0x7ac2cd4165813e 0x2ac15182a10566 0x1d2a055c21b050a 0x2ac3838adb0982) (w 0x7ac56e874c83d7 0x27fa055c0ab0e0e 0x44c21f41eb88aa 0x10fe08b886e8437)) (q (w 0x13e2055c0ab0ea9 0x67c0cc865186c6 0x1c9e071877a8cbb 0x4623a2c1030245) (w 0xabc16581d3015a 0x1d5e29e84f68ea7 0x21823bdcae30275 0x165415248e18a8e))))) (q (q (q (q (w 0x261e2ab89629263 0x20ea4ffc1b503e5 0xfc426d4a1388f6 0x299e07d84429487) (w 0x1d3245ec3231179 0x1d542ce84510982 0x22bc32e474d8e92 0x148c3a787511406)) (q (w 0xaba55ec5190336 0x2af42cd4b4d8516 0x22aa3a6c7550e9a 0x22544864abd859a) (w 0x2e3625385cc9717 0x142a4c4c0b31311 0x148432e450b8a46 0x2e3e56d87068cbb))) (q (q (w 0x79427c83930a05 0x194c456863513da 0x67c0cc819b0c9a 0x2ac4a087428337) (w 0x197435d85f7171e 0x1d043a6874b0e9e 0x2cc217419f8eb2 0x66c49d829b06ba)) (q (w 0x1c1c3a7875100be 0x241c56d85190a46 0x67c3a4840d088e 0x6640ce87590e82) (w 0x1d343a580ab0e86 0x66608981368157 0x66e0c7840109d1 0x67620684450dc1)))) (q (q (q (w 0x258a0cfc2fd111d 0x2ac3aa43938abe 0x19765b2870e8157 0xc2a383c40d1641) (w 0xeb42ba430b8b56 0x15d62908a4c875b 0x2192387c1831409 0x1407c47418a4a)) (q (w 0x104455b40f581ea 0x1d0e2428a6a81f3 0x28b23a4c3b71541 0x6d453e474b8652) (w 0xc0048ab88e9b 0x2df451d841c8e9f 0xfbc1f58053113e 0x2ac06583970732))) (q (q (w 0x11bc23c83a28ea3 0x219627788ea8eab 0x108246fc05f11bd 0x6bc14d48eb96c2) (w 0x107c448829e9277 0x17242e5846d059a 0x1cb42c888989283 0x226605980bd16f2)) (q (w 0x1cb24b1cadd0f31 0x1c3405e8899094e 0x220244cc79912c6 0x28da4b1c5ad0936) (w 0x1092502c3030eb2 0x248405981a115d6 0x1e6c47f84ef1182 0xc0c28c85230f3a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c2cb4a2d8b36 0x12b451687949477 0x271a502ca0508da 0x2b743864a2d80be) (w 0x12cc26b8899145a 0x1d7450283a50756 0x11b43ca88ff0a52 0x27b45ba84f88967)) (q (w 0x1a3434988ad0ce2 0x28b62778405121a 0x1e644d5807902b5 0x177430084a3028a) (w 0x117c36486cf1496 0x6ac0d28a5f0a8a 0x13d41dc83d506fa 0x27b42ba891909f2))) (q (q (w 0x240c05e86930ce2 0x28b43cb8adb0e1a 0x16dc3c8846d0966 0x1d7428c8a050e5a) (w 0x148c3ce84ef0a52 0x2ac3cd879511fe 0x179c140858a828b 0x168c17785dd045e)) (q (w 0x227c2e485cf0d92 0x6ac0d2853d0a8a 0x13d41dc83d506fa 0x27b42ba891909f2) (w 0x240c34988a30ce2 0x28b43cb8adb0e1a 0x16dc3c8879f0f42 0x13fa0adc0ab09de)))) (q (q (q (w 0xddc2d587a70aa2 0x69429e8a5f0b92 0x27b436184f909ea 0xa0627785b70f22) (w 0x271420289970f2d 0x1e6444c82810d26 0x56c23a847d090e 0x1cb43ca88ff028a)) (q (w 0x14a43ae8519140a 0x5163cd85230f3a 0x1e620adc9250f2d 0x5140ad89a30982) (w 0x2df43aa41458b36 0x56e055890d0842 0xa0620580ff0871 0x102e14d8b1d09f1))) (q (q (w 0x16242e089111339 0xde427f445f8b06 0x290227fc4ef0967 0xc042e7458b8ffa) (w 0x128c2c547a18a92 0x2e14518458b8926 0x172446e855f0452 0x1ff4552858b108a)) (q (w 0xde421c458b8b56 0x281620984429133 0x29060738ae516d9 0x292e22981910279) (w 0x293626384c10fd1 0x29ae1fd84a509cd 0x1a62550c44516cd 0xb742e04ab7904e))))) (q (q (q (q (w 0xf402084409573 0x20a613e882895cb 0x2bae1fe83f7000d 0x267a590c1030249) (w 0x2ac03a499f8156 0x1b7e05586de80eb 0x1cba519c0ab1465 0x2ac2ee472f8156)) (q (w 0x605580008bbb 0x227a2f0c0ab0bc1 0x2ac2f5489f8156 0x178e05585e28bd7) (w 0x19022f4c0ab0bd1 0x2ac32146418156 0x18fe055863e8c87 0x21aa2f3c0ab0bcd))) (q (q (w 0x2ac412486b8156 0x976055825c904b 0x1a1232bc0ab0cad 0x2ac36e46858156) (w 0x2ae0558b7c8dbb 0xcca5b2c3e90af9 0x11243f24b798632 0x115438a4b7d8e42)) (q (w 0x1c4a5becb7d088e 0x1efa5c7c7c9089e 0xaca5c8c0d101ba 0x2d6c419806b0dd2) (w 0x2df45c74b5b83aa 0x2e4e41982b2971f 0x2e563ee81a90ec9 0x16bc15981cf0415)))) (q (q (q (w 0x5540b84b978b22 0x1401380231733 0x18fc31481ca8047 0x2bf62778afc8397) (w 0x34003800b0d05 0x17ac1d14b9b8fe2 0x12bc24d8b80973b 0xfac1ba8396973f)) (q (w 0x2e8e0c383469743 0x2e9620a81150879 0x2e9e0fc801f03e5 0x1cc25d4c5910b91) (w 0x13aa5d5c0c30176 0x248a5d6c191089a 0x13d25d7c9910b06 0x44c15849cf939e))) (q (q (w 0x44c4c04bb18b2a 0x17d434f848c9767 0xe2c1c78440891b 0x80c10483068717) (w 0x2ed608085e28d3f 0x2ede25e84b70cf5 0xad437981cf11e1 0x2ee634885da91e3)) (q (w 0x2e7258ac2d91629 0x134c40b4bbb86be 0x2ef62c388fa902f 0x7a21c6c0410719) (w 0x44c1594bbf8352 0x2f0e2cd880e9783 0x4f23bdc1110ef5 0x48a5e2c13b014e)))))) (q (q (q (q (q (w 0x2bcc1584bc78186 0xd8c5164af3855e 0x292e0728a4a9793 0x17225e5c0e50279) (w 0x4ca29ac5350a76 0x35409c4bcd81ba 0x17c590410d821a 0x29061428a40979f)) (q (w 0x2a825e8c4a109cd 0x10340144aa1881a 0x22c421e4bd3893e 0x2f5614282ae9163) (w 0x14de29b853b0ba5 0x14ee16782d70c85 0x28ca29ac5351025 0x2472409c27d04fe))) (q (q (w 0x178c5274bd788f6 0x2f661b18864949f 0x14d6236847b0a69 0x271a29bc537102d) (w 0x5c02f87890186 0x1c7a3c4c7fd06c6 0x1f4c29a878915b6 0x14dc3f1876f124a)) (q (w 0x14d44cb87f08a6b 0x2f0c29485370fc6 0x12c5984535901e 0x1c7e025838e8a6f) (w 0x28b214ac295066d 0x20ac44c476f8a3e 0x1f4e2f4862a8f13 0x22e23f1c4050839)))) (q (q (q (w 0x24e41cb47f18186 0x244448647fd89ea 0xa5a40bc5bd101f 0x234c0f449118352) (w 0x1141c748d3866e 0x24e61b189c6808b 0x6c627c81b109e9 0xa5a598c0b51739)) (q (w 0xd8c45c4bc384fa 0x11cc46d4bdb8186 0x179c3644bdd86c6 0x1b2651985028bcf) (w 0xcda5efc5e91049 0x9540f44be1904a 0x191c1f941a5834a 0x6ac1b584f88c8f))) (q (q (w 0xe741de84da97c7 0x17843244be587de 0x96e12d805700a2 0x3fe07f81050bd5) (w 0x2c5a082c47909b5 0x10042bc4649894e 0x2f360358bcc97cf 0x2434428c36310a1)) (q (w 0x2fae06585e297d3 0x3fc2f583810871 0x7fc14185fa81ff 0x129c49a41ff8a66) (w 0x19ec1bf83dc8507 0x101400085e303fe 0x1a842474001915a 0xe8424741ff8c76))))) (q (q (q (q (w 0xe862a085be86ff 0x7940f482310399 0x29f401380f287bb 0xdc0f2448f94ee) (w 0x16fe17b8a368a67 0x200231dc2f5110d 0xb6414f46a194ee 0x2ae42a149358352)) (q (w 0x2fb61ba83a29573 0x2e721d0c2dd0741 0x28521bac36506ea 0xc841054a158a6a) (w 0x2e7629a82b1063a 0xf725f7c2850565 0x94431f4bf18c4e 0x68c16b829e97e7))) (q (q (w 0x266e29a899a97eb 0x1a425c1c5351705 0x11cc33d46918a6a 0x95c5f94bf7890a) (w 0x1fac253873684af 0x2f0e16a8bc297e7 0x2fe618883150c7d 0x73619883150399)) (q (w 0xdd2198c39f06fd 0x14ca1bac35f06f6 0xdfe08484390062 0xa7a299c1090871) (w 0x17aa5fdc1a305c2 0xefc2a14bfd84fe 0x14c1cc43bf8b8a 0xdec2994bff86f6)))) (q (q (q (w 0x42c087867886f7 0xc7e29a831e8a67 0x245a105c5350415 0x14d417849178a6a) (w 0xbb629a82ec85e3 0xba2496c5351259 0x14d44ec42e98a6a 0x276e29a89da93b3)) (q (w 0x28a2444c5351111 0x14d41774a298a6a 0x288629a8a2085df 0x1bca50cc5351431) (w 0x14d43d546f38a6a 0x1e29a80068f57 0x220a3e1c5350f85 0x14d400548838a6a))) (q (q (w 0x3629a800c8017 0x2962511c5351445 0x14d42134a598a6a 0x15ae29a856a884f) (w 0x5e2561c5351585 0x14d454141798a6a 0x8f629a823c9507 0x2bea47ec53511f9)) (q (w 0x14d43d74afb8a6a 0x2c0629a8b008f5f 0x2e12387c5350e1d 0x14d429c4b858a6a) (w 0x1d0629a87408a73 0x2ee2575c53515d5 0x14d44784bb98a6a 0x14d629a8b9691e3))))))) (q (q (q (q (q (q (w 0x2e5e0c181910e69 0x1a9231dc63b0e69 0x22745dc46a5800e 0x34005867e9803) (w 0x212444c4c03800e 0x301619183489093 0x1a92603c04d12b9 0xc7a352c00d0016)) (q (w 0x30261a2834b04d2 0x229e45380c9172d 0x1962605c6911461 0xd22606c007001a) (w 0xbec175831f0a72 0x14e43d94c099812 0xbae43382eb1452 0x176a3d9c4ef09ed))) (q (q (w 0xa1e2c8828710da 0x23c4105828b0ea5 0x29be5378b7a8ea7 0xa5a5bdc2db0b89) (w 0xb5c3204c0f8b06 0xb7c3944c11859e 0x1c5c06187809827 0x303e60785c0982b)) (q (w 0x300260bc4ef09f1 0x3243854c018b56 0x1c6260cc90f0e0a 0x30041774c1b8186) (w 0x30061428887127e 0xbfc497869115a9 0x9ac0f8492f850a 0xf41578691036a)))) (q (q (q (w 0x1a441768876983b 0x13043c048778652 0xca41788844983f 0x82a610c5ab0bae) (w 0x21aa611c26104d6 0xbf44334c25862a 0x164445d4c278316 0x97c13487529177)) (q (w 0x23c23a9c3230686 0x152441c48f18d22 0x287c081870c9073 0x40c3854c2981f6) (w 0x6b414b4c299852 0xedc1f94c2b85ae 0x155c1358576985b 0x2c6064c2f8a4a))) (q (q (w 0x30c618e820a981b 0x144a619c47d0e7d 0x144e5b585930a4a 0xa8a2c9c28516d5) (w 0x27c443c48bb9176 0xc8461849f185ee 0x30d60e081f09863 0x17aa5ddc3651775)) (q (w 0x22ea61bc0b70182 0xfd427348bb8606 0x1c8c61387049873 0x2e9c0e081f2984f) (w 0x30ee0c588fc8383 0x219c4ec825f05d1 0x1cec05e872090cf 0x30fe3ac878a987b))))) (q (q (q (q (w 0xabc0e782ed110d 0x21de142881b10ee 0x200c34a89a51015 0x284415780fb0652) (w 0xa8c0d082ed039e 0x3106142887711ce 0x310e0c28457026d 0x1a42620cc41187d)) (q (w 0x311615781f1043a 0x311e39f80bd0e49 0x2bec0598a0d0f8e 0xa14473893f0372) (w 0x1e2a3e3c32d0166 0x1f1c60f8c1915ba 0x1f1e05984d31882 0x1c5a393c7270dd1))) (q (q (w 0x23c2620c735017a 0x26943c24c49927e 0x24fc5ce8a0c9897 0x62c4334c4d850a) (w 0xbd449787a690cf 0x1ab4386492f82ae 0x1e9c3968a19017a 0x1ab44aa892c8d5b)) (q (w 0xa8c49f81b9125e 0x30fc059828511ce 0x1fca356c7c709a6 0xef40ff47c7897e) (w 0x1ffc0d08afc83ff 0xda403b885c877b 0x30741594369890e 0x35c07487bf03a6)))) (q (q (q (w 0x134c40d828510ee 0xa143938c4890bb 0x1ba443787be8e4f 0xa1439380e301a6) (w 0x4c1c080008e4f 0x10e42e2813f0786 0x20ac377815d02be 0x1a3445184cb0c3e)) (q (w 0x12244ce895d0d2e 0x300440c4001880a 0x1ef440384ef0002 0x301a009c0fb0ffe) (w 0x6d440c8c450912 0xabc194869105de 0x101407d801303aa 0xa1462482cd050a))) (q (q (w 0x3ca009c73b110e 0x10d420c80a71352 0x228c2bf885e8703 0x2064244899d0002) (w 0x1ef420282cd05de 0x6d440382a10206 0xe0447885931422 0x1cec39387210026)) (q (w 0x1ab4269881b10ba 0x166a000c759050a 0x461f40138a4e 0xe061c681f88003) (w 0x14421c6c20d10d5 0x125437244398ab6 0xfdc1fe86e48a4f 0x1ab602683988b27)))))) (q (q (q (q (q (w 0x256a393c40109d5 0x243242ec721187a 0x1702424c4051092 0x19433c480f901e) (w 0xbb4154485f80d6 0x22544f9486f81be 0x30dc1d1487793ca 0x225623d895a910f)) (q (w 0x1e143a389d31131 0x24be4f0841c8e8f 0x4924aaca870839 0x296c09249499292) (w 0x274e0c48b10933b 0x2374123c2471709 0x1e2430749e1946a 0x27ce451890c93cb))) (q (q (w 0x24ba293c4a50a4d 0x11642ce492f86c6 0xbe42af891694b7 0x128c352491785d2) (w 0x214c4754a878926 0x101444c86950d36 0x13e2475c4ef06c6 0x209c32284210526)) (q (w 0x308c1c0429390a6 0x144c145883307c6 0x201a1c0c1d516d6 0x144e0e181d51406) (w 0x21aa322c9cb06ad 0x150a600c48508e6 0x16e427a45e78bce 0x13bc1b188eb1092)))) (q (q (q (w 0x101444c869b104e 0x3ec3d588070ffe 0x2064374806b0002 0x301e39084d31036) (w 0x1efc0e983bd03e1 0x2f3409980b301a2 0x201c30d873b030a 0x23c413584050f56)) (q (w 0xd8c3358512877b 0xacc40383790ffe 0x1943df828d16d6 0x41de804d00d6) (w 0x1fcc269881b1032 0x2fe21dec721180e 0x13041de466b8bc6 0x23c65ed87fe877b))) (q (q (w 0x30c16d81210c22 0xef440c80010206 0x13043f94b6b8f46 0x122402d895c979b) (w 0x62c0c9873b0e02 0x10144df8103117a 0x20640008bcd0186 0xcca1dec3bd16d6)) (q (w 0x1d641de4a47948e 0x2dae1938888877b 0x2d92603c4890e09 0x18a45db4b658a7a) (w 0x129c61089be8c53 0x45dbc0c90e76 0x206a60ec7f3077a 0x1ba4269806b0f56))))) (q (q (q (q (w 0x226440385250702 0xd8c210868d1056 0xa7261fc405086a 0x1c82622c8970b0e) (w 0x1b9260ecc1d187e 0x26fa61fc4930946 0x1c843d181911812 0x10844488c449813)) (q (w 0x17ac1b581af1123 0x134408481070746 0x1c0416c83690996 0x10140c2818f0e76) (w 0xaf42e543698f7a 0x9ac61185710a6a 0x31140d081f103ee 0x139c253873b05b2))) (q (q (w 0xe6415a83e9009a 0x22b43388513072e 0x1a5c34686930bee 0x3ec20283630842) (w 0x1fcc6048bb7086e 0x302460e8bb706d2 0x1c841de80010fe6 0x152410543698982)) (q (w 0x1d5221bc5cf06d7 0x1ac3d545138156 0xda43ff45358dd2 0x132c26881fe86d3) (w 0x256c30888530842 0x10140ab81030242 0x30c3de83bd0b6e 0x27820ffc00106d2)))) (q (q (q (w 0x2ede23687ab8b56 0x40c269885d1036 0x46c1de840503fe 0xd0a0ffc4c106d2) (w 0x9cc2a483699862 0x1d4e2d58752877b 0x1fb242ec3bd0b9d 0x209c4aa4c0995ba)) (q (w 0x23ac34d85a310a6 0x13bc1b184051132 0xa4c2d1895491d7 0x1732149c853104e) (w 0x153c46e495585e2 0xd8c14986bf09fe 0x4ca60ec40509de 0xa4c07d866d0d5a))) (q (q (w 0x1014277836311d6 0xd8c14946ad86f2 0xfbc314429389de 0x19b435f839714de) (w 0x8ec44146298526 0x31161a58c23868a 0x31260d483631125 0x1b52627c2fd1719)) (q (w 0x106c2e78c518a7a 0x148c38d4c5388da 0x135c22c4c558b36 0x316621a8c578832) (w 0x62c2538c2313b1 0x306417e8c59182a 0x1672611c59d0522 0x2bf262bc43518ae)))))))) (q (q (q (q (q (q (q (w 0x316638c8afd8352 0x10143848c551846 0x316e1f88a069847 0x302262ec5230ff1) (w 0x308c2cd84bf0a46 0x1ab43f54c5f8eb2 0x2cc25f88a715ba 0x317c3ac8c230522)) (q (w 0x1d9c57e87ea914f 0x317c45384bf15ba 0x229e3ac84051846 0x1c3456e84bf0f31) (w 0x2e3452d48a7914e 0x10d420c8c1905fa 0x21125c6c5ab0522 0x316462a4c2385fa))) (q (q (w 0x10143848725171a 0x288a5c6c8a70eb2 0x1ab4401456d8ada 0x1cfc0c185231016) (w 0x1ab62cd80c90166 0x11b4511cb8b0da9 0xd8c43088450a7a 0xc7c2b285d49717)) (q (w 0xbec17e87391452 0x26943b54c558b56 0x31645c58c5c98b3 0x230a5c5c59b18aa) (w 0x166c43087370ae2 0x15c417e87368ae3 0x10143568b8b183a 0x21822b8c7590192)))) (q (q (q (w 0x15aa356c5ab15d2 0x200a18fc2fb063e 0x1dd4291880b15fa 0x22422b5c59b080a) (w 0x166a448c3630352 0x2ba618f88c38d5a 0x2e343ac85710ad6 0x23fc511456b914e)) (q (w 0x173429e846d0f36 0x1d643ae85ab10c2 0x1a441c94571880a 0x15c4182c30505e2) (w 0x21821c9c0c90e5a 0x1a4c16689ed18a2 0x1e6c47f89c51122 0x15ac3ae87a70726))) (q (q (w 0xe4e3ac8405114e 0x27c42ce84dd08b1 0x21da2b5c70b13fa 0x12fc3c0457186c6) (w 0x21dc2b886a090ef 0x1a8656e85b7080a 0x1a843c785711005 0x21dc3c74571880a)) (q (w 0x2b742b882f70d43 0x1e0c48d8a2c8ae3 0x10642b8856a9123 0x137451b456b886a) (w 0x11642b8c2f70f86 0x229e38584350b3a 0x2b7409787c30d41 0x10642b588a70b3a))))) (q (q (q (q (w 0x15ae57483930eb2 0x15ac0a2c1450eed 0x46c62b43938726 0x161c44b456b8726) (w 0x6a41b18c490d43 0x229e1a68bba8f87 0x1d6a47fc5710b39 0x2bca4e2c59d0ae2)) (q (w 0x200a4f8c2af122a 0x30c2028b570f86 0x1e3a4fec4d30726 0x1d645ab87f711fe) (w 0x23fe4fe856b09a6 0x28a414c827b141d 0x107c2368845059a 0x1844429888b080a))) (q (q (w 0x313c39480bd0242 0x27143b385ab0206 0x15ac47f87750ece 0x15ae1c9875909a6) (w 0x1a6614f8abd0d31 0x2374123846d12b5 0xe4c0618405146a 0x15ac26987a70b56)) (q (w 0x15ac0a283930206 0x24dc09142479672 0x15ae0c8899a8727 0x91c26087210fe6) (w 0x57c03b807491bb 0x1de28d87fe80eb 0x256a47fc5af12c1 0x30c4157495b8206)))) (q (q (q (w 0x27160d487fe92c3 0xd0c4fec74d1861 0xf40374a0f84e6 0x7060e781c09447) (w 0x1f0a49bc937053d 0x10143ff8abd8a42 0x1d4a574c78b0186 0x10d45748771063e)) (q (w 0x1d3c4e6431f8236 0xbdc53b8a1f047a 0x106440d831f109a 0x134c46e811b048e) (w 0x1d3e2a48c2e863f 0x91e18f82470f45 0x10da18fc49b0b99 0x17342c685af155a))) (q (q (w 0x152410e8576886f 0x15242b48b8291bb 0x1a5c30c8956939b 0x1ece28e87b2955b) (w 0x21842a486910bad 0x9f43644ae98b56 0x22b414c858704fe 0x20ec34b868d0bee)) (q (w 0x11b416681a3034e 0x27342e488611282 0x317440183790b56 0x101455e87fb0f6a) (w 0x228c3a846c98a32 0xa4c1bc86b90cda 0x202c40a876117b2 0x30c32e84051006)))))) (q (q (q (q (q (w 0x1ce45e487368527 0x27342e4846d060a 0x32414985ab1186 0x166c29185190d92) (w 0x1b260d4897c8527 0x2102149c4bf0525 0x22443c7846d139a 0x148c149878510ee)) (q (w 0x135c2db859b0a32 0x14f41b987fc8527 0x15dc54b875187d2 0x82c11d823f0af6) (w 0x261c27688dd057a 0x1ff6291850b0aae 0x1c9460c84a71089 0x1ab43fb483b95ba))) (q (q (w 0x30c41d48418b36 0x2af42c588029077 0x20ee20288411076 0x1c6a420c8df0731) (w 0x134c41d48619812 0xcc402e8c2c9077 0xde45168399072e 0x1a8c2cd852310c2)) (q (w 0x19745ff80ab0d16 0x1b5c06180c90cda 0x101429087c306c6 0x200a198c2cd0b6e) (w 0xcc43f5858b09a6 0x2112198c2931076 0x40c54387470ffa 0x134c3c0878f154a)))) (q (q (q (w 0x101456e870b00be 0x1e0c29087811236 0x18a2149c2930662 0x1dac1bc88eb09de) (w 0x10142cd85190a46 0xcc61b1875f0eda 0xd8c0618aad0841 0x1d9c56e8709080a)) (q (w 0xa4c3b4875b0662 0x2e845ff815a8527 0x148420286731146 0x27a41cb415b86c6) (w 0x151447783ef0386 0x2ac2f486cf104a 0x20ac338855906fe 0x126c34686930dca))) (q (q (w 0x223c62985cf121a 0x1cec05c80cb0b6e 0x18dc2028abd0192 0x14f45ec880709da) (w 0xb34615852109f6 0x23ec2c38297059e 0x56c32a83630d72 0x91c0d4880d0f7a)) (q (w 0x10dc18289be82b7 0x15bc2734247894e 0x1c02198c4a70b9e 0x18ac1ee805d1622) (w 0x18c43368bff0bd2 0x14843de82cd0dae 0x2e406583630352 0x56c3f98185094e))))) (q (q (q (q (w 0x30c39080c90e76 0x91c1988405157a 0x1cec0ad87f3030a 0x2af406187210192) (w 0xe5a123c4fd080a 0x2f6435c867316ba 0x614123880706f2 0x1cec0ad87f3094e)) (q (w 0x2af406180c90e42 0x1ffc202852106c6 0x56e149878b0ee2 0x2a2a123c5651705) (w 0x614275429380b2 0xaf4183433188ae 0xdfe2248bb2860f 0x21921eec44517a5))) (q (q (w 0x112408644fb8a3a 0xd461a8889e821b 0x2c0210ac2150d09 0x14845ec43398672) (w 0x117e244845e8acb 0xe021a7c34f06e9 0x146c5ba43758a4a 0x13fe28d84fe8703)) (q (w 0x245a2c5c3630edd 0x784578462985fa 0x7bc57f89470d1a 0xde420288030ec2) (w 0x5e440587750a3e 0x28da0f0c9a502b6 0x782315c303094e 0xdaa0f0c75909a6)))) (q (q (q (w 0xdae2e685cf0b5e 0x16c09342f185e2 0x1a2e25382f08d0b 0x1ffa351c591056d) (w 0x255c308885303de 0x1b3e0f08721080a 0x2d6a3a3c1e1137d 0x261c3748ba716d6)) (q (w 0x201c1ba81d50aae 0x1dbe28c87ff0a36 0x56c36781ff0e8e 0x7860f0880d086a) (w 0x7860f08ac50e8d 0x252203bc077100d 0x10d452d46cf80b2 0x1f0e36b86308e8f))) (q (q (w 0x1fda3fec4351499 0x21863fe883b89a6 0x56a432c4bf1035 0x2246430887782f2) (w 0x6f244fc0670269 0x239c626893f1352 0x7840598435050a 0x89454c48c382b6)) (q (w 0x258c2e78a810b5e 0x1c2405e872891d7 0x224456e88c2922f 0x230e2d58a009123) (w 0x56e0ad81791121 0x2202448c0c90e71 0x220618184a711d6 0x56e0ad8877137d))))))) (q (q (q (q (q (q (w 0x28c3f948778eb2 0x10d429a837491d7 0x146c40380c30e42 0x7fc0f088eb0ffe) (w 0x14d643b880d02b6 0x206a3e3c8770f8d 0x1e2c3e38941958a 0x139a29ac8770a6a)) (q (w 0x7543748ba70ae6 0x129c0c2874106ea 0x7fc21a851900ee 0x14d4064873b101a) (w 0x784061872102b6 0xdd643b878b10ee 0x14d40f080b31175 0x21dc4df437586ea))) (q (q (w 0x56c0ff84350ede 0x21dc1ba8c3d101a 0x1d3c348415b83c2 0x291410541e1930e) (w 0x16342e6437585de 0x1a4446e8ae88a6b 0x25923a0c9870aae 0x1e043a7c05f0352)) (q (w 0x1a623b7c7670fd6 0x1a660d4888b104e 0x21aa3e3c88b156d 0x10444424877849e) (w 0x8c410a488581b2 0xa6c4b88be504fa 0x1f1c31a86710d5e 0x184430a86191116)))) (q (q (q (w 0x6a402f81271516 0xa6e34c85f0842b 0x1f1e3be89a30f01 0x2c5a40fc81f0241) (w 0x61c4ec48bb895a 0x16dc290821491bb 0x1dc4390878b0ffe 0x251e0138432842b)) (q (w 0x1d1210ac9a50429 0x17c29086990c22 0x127c3b8878b0ffe 0x8543f9815b0faa) (w 0xcd210ac9a50e42 0x128c5b94745904a 0x78443249498926 0x1b920f0c2150eb2))) (q (q (w 0x82a4b2c4970952 0x1d643f9423b8476 0x26fa0f0c21503c2 0x56c3ea849f108a) (w 0x206c1878a3492fb 0x25f41668b79058e 0x40c4ab86170cc6 0x8540f080130f46)) (q (w 0x10d43a9886483c3 0xcfc0e047538026 0xbac3a982fb1452 0x1d4e29280130fe6) (w 0x9cc17d81c11451 0x1d4c292849f086e 0x7840ad80130faa 0x129c3984013842a))))) (q (q (q (q (w 0xd9c43f41c1893e 0xa620f0c1af1276 0x1d64390443784fa 0xcda009c2150026) (w 0x83e16b829f041e 0x7a210ac4ad12a9 0x75c178475384b2 0x21fe0c58c4483af)) (q (w 0xe6249dc5e117e1 0xbf443f43b5876a 0xa5614a81e890ff 0x20924aac45113a1) (w 0x274619b83330626 0x12b441c82470429 0xc1444742158b56 0x206c10a873a848f))) (q (q (w 0x1f5400980bb09a6 0x18e414a401382b6 0x1ff43fb42158cca 0xa56269801312aa) (w 0xa543a0c5230e81 0x230c3ec40138026 0x4e009815b09a6 0x1e2a14ac4a90d49)) (q (w 0x125c14a48c38026 0x1e3c3a088c2852b 0x332009c4d30026 0x33632e85dd0c12) (w 0xa5a009c0130e41 0x269400946098b12 0x1d0616686d68027 0x230e229849f09c9)))) (q (q (q (w 0x1a6436b80b30f6d 0x1b5c4c4829e8f6f 0x27a61b78b669313 0x2592468c8d1053d) (w 0xca42d58b85154a 0x28de34c8610945b 0x1c02522cac50f15 0x141e64a8180b6)) (q (w 0x152410e8578950f 0x280c31789709533 0x24de49b81268c5f 0x2c62556c2d90176) (w 0x193c1cd4ab7895a 0x2af60c888c28c9f 0x14f4218835d0da9 0x1d5c2e44ae98b1e))) (q (q (w 0x1edc488858f0b0e 0x1d5e0d48827093e 0xb345818ae90b99 0x127c34c80b30eae) (w 0x2c7414f4757904e 0x1d5e44587568f6f 0x6f241bc167106d 0xbdc1428a7d127a)) (q (w 0x29040158b6c94fb 0x114c4238adf0b2a 0x2a0a423c49f01ce 0x28a41b54adf893e) (w 0x125c2548b9a86d7 0x26a45118c348953 0x1ebc61881cf1136 0x27a2511c20304e6)))))) (q (q (q (q (q (w 0x3c24f4c49f0052 0x2ec14d4ae9814e 0x1c5c17e805f0e6a 0x80c6188b5f0686) (w 0x2bc63b3836b04ca 0x49a57ec1a91559 0x27345b44b018176 0x2c7626087ca939b)) (q (w 0xdd259cc5891131 0x25244f043758f42 0x1a423d0c5ab154a 0xfac1d149e1920a) (w 0xfac31e4b5b87de 0xfbc24084da96bb 0x2d9e12783348903 0x6843a9c05d0ea5))) (q (q (w 0xc5e18b8b6696d3 0x24425b3c2670415 0x89c1054b6b8b12 0x31606281e096eb) (w 0x20120f0c8390d21 0x2b4a41cc52f09fe 0x13fc50185f9046a 0xbdc50744ff9072)) (q (w 0x24ae1bc892a9073 0x1654514833b15a9 0x288e511836a941f 0x2aca3e9c7d314dd) (w 0x8241ba4ab380ae 0xdd60ea8bd48413 0x14aa569c97b1799 0x1fb2569cad316be)))) (q (q (q (w 0x2d5c3fe4ad58ffa 0x1e623fec7670eba 0x1cba5c1c4c116ae 0x184413e88270992) (w 0x2ec580876f1516 0x12b4254873507a6 0x17c31781c715e2 0x1fdc38b84ef0352)) (q (w 0x1ec43f587f30f32 0x1ff4569851f0982 0x307c5c18ad51706 0x12a625687aa838f) (w 0x1c5c02f8afd0e6a 0x2b4c26087eb0ece 0x71e60f8861038e 0x1e8a317cb5f0ee1))) (q (q (w 0x174591472f9346 0x1c040d4875704b2 0x1cbc5af876f8ffe 0x230c0c7862f0a3e) (w 0x268c390462f957a 0x1dc2317c1c70c5e 0x18445e7472f9346 0x268c3ff87570ffb)) (q (w 0x18bc0e3872f0a3e 0x18bc4d188068c5f 0x268c3c5462f838e 0x20ea0e3c1c70c5e) (w 0x18be0e384c102f2 0x268c0e38ac5137d 0x28b44c341c78c5e 0x26943f981c710ca))))) (q (q (q (q (w 0x1b5c2ef462f838e 0x18bc4aa81c68bbf 0x211c3b7878a8eaf 0x2af446187a3031e) (w 0x1dbe3b887ff0a42 0x25f41668b791281 0x1e8c5e786170cc6 0x1dbc00987210ee2)) (q (w 0x16fc3178757038e 0x127c0e3876f0026 0x242a0e3c7570c5e 0x162444b462f85b6) (w 0x6a429083630816 0x1d643b687fb0edf 0x14c449287d10186 0x11ec54188108a63))) (q (q (w 0x2c243fd484788da 0x216c57d893f0166 0x211c1428a550dd6 0x166c51086ac908f) (w 0x2184423881090c3 0x1e1c2ce84470fa2 0x20344cb87ef0a62 0x10ea298c8150fc2)) (q (w 0x1c7240ac40d088a 0x2b6c40645318a62 0x2032298c7e10a62 0xc6431748478896) (w 0x211c2ce880c8c5f 0x131c3f748478fc2 0x1034223843a90cb 0x235646a841e912f)))) (q (q (q (w 0x6a442188af14c5 0x2192485c52f0a3a 0x332298c531108e 0x178c33d8bf708ee) (w 0xf0c03c40cd8cba 0xb9e1738ac290cb 0x2b41608163029d 0x25560898b549283)) (q (w 0x139445a81630b99 0xd0a0b1c4930b5a 0x53c2e7831d0ae6 0x22d45aa80ad1282) (w 0x124c272818b09c2 0x13842728401032a 0x16820b1c1630926 0x124c2e4856f8ade))) (q (q (w 0x13840b187e50b5a 0x1f920b1c15b0926 0x58c4aa85738b3a 0xb04054416382b6) (w 0x16b420786e108d6 0x15bc27040a98926 0x173405487d50b92 0x58c24984e50b5a)) (q (w 0x3f408085ea8153 0x2c1c3c141638746 0xb042e6440f9236 0x82a0a7c5ad029e) (w 0x2b82160cc311526 0xe3c160846b85f6 0x2b40a680af0886 0x62c057c14f0012)))))))))) (q (q (q (q (q (w 0x104c45a84930756 0x104c1d580ae829b 0xd1a057c493116a 0x52c56185491862) (w 0x22d405782fd0c92 0x56c3bf40af829a 0x2f6c3ee414b8efa 0x1f2416681270c22)) (q (w 0x16c3f289a30b9a 0x1ccc37d87150176 0x2bc24988790efe 0x2be0c881930b5a) (w 0x2ba0a6c7c70f15 0x268c3ec414f89a6 0x2bc0ad814f1036 0x2c644cd85ad137a))) (q (q (w 0x288a057c5ad0926 0x28da0a7c49f1072 0x53c3b889570a3a 0x4c0a688070176) (w 0x62c39d849f086a 0x266c39084d70ffe 0x14e41a142c19346 0xbdc4fe85af068f)) (q (w 0xb042b7c8790b7e 0x16743ea42c1893e 0x192616088390ae2 0x167408e84dd146d) (w 0x1d8c3ea80590a3a 0x1f3408181930df2 0x53405d80130f9e 0x62c39884d70c92)))) (q (q (q (w 0x53616087131336 0xb040a687590fa9 0x1f245d2848e829b 0x18ac2df8571093e) (w 0xf3458142c1829a 0x2e7417d87d51542 0xa340028997022a 0x1f244d187e4879b)) (q (w 0x1f521e6c14d079a 0x534324c7c9132e 0xf7407886e08f8f 0x1f94370c40d088a) (w 0x1f1c24f89a310fe 0xb06160814d079a 0x17c4b8823103d1 0x53c16042318352))) (q (q (w 0x219c5d286e0829f 0xb040a784451072 0x123c08a8b9c829f 0x1922160c2850e9a) (w 0x54a0a6c14d029e 0x45415880b1063a 0x21720a7c28d082a 0xf36175843d09ba)) (q (w 0xf342c783bd0b95 0xf3617582b10676 0x123e19d889b1451 0x165424789f90b99) (w 0xf3617583cd0b22 0xaae14582ab068d 0xb2e1a182cb0a71 0x10ec2cb850706b5))))) (q (q (q (q (w 0xd1c201895c868f 0x8940f981f1009a 0xb2c618833d055a 0x172c2e6846d09ba) (w 0x2bc433815105d6 0x8b2155c2ab01f6 0x10ec1ab81b7170e 0xdac2c784dd0b8e)) (q (w 0xd0c1908c31055a 0xbac15585af0a72 0x53c08b8867121e 0xaae1e680af10ce) (w 0x1c1f283e30495 0x128c26e843b06ae 0x14645d387be8597 0xa6429e840e868f))) (q (q (w 0x141e1b18a7a881f 0x222c4298827081d 0xd1c540811f0c22 0xabc13d82cb1752) (w 0xcfc5148a0f039e 0x45c15582cd0676 0x243c0a783cd01f6 0xbac3d782c101ea)) (q (w 0x53420c80af10ce 0xcfc47f42ab932e 0x22c219ec33d0a72 0x123c2c885cd09ba) (w 0xbac08b843f03a6 0x2e1c1de822c868f 0xf8c2bc43cd836e 0x137c5c08441081f)))) (q (q (q (w 0xef42e784a309ba 0x3d40a78151067a 0x55c0a684190582 0xbac05785b7184e) (w 0x30c41e682ad0556 0xbac0a8833d0686 0x3d40a783470d02 0x55c0a684190582)) (q (w 0x2bc2db82ab184e 0x21ac18d817e879b 0x6b42438475133e 0x17dc30f829d00ea) (w 0xf4c04386bb0c42 0x1c6c5c0824b0a0e 0x14942a385690e32 0x2ea413d85190a7a))) (q (q (w 0xb2c07d82af174e 0x283c247822f039e 0xf34166833b1452 0x1c9432e815b108e) (w 0x1ebc37a8c1916ae 0xbac0a8833d0e16 0x3d40a783470d02 0x55c0a684190582)) (w 0x2bc2db82ab184e 0xeb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,761165517469425716),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1139537711398584407),(11,815204864639705113),(12,130868728892618215167950853),(14,972865490711134341),(17,66498963705999737574629509),(20,990910679573217413),(25,31434469665959508711882760),(28,124824173590529663033212935),(34,126457663250575),(36,118761685926023),(39,140203706310846),(58,9335065929423644860568),(59,16644882537),(81,17047683169),(84,139103322202328),(85,15089819494550180372486),(98,107605761608481291773386757),(102,20771337599837721755763337266649415684),(103,16643858473),(124,118761551470739),(127,8296352310013454361379438493581316),(130,1585320400853270605),(134,968391028141875336),(162,1139547607807819828),(164,8080475631340185878675),(165,1139528367697461300),(166,1139534413736116308),(173,16979255381),(176,2810137),(177,262470492037476332790977060868),(178,62870636581021727692275848),(187,10478164998020038582292),(188,140204712566952),(204,972895727750684820),(205,123709554892945),(206,1139534415213011092),(207,139101979811997),(210,89464348029149190027550728),(216,7221260807318735326679160785797124),(217,10773348923201055662084),(224,1139534415614607388),(226,89464347790448513903558663),(227,139102516478039),(229,32038674249289998237229062),(230,792370484953813609180878397446),(235,1139537714083061917),(240,140204712886463),(241,2213848007114865426452),(243,31433842382079911780335624),(245,9187437930889862357145),(247,1531279404348096532),(255,9150346227178059522133),(256,1117011469273809028),(259,8781695134059420057773),(260,139102986395829),(261,12483674284),(263,11807303351597028188180),(266,1072087508490764745174706987016),(269,972895731106496665),(273,11275640973),(280,89464348029142593092001817),(283,126941269622481847775969294),(285,105015844151468),(286,140204712665248),(288,13825794191),(290,7047444454062500708488),(291,140204712763549),(297,175926222905361),(299,14610298719827592028177),(301,1338760365869130634451910846971913),(302,32038895664264827462058000),(310,1116998822943662096),(320,1540278906014343187),(321,9335065910730000933012),(323,1148522370732286124),(329,31433842382078812268691473),(330,9335047913926496256052),(333,5131994354776955975576179978698760),(349,124826092160020613624643610),(355,2398355985746165415956),(371,106115557138609),(372,106115557081245),(374,103915996954781),(375,139100905971886),(376,139102986289309),(386,140204712632477),(387,7084410015749225414812),(388,1135012671898681519),(389,9408969986663605567636),(390,1135011022027219100),(395,1441221704109383721),(399,1139548159376588957),(402,2398346974700297912356),(408,9187491979583754051737),(412,106115691356337),(423,32039855025580842439712786),(424,32039670540121858879045636),(426,108311694327940),(427,109411205955716),(428,116008275722372),(429,1884387),(436,106115489988780),(437,139102986444974),(439,13691822212),(440,14228693124),(442,127006345175209),(445,188022327492615),(447,14430150809),(448,886464203846024866999950450725),(449,12027736550504854511622),(451,972895730904801415),(453,7969961827022176043140),(454,428359293447726618612752400430),(455,126457663250566),(457,1391626030229389320),(464,14020088513049668362285),(465,15053020595190753755202),(467,112709740839044),(468,113809252466820),(470,1148556459015676111),(471,120406322233476),(472,37782658488111102899331101),(474,12101532531250101272584),(478,1139541010806177961),(479,940944446718610369150523506732),(482,129661279064764051601522700),(485,972894631594459268),(493,1477237858892374084),(494,1139534415213011077),(517,257522057164172478927826354196),(519,1062963875161890992),(523,13208620918393862373446),(529,15827720793143261036564),(531,959366238379032733),(539,1387141674538803220),(540,1044962122311000230),(559,4612068857384486019092),(565,139102986444973),(576,193520556679197),(582,2150173130585465956269840052797468),(596,140204712829085),(601,13208364209916567371863),(620,15053002578593220976646),(632,138554371571884),(637,13134545706772720951337),(639,59487618077575848663061454480952885314),(642,1441220604597878837),(643,13134568226422474448981),(644,9408965505607322312882),(645,140204444541154),(646,131404995559591),(649,2150175606465360032561456377667590),(651,9408879933364501004454),(659,1117016417478754461),(664,876630),(665,1134991228871409788),(666,139103456428220),(667,972895731106242695),(668,106115355779241),(669,15089914069593136472110),(673,1639370194458083372),(674,1639378441399271468),(678,968391031027835033),(682,1648386740299874350),(690,13134545706773861802025),(691,1144045712428351662),(693,139103321989273),(694,140203370487985),(695,139102986444981),(696,9335065930523156586664),(697,14497267798),(698,12101519022650443505689),(709,3800484193329906098217),(713,1117016417277452433),(730,1144052860663316671),(735,1139531664957284520),(750,1751936540138848260),(751,257522056057354327554863267881),(752,1769950938648330244),(753,1787965337157812228),(754,4612100396326377136148),(755,32947139744644019507281964),(756,1823994134176776196),(757,1842008532686258180),(758,9924825742699498405954),(759,15385147558008749203476),(760,228700096462856),(761,11400650838089163833364),(762,14352044320389790793794),(763,3547445),(764,14499618272979467206722),(765,1860053722890649650),(768,3350797),(769,3481873),(770,3514641),(771,3547409),(772,1387154318989631524),(773,1130534363924848806),(774,118211795796118),(777,3449113),(779,3514649),(780,3547417),(781,4612149937023467560989),(782,3514653),(783,3547421),(786,3252517),(788,9408884418820978376861),(789,1139534412930941085),(790,3350823),(791,4686036011753105006645),(793,3837359667078345834504),(794,3481897),(796,3547433),(797,8265010639265696841756),(798,14942340130748496445506),(799,1783483730447679532),(800,1819512527466643500),(801,1842030525603495980),(802,109413353537668),(803,262472305868950137102397882384),(805,2398355975300804935697),(807,3837283093786361249800),(808,13134550210374361849892),(811,14647975849154721423385),(812,756685010740740136),(813,80273342496868),(814,548888),(818,3547457),(819,954843394345042004),(821,262463238002884740209226858500),(823,3449161),(824,3481929),(825,3514697),(827,864771401797632064),(828,1134987379439861884),(829,14610298737421724516418),(830,963850593599782998),(831,1035908187637710950),(832,684627416702812184),(833,1008886589873487968),(834,153933305774097),(837,139103321833629),(839,2941269),(840,17114325164),(842,3800484190580992409622),(844,1032518465439133596883513319444),(847,864795044384989340),(848,257522056684620191652565516308),(849,138001461330070),(850,981897982156111924),(853,3514721),(854,140204712992956),(857,126034501659974905484714052),(858,3449189),(859,127006345150639),(862,257522661737848336671119294472),(864,3449191),(865,3481959),(868,267426484283608800526548246569),(871,19647332181198187853430801),(874,107598382910851808959569961),(875,126034354072493372836585513),(876,12654934865557425012774),(877,1134992872366907445),(878,51177427936563469212387987540404125700),(879,51177427936563469212387987541813526534),(881,815249400364433545),(882,136354073264332),(883,108202698242201285109817351),(884,136349710737540),(889,140199679328406),(899,136903627808918),(903,140200685838489),(904,7859069664260307075112),(911,126457663250599),(915,1013430876934242449),(919,123709353689128),(928,126037490032514844821200937),(929,15385147564608570695757),(930,122113314174702019548758057),(931,1121519466745888855),(932,15385052987366054699085),(933,140203236270255),(935,3726481021160122425364),(936,71636566447463096424087620),(937,10920940901734180749329),(938,123314344747336099095494722),(939,1139547609217957975),(940,2039977),(944,139646433140805),(951,3726683702385613021204),(957,972895727750684807),(964,1860043276791988246),(969,123709823844559),(976,1148557008301621332),(981,17114833116),(983,139103321989265),(985,13134568225872583925796),(987,1607818055877165076),(989,103366643851432),(991,136349240836228),(993,89766579484054497595400233),(1001,487301631484059930168359169164893738811396),(1009,1531274456680013892),(1016,15384967400829514850329),(1022,228704257384473),(1031,37783433323425292444385340),(1033,2150190453584401461496005454520324),(1034,123709488275654),(1035,37783433354955438108090450),(1039,194065480204308),(1040,99517413433477),(1041,12752167062),(1042,14905446628855839596585),(1043,3416421),(1044,11363577188362718978073),(1045,3383639),(1046,2810185),(1047,3416445),(1048,4612172460519632535612),(1049,1071984270166614182),(1050,17114710227),(1051,626468994619299969282652512413),(1053,139653009899607),(1054,11363464594523139842073),(1055,11363568183911840456729),(1056,99137525667173525673771049),(1057,13208364209916567396422),(1058,140204712886460),(1059,15100371030),(1060,3800484193329906098198),(1061,209461327659056),(1062,1148557007965921461),(1063,1544781406935744532),(1064,13134550210373489418276),(1065,3416405),(1066,3579082728199984545812),(1067,2892097),(1068,2398355985748044693524),(1069,3449173),(1071,9297920205609078169724),(1072,140204713124021),(1073,689132662241525788),(1074,9887945740058032709636),(1076,6198795141428650868776),(1077,262470492037476332793191841836),(1078,140203773083820),(1079,815247201072816281),(1080,103366241001619),(1081,117110606307475),(1082,106115624304809),(1083,17614096554156082120668583234478899241),(1085,1013430876867567764),(1086,140200686010518),(1087,1139534415548391581),(1088,9335065910730269368468),(1089,1139531664621707438),(1090,1139529467276009619),(1091,2150158272886700134584116373004294),(1092,105015844151461),(1093,3416373),(1094,139102986543292),(1095,139101979771037),(1096,8486204891529061244949),(1097,25692699239112873404039188),(1098,37782510914158511343714324),(1099,136903627808966),(1100,1540287703248683030),(1102,16040476847),(1103,65287897906426778783719557),(1104,128150748948012475185659933),(1105,3514709),(1106,9297843613625530097688),(1107,32039855016569794759639046),(1108,1044941227764777096),(1109,139102986403949),(1110,3383655),(1111,2941285),(1112,118761685565590),(1113,13171443699621292458022),(1115,1139534415280079053),(1116,15384967400829514850324),(1117,1139540462392582301),(1118,140200685936800),(1119,85838345315539249942134796),(1120,139100368904340),(1121,1139534415078359193),(1122,1044941227764793480),(1123,3121509),(1124,14020097521897922011165),(1125,869298093920936096),(1126,4686035995257544884284),(1127,106115489833105),(1128,1337602078234935316),(1129,31434469656952309457125384),(1130,102770058275970783923052564),(1131,175930383802416),(1132,3837359667078345834564),(1133,1531274456948449348),(1134,106114684526737),(1135,83572547723273),(1136,140204712763580),(1137,3837359667078345818120),(1138,4612235510914415722556),(1139,12148048020),(1140,2793801),(1141,17047683296),(1142,13134568226422340083780),(1143,89464348029142593159110694),(1144,15385701496914625077273),(1145,17114800359),(1146,1139534965237235890),(1147,12544222866021097578525),(1148,1711437685778513980),(1149,13134536697924198768681),(1150,12953321629),(1152,139652338819158),(1153,12544240884268098887705),(1154,130857454665901),(1155,136904768676053),(1156,140204578291884),(1157,3948067158065498464297),(1158,1531279404817883218),(1160,11363649245956354228265),(1161,114860497212360430753120276),(1162,106115489980583),(1163,6198808653876867432469),(1164,12101519014403300991001),(1165,98961751318580),(1166,4612100396326712680473),(1167,175933739245630),(1168,12617949348),(1169,562996686222671901),(1170,16711868629),(1171,475423382946137693177195593753),(1172,37783433282889047305846804),(1173,99135754595085518851350553),(1174,106115557138606),(1175,32644834507279763912695890),(1176,116010624778388),(1177,15385147558010427047996),(1178,93091014645392451370721300),(1179,2213847999418284015624),(1180,3726656680785969577992),(1181,49183545467200383874201322732220628996),(1182,103366241173637),(1183,99517749108884),(1185,10920927384338228887577),(1186,180871340654600),(1187,8117540287062857785477),(1188,9335065932723455115348),(1189,92368640614409),(1190,154487894016080),(1191,3579082725447514095624),(1192,2793753),(1193,12544222866021097775172),(1195,153937466564628),(1196,15975263202941212065817),(1197,3394592769464886042644),(1199,2629913),(1200,106114818867366),(1201,139102919237789),(1202,1139547059999383758),(1203,176473294159880),(1204,2398346971950914674710),(1205,153934379556886),(1206,1878069772278399068),(1207,1261037034399662085),(1208,10920927384338228887560),(1209,62870636653085369849487502),(1210,1711436584052031539),(1211,15790975927630359339028),(1212,137454121820307),(1213,136904768659609),(1215,136904768675993),(1216,118761685950614),(1217,9298023808193998979227),(1218,1441187618913329169),(1220,567642167764628043597491691458048284762148),(1221,37782916814591228576940092),(1222,1044962122310688903),(1223,1265562078530797588),(1224,4612235505416387600413),(1225,130857454641328),(1226,124825649627337670324174870),(1227,16711950551),(1228,139100369068205),(1229,16980123808),(1230,3837283092686849622024),(1231,262466865186185465618499870747),(1232,27808430103887521675116552),(1233,16711950549),(1234,2040039),(1235,139650863194285),(1236,117657945956485),(1237,12101532540045589946385),(1238,1535784652907249672),(1239,25692699239099677586669576),(1240,1607853794636169276),(1241,12617949317),(1242,120411020517574),(1243,107606942200102011332231188),(1244,136353871487108),(1245,1261090910469521416),(1246,17114808513),(1247,17047683159),(1248,869298644079460476),(1249,63140865368410444705342629295335899156),(1250,136342998949925),(1251,3394583752915957219336),(1252,123709555335328),(1253,13356122247),(1254,1148557008838598869),(1255,32644834507279762436161544),(1256,122113314269300151913250857),(1257,123709823361169),(1258,3800443658184345960468),(1259,7969808689242353901701),(1260,106114684551325),(1261,12953493664),(1262,118761685926041),(1263,2924825),(1264,1148548762434142399),(1265,10478165015064549236756),(1266,1265568125979082774),(1267,1013430327178428573),(1268,9335065929974743187660),(1269,11945697303),(1270,3481957),(1271,106114818891936),(1272,8486371573100698812584),(1273,1932099771653857362),(1274,3394583752916225695752),(1275,140200686010534),(1277,123709488275606),(1279,8560104498502420471974),(1280,17114808551),(1281,1612345298226176038),(1282,120410953269398),(1283,12101532530699741241361),(1284,127005539614855),(1285,138546787295301),(1286,1144019870616305812),(1288,12148138134),(1289,12544348973408069525524),(1290,1139548706582134934),(1291,106114617442454),(1292,140199880654998),(1293,8301827554674377588872),(1294,3579051193653321211912),(1295,140200686035094),(1298,954848893111279751),(1299,12752167047),(1301,1032498818955718821412696924228),(1303,7969952822021810364549),(1304,17114316972),(1305,2150190453584585897409895756611588),(1306,17114833086),(1308,1130522268155822230),(1309,137454390231218),(1310,1531277205727518788),(1311,153937332346899),(1312,959366237707772036),(1313,193520556802065),(1314,140204713115700),(1315,2398355985746165399560),(1316,8117540287063797440645),(1317,8301994206003068993669),(1318,17047404641),(1319,314468810091717037653932163076),(1320,103366241124520),(1321,1585335794821406800),(1322,208915598762076),(1323,1711436584052031547),(1324,17114341548),(1325,1121519466880598168),(1326,114859759342597481028878381),(1327,37480722203628425615786028),(1328,139650862424128),(1330,17114341557),(1331,118211594469399),(1332,89464348029139843910148101),(1333,123708816752797),(1334,1711436584052072507),(1335,886453928013460644046087454743),(1336,1261054627659587589),(1337,1612345848116297807),(1338,869298644079050780),(1339,139101174407316),(1340,1148545463832150192),(1341,13134568226422474448964),(1342,1139516820744929448),(1343,140200686092464),(1344,136349105725449),(1346,990910129817288852),(1347,15906414739),(1348,12101532530699875459097),(1349,31433842382078812268691464),(1350,153934379556884),(1351,175930249584699),(1352,13134644787616005505101),(1354,175926222913583),(1355,1148545463832068262),(1356,1139541561568633005),(1357,31435650284589178228449288),(1358,126035128849273411609174061),(1359,139652204601428),(1360,1139534415213011140),(1361,15053020599039044452418),(1362,17114833103),(1363,13208337187768711651407),(1364,8781690634858913194150),(1365,269902968788186869195566759980),(1366,2398315440155648008200),(1367,981902380337037398),(1368,106115489988783),(1369,12101532542244747419653),(1370,176481749901320),(1371,1139548158973976733),(1372,7708216907519667877398570030694465),(1373,37782326446710080351486012),(1375,1337604827618181168),(1376,196264503443464),(1377,12953534641),(1379,1121517267924459668),(1380,139101979713693),(1381,163279154626568),(1382,1896029188494884872),(1383,106115489857681),(1384,140204712829133),(1387,12544240884268098854917),(1388,14020088513050138124341),(1389,16711868569),(1390,16711950489),(1391,1148557008301629621),(1393,972895727280791687),(1394,118761685328007),(1395,815249400364433540),(1396,6641530511650326749316),(1397,1013429776952729733),(1398,972895731307823254),(1399,1612380482732597335),(1401,1035932379846656168),(1402,37480722203628425615786021),(1403,9408978994413220364461),(1404,10810269458237556883522),(1405,17114218668),(1406,30527775260712291088408584),(1407,3800484189481279455252),(1409,1139540463198052540),(1410,972895731307823239),(1412,1531279404817883156),(1413,14020966716625669070893),(1414,3394583752915957235732),(1415,1261037034668236822),(1416,123709823385745),(1417,17114456254),(1418,11363577191111095369757),(1419,1139540462862344349),(1421,1013428677307007121),(1422,123159530102868),(1423,3210102802479491235860),(1424,153937466564616),(1426,1040450275608510671),(1427,1441187619047546897),(1428,136904768757913),(1429,13245217146973293191193),(1430,136903627808903),(1431,136904768757975),(1432,17614096554156082120614521895129235460),(1433,1013430876934611104),(1434,123709823844433),(1435,139104127328388),(1436,1540287703248429078),(1437,1139528917520195737),(1438,139101979516989),(1439,138003206561927),(1440,968373436022988947),(1441,1071986467646464175),(1442,1013428677374386329),(1443,16711876777),(1444,120411020517511),(1445,2695489),(1446,12752216230),(1447,7563957791726800871560),(1448,136355080093737),(1449,8486475169637500305542),(1450,120411020517526),(1451,17114833089),(1452,11141300371),(1453,15053020599039849799746),(1454,122407650382623477678571586),(1455,16711852185),(1456,126035018141776923609833493),(1457,140200685912214),(1458,127555160875089),(1459,102266461061265),(1460,10921215642753537744913),(1461,11363649258601207734313),(1462,959366238378950809),(1463,1441256895997812796),(1464,15235072150),(1465,981901280825409620),(1466,103916332499085),(1467,136904768757973),(1468,175930383802428),(1469,14020088505352482988085),(1470,119311306506264),(1471,15385147560759206117436),(1474,1139548159443722414),(1476,123709488152729),(1479,1121515609998917656),(1480,1116979029519540358),(1481,1071984270166507670),(1482,963862685005815845),(1483,869283249036984348),(1484,544759510679549845812714553484),(1486,106114818867350),(1487,9335047910074916995096),(1489,7121298999746992775313),(1493,954848886466486293),(1494,8302025743298779947161),(1495,562997787881807901),(1496,118211661512857),(1498,14647012045846229434372),(1499,17114832989),(1500,140204511707308),(1502,13134536681430517702697),(1503,89464348029142593159110664),(1504,118209446723737),(1505,1387177408666705956),(1506,972865490711109768),(1507,10330559516384411435016),(1509,7969952794534355206277),(1511,153937466695705),(1512,1013427028106674333),(1515,4612122914324849532953),(1517,15385039467769401614361),(1518,1531292599561445461),(1519,2150098845719447346883892655210500),(1520,122113314174702019414540329),(1521,107598235323386772274356229),(1523,1071986468787191953),(1524,107606942200102011802394660),(1525,119989023840511190087385094),(1526,123314344715807602564980802),(1527,12148064406),(1529,1139532208471277596),(1530,11363487112520941248532),(1531,119688268305299409180672066),(1532,1783483730917580844),(1533,11363433064927097757716),(1534,15089733919010300411908),(1535,12101532534548031938567),(1536,2535563671855448907461402672087084),(1537,1035947774888738918),(1538,140200685994144),(1539,5756068766866458976280),(1540,1121522761320939616),(1541,2089132),(1542,981897982156013608),(1543,114859316620739711664037924),(1544,14905446628856040955950),(1545,6198808639032118452264),(1546,8264952076524132671509),(1547,13134550211474074664996),(1548,810733705034899477),(1549,684602124646391829),(1551,123157382619188),(1552,140204712886429),(1553,1148557007965921437),(1554,2150158270771006118245676999983148),(1556,9408524072568282841111),(1560,12953575596),(1561,9371648620262064889941),(1563,15089819494548301324294),(1564,123709823770784),(1565,15101075613),(1566,1116978479696093205),(1567,1139547060267884750),(1568,8264843990133075779605),(1569,9187491944945446731924),(1571,9371648634557662142485),(1573,136901278089268),(1574,139650124660884),(1581,12101532540045590077457),(1582,136904834859108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756141,get4 s2756141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c043c7590fc9 0x1f7203ac075029a 0x13744cd40af8d32 0x2bc2df877e81eb) (w 0x49c30880f50eca 0x1d9402f859b0a32 0x56c2ce80750e2a 0x29dc3bf40af829a)) (q (w 0x3d60ad80b30186 0x1c5407a80af0fc9 0xdaa057c14d02b6 0xd8c3ff40f58642) (w 0x30f407a846d138e 0x2bc0a689970d16 0x71207ac0590642 0xd7c453886b04a2))) (q (q (w 0x1024203829905a6 0x18d45fd841f0b12 0x184430a888b10a6 0x1cec1e98127138e) (w 0x1ef423684a7187e 0xaba0a7c0c300b2 0xd0c2c88883122a 0x1a643ff41518b9a)) (q (w 0x49c30880af132e 0xbdc3c5417f80b2 0x21fc61e815102fe 0x3d40578997029a) (w 0x29f44cc834282a3 0x5440a7878b05ee 0x1d40a6815b108e 0x2bc4cb870101ea)))) (q (q (q (w 0x265c03a87710f5e 0x1dc439080cf015e 0x1d6057899700ea 0x173c210853d11d9) (w 0x2dca057c853104e 0x1d207acaaf02b6 0xfec35240758ad6 0x341aa8aa0829b)) (q (w 0xff45758b730016 0x5461fd8bac829f 0x5fe2b183850a1d 0x71612a82dd11a5) (w 0x2de2117c0ed10f5 0x2b743e5424b8cbe 0x2b6c3e442518982 0x4bc626425184a2))) (q (q (w 0xafc28442ab8256 0xd1410e820b1212 0xafe191874b0692 0x1ab2160cb711319) (w 0x2afc0f442cb860a 0x23f20f4c25900ba 0xa2c56142d38306 0xc6e2608b8e85d7)) (q (w 0x2a4444c846309fd 0xf5c413882b115a 0x49432786110c1e 0xde428d84ef09fa) (w 0x1d643b1805f067b 0x1c4c3d487a10fae 0x40c2e887cd04a2 0xd121a3c2510e26))))) (q (q (q (q (w 0x10fe0c583cd85d2 0xd1c231c9a50f9d 0x134c3ec4347963a 0x19cc5594347868e) (w 0x2262247ca6f0d8a 0x183c445882b107e 0x137605d81210c22 0x7ba26fc5291151)) (q (w 0xe5a284c76f0b0a 0x15a6553850f86ee 0x110a2b5c0b917d5 0x163c2ae85bf871e) (w 0xe3a2e3c5d70bb2 0x30c284462187be 0x192624884e48a13 0x13d2117c4a1045d))) (q (q (w 0x112c21d468b9156 0x2dc06085e88d5b 0x1b86223842e8d8b 0xac23a5c05f178d) (w 0x1d3619189bd0b22 0x24ba3d0c4a10855 0x27da2bfc5810afe 0x11e1428a1f008e)) (q (w 0x1ebe06980e30cf9 0x19f23e3c0e70545 0x303a033c06700c2 0x16244944839905e) (w 0x17ce2f9829d0b06 0x222c41789751221 0x20e64458838907f 0x1072423c47b1039)))) (q (q (q (w 0x2146429882710a2 0x111c2288a4d0fed 0xfbc23f84da90bb 0x206c42e859c90cf) (w 0xac4a3485d8fb2 0x21ee16d893690f3 0xf8605083e1012d 0x1b82131c26305d1)) (q (w 0x9c370487f881a 0x82a013c40d0056 0x25c2015cb9d0516 0x1a370c05f1596) (w 0x102a24cc4ab0932 0x127459944ab89de 0x29c056816c9107 0x2ec172829e815b))) (q (q (w 0x5cc23381549137 0x5bc4c1817282ab 0x12ae0d484aa82df 0x108416685850d15) (w 0x1a2e42988270fe2 0x18f443588251529 0x136c25d83ef07d6 0x198c3578a6d1616)) (q (w 0x184430b8619105e 0x2ae42de48a988f6 0xfac33d8bdd0b4e 0x214c365847b07de) (w 0x2fe419a48b5905e 0x136c35786651616 0x20bc5368825116a 0x12ec5ad48b588f6)))))) (q (q (q (q (q (w 0x17ac45a86a709b6 0x29c44b581010bd2 0x11ec4548657147e 0x22d62c587849153) (w 0x92404748d38f06 0x23b618c88cc8493 0x148c45a48fd85be 0x63e0c78726916b)) (q (w 0xa52393ca350f19 0x1c9c3c681e1154a 0xa5602f8a1c83c3 0x784393c9970295) (w 0x2a9435248ff8f1a 0x2432257c4af0936 0x2b6c38546a58b12 0xa5648d872b052a))) (q (q (w 0x1df42d58b85095e 0x1e043c681e10296 0xca43ac875b11fe 0x1d5a0a5c78d146a) (w 0x253434241e18eb2 0xc07844af87e2 0x23fe57483ca8eaf 0x52c487c4c70f1d)) (q (w 0x147c59585028297 0xfd40a6491189de 0x1e3420c8726829b 0x1df2393c14b0f02) (w 0x52c3c087271346 0x1df424488b48297 0x1e0c61d89a30e56 0x1dfc0a585290eb6)))) (q (q (q (w 0xe62393c59b132e 0x68432848b586fa 0x175a26fc4df13da 0xd0c1868af30b22) (w 0xc8c4d2827711ba 0x245617c8c0a91bb 0xc8c1a48343032e 0x24a60a585b711ba)) (q (w 0x23cc2c8891513e1 0xbac1a1492f8646 0x157c1748af305d7 0x774191892f0baa) (w 0x29fa497c78b11e6 0x1d6c13985290c52 0x137a497c78b125e 0x240c50e8693009a))) (q (q (w 0x113c277851b0e16 0x246c4798b470f0a 0x265c3c084830f06 0x24943be892f0e56) (w 0xa5226fc78b0296 0x1df426f875b125e 0x1e2c4cb8781124a 0x1e0c28d8c4a852b)) (q (w 0x269446944df8002 0x122426f875b11a7 0x24bc395878b0296 0xa5614a877f0efa) (w 0x166c3ac856d1251 0x1e2c14a845116be 0xa56487878b0b3a 0x1e2c14a87270f01))))) (q (q (q (q (w 0x27641318ace852b 0xa3e14780b084c7 0x1c9e4da8b49071d 0x178a124c3e70491) (w 0x10ea1f3c05700a2 0x225c258472b906a 0x12c61e383ab07be 0x254a479c2771745)) (q (w 0xc41c1490f86be 0x1072018c397073a 0xaca48dc0c106a2 0x2f9a494c28d022a) (w 0x394517427784ee 0x250625d886a925f 0xd5a115c22b09e1 0x225c5968707014e))) (q (q (w 0x1d5e0048756814f 0x111c01480a7158d 0x21b45dc4897881a 0x251e5be842c90db) (w 0x8ee15e821d0475 0xaf638a80bb0e65 0x19aa27fc4fd09fd 0x2ed2335c0fd0202)) (q (w 0x1614205494d81fa 0x23d2205c4210b12 0x45c50448f58826 0x24fc3798a0c92a7) (w 0x259c46b4955850a 0x1c4c0ad871491af 0x1d8c0ad876492bb 0xd06191834092cf)))) (q (q (q (w 0x117e49180c908bd 0x248e3ea815b0fc9 0x7660ec83890a2d 0x21aa1c4c28b1111) (w 0xccc2e282330772 0xee65858a6d066e 0x109228bc1931635 0x127437245c59236)) (q (w 0x127c4a4491b8922 0x86610c88649293 0x1e82432c4a713a5 0xfdc0a747a188a2) (w 0xfde28f892a829f 0x214222fc2e508bd 0x1474255485186c6 0xa4e12c82928957))) (q (q (w 0x1a2a367c2590d9d 0x29541dc468b8186 0x30c429c89fe8773 0xc760ea8375063a) (w 0xdd639180c30f19 0x52229cc5b11401 0x1a445a64149851a 0x242411c85108f1b)) (q (w 0xd6410d42398b1a 0x13ec3f6421b86ae 0x11842e043578fd6 0xfbc08244618b4e) (w 0x24ae2a583d0820b 0x4542df4975810a 0xb9441e45bf8012 0x25f617a8344907b))))))) (q (q (q (q (q (q (w 0x129c27589e7029d 0x14a45bb414f8312 0x56c3e78807038e 0xe3c35649838fbe) (w 0xf242e4858f167e 0xf261d2844b094e 0x260c22584a709c1 0xf243c98c028d5b)) (q (w 0x112c05484a70d5a 0xada1e4c8071306 0xf9c45a46ad822e 0x10242b4867b06a2) (w 0x213c44c4983880e 0x10140f7484f880a 0x26363ac8772930f 0x27da4ccc521177d))) (q (q (w 0x43c15f89ef03b6 0x1dbc2c38892857f 0x108e2c28422936b 0xd2c3dd88890551) (w 0x4644aa488992fa 0xa8c002800314ea 0x1c8c05980bd15ce 0x20224bec14b050a)) (q (w 0x19c41fb89ef934a 0x282c4be89870d26 0x1c8c4c681dd1002 0x1f5c22587e715ba) (w 0x5843a5497d88a2 0x58608184051132 0x200450581a91369 0x1f5c202897d0186)))) (q (q (q (w 0x263422584510fce 0x25623a5cadd0e46 0x14243b786970b0e 0x26da284c0c30352) (w 0x16724acc853104e 0x1a84449474b8e96 0x224e3a588188d43 0xafa4bec9a915cd)) (q (w 0x16741428a1f0256 0x162c4f742bf8b36 0x1fd4169873d08fa 0x206440087731126) (w 0x106421a8a5b0f4a 0x1a524c6c8191126 0x255447380fb0342 0x162c23e873d01be))) (q (q (w 0x2694400880908b2 0x1fd420c84350b3a 0x263419687731126 0x1fd234ac8190296) (w 0x20624c6c893097e 0x12f427f49b58b36 0x1ac42378479115a 0x202440085650b16)) (q (w 0x1a544da8523131a 0x206444987f50f82 0x11e640c87590ee6 0x255234ac853130d) (w 0x2062096c12d0262 0x263623c87d716be 0x14cc497859513ad 0x2482299c137027a))))) (q (q (q (q (w 0x39c299492f9382 0x224e44987f48a67 0x15340108ae500e1 0x14cc0c6898d0fce) (w 0x4e2038c0e70272 0x14ce07380f910be 0x39c299807112a9 0x44c4c687e680e3)) (q (w 0x115440c407180e2 0x34c322407180e2 0x229a299c28501c6 0x109420f84070812) (w 0x11e456d87e68a9b 0x1c640c80710fae 0x260a17dc2fb15ed 0x15d421281ef076e))) (q (q (w 0x1ae445686731146 0xede1b184ef0d62 0x10940f783c106a1 0x12244e3485f86c6) (w 0xca4513867c931b 0x1ccc17680e901ae 0x218405987e7131a 0x6841b188e71242)) (q (w 0x13f429581a90efe 0x23e2295c1dd00be 0xa842f182cd17ee 0x1bbc091827b014a) (w 0x1a3445186190bf6 0x1eb442f83510d2e 0x2962d284ef0fc2 0x15441bb8b2b1085)))) (q (q (q (w 0x2a4405242a18a42 0x1f843d683b70a0e 0x14243bf805f0a42 0x2961b182a109de) (w 0x16141ea8a5f09e9 0x7bc0d285751232 0x214c41386350ce2 0x184430a848708ea)) (q (w 0x15c43cb8127138e 0xd8c29087ad0fce 0x1164284877f00be 0x26340ee84190236) (w 0xd2a150c05f06c6 0x62c17a87bb1586 0x1fa4295859a89eb 0x305c5f181a1014a))) (q (q (w 0x106408d845b0a42 0xd8c48c837d09de 0x84c300807a814b 0xe8c31c8a690526) (w 0x10945ee8019090a 0x1ae41db88a30356 0x24641ea80a50d76 0x17c1b185210aea)) (q (w 0x1f844d287df02ae 0x106408d845b0f5a 0x1e5a00cc05f128a 0x14243bf801909ea) (w 0x106408d81dd08b2 0x6431587e68033 0x46c22c85090efe 0x1cca00cc1dd0832)))))) (q (q (q (q (q (w 0xd4200cc0190542 0x1214323407b97c6 0xbd444440a588e6 0x77400b87db0316) (w 0x1ccc061877f0166 0x25520d5c797017a 0xcb40ee828512fa 0x2cc284877f0236)) (q (w 0xa4e30c805f024e 0x1ccc00b88810fb5 0x2cc06180bd0efe 0x642b942a183ba) (w 0xa863f382a10033 0x14842c28a9100f5 0x178c5fb890c80f7 0x24641ea803500f6))) (q (q (w 0x19d434b86bb0aea 0x2dc06081ab0526 0xa841b187e10f5a 0xdf45488886806b) (w 0x30dc26c407b89de 0x12142c2890c876f 0x9640f344d99522 0x13642fc868707e6)) (q (w 0xf5403d83b7006e 0x1aec2ba891917ba 0xa4c00b86750d2e 0xa8400c81ab006a) (w 0x1eb402f85090efe 0x661b185210fc2 0x238a01ac1d51189 0xfc41b1805d0a42)))) (q (q (q (w 0x14342ed407b8fba 0xf9c1da839a8357 0x155436886d30bf2 0xa4e2d185c083cf) (w 0x1752150c65717f1 0x14e42c6814d13c2 0xcf20a6c50b0aae 0x121440b43b58206)) (q (w 0xdb421943b78a7e 0x136644e8af28867 0x1e3a27ac27116cd 0x536291814d09a6) (w 0x1e143c184d30769 0x17c0a58779029a 0x1d643ad8add0e16 0x5344cb877e829b))) (q (q (w 0x103405383ca829b 0x95442583a0814f 0x11ec3f143a185ba 0x52c23d88d28a17) (w 0x11543be814d0f02 0x14362ce844f0efe 0x1df428684df0eb5 0x167422784550efe)) (q (w 0xfac1bb88d889bf 0x148e454875a8a1b 0x148a295c14d183d 0x1c2c3bc87870eb2) (w 0x1ddc0a6878109be 0x1dfc223877d052a 0x52e0a5859d0a56 0x18fa0a6c3851711))))) (q (q (q (q (w 0x40461b4295849e 0x19ec1f38127024a 0x4142628a3f0746 0x37444f44df8976) (w 0xb7c1dc84da81bb 0x16440d545238906 0x2ec443e8b630886 0x1e2a0d5c3230226)) (q (w 0x15c1ce414b8296 0x1161f280448a57 0xb9e1a282e70691 0x52a2a8c92d0295) (w 0x643e442f785ee 0x15c622286488aab 0x82a2edc47d0fad 0x127421942c38586))) (q (q (w 0xc2e185814a8867 0x23922fcc28516d9 0x214c17288f70b02 0x17ee23d84db0d4e) (w 0x1d644ed82bf0555 0x1f9c23c87d68557 0x18064ed814a857f 0x2b9a315c47b083d)) (q (w 0x11c4d4811901b6 0x27c208cc285143e 0x29940a542eb85d6 0x5560aa816c8c93) (w 0x2a1c5cc416d85f2 0x163c23482c90862 0x1c4391417182e2 0x11ec241873080e3)))) (q (q (q (w 0x11a605f8b308593 0x20a2343c8e90849 0x30444e846d1859e 0x94438946d3862e) (w 0x1d6e22580a88e17 0x1fd22c1c58315b1 0x169431747778e96 0x158c1c2872a8c5f)) (q (w 0xff61fe84ea8ac7 0x271c308846d015d 0xb7432140af824e 0x160e2c182988e57) (w 0x1f744ae85090f91 0x14243ca477992ce 0x222c4c4477d8f36 0x12244fa477f8352))) (q (q (w 0x246461b8bec8f03 0xc8435b478397fe 0x1e164f986548d6f 0x194c4f6847b17d1) (w 0x2b1a3c3c6551146 0x142439b478b895a 0x1eee28488008f1f 0x52a17dc32305f5)) (q (w 0x16143504017802e 0x1e3c382476f8ede 0x1df63be870c8fc7 0x23ea1a3c3470f91) (w 0xa7c4f686550846 0x6a417280c91142 0x6a43b744238912 0xa23b7c3630a42)))))))) (q (q (q (q (q (q (q (w 0x3641e544998932 0x5a06cc4990cee 0x284c23c43cb97ae 0x1184291449982b6) (w 0x13c611484f08a47 0xd6215cc2b910d5 0x18609a80dd00c2 0x37620684470855)) (q (w 0x297209ac5f71079 0x184430b882f0cc6 0xfc42fd42dd85ba 0x316c428866c9003) (w 0xa8e151814a902f 0x1f22414c3630ec5 0x304c3b9483d8ede 0x3bc43c89309087))) (q (q (w 0x210c3ae484b9492 0x1e5c16f87329087 0x15562aa87dc90bf 0x1e5a1fec18907f9) (w 0x153243cc7990896 0x2f5c3e4488190a6 0x207e40f8a52910f 0x222609280b507cd)) (q (w 0x1cb244ec3e70249 0x61425a489f8942 0xeac1d284e109d2 0x10140818b1e874b) (w 0x12d64d2876b06f2 0x2286142893f15f5 0x2cc06188a98296 0xff225ac709096a)))) (q (q (q (w 0x252c54d43fd894a 0xc8c2ec48c58dee 0x52c09a872891a7 0x9ec14282e90d8e) (w 0x153c26c855f0966 0xbac3b584ef11a6 0x2d5c3b989a50646 0x30c4a589c6826b)) (q (w 0x52c46e876708f6 0x29944cb87631052 0x1dcc09a8765124a 0x1b1e3b4851916ae) (w 0x166a17ac2f50295 0x1b1e56d87090d8e 0x1dac3b4851b0269 0x13fa09ac765134a))) (q (q (w 0x27b425e84b71522 0x142c3468693115a 0x13bc28d88290ece 0x1dcc3b1876915ba) (w 0x4d43848b5716be 0x26943b5875f0eca 0x1dd209ac6c70ba2 0x1b1e09a850b898e)) (q (w 0x14f42dd85cf0ee5 0x109428382cd08da 0x146c429882717b6 0x1b1c3b348d38186) (w 0x134c3b246c7932e 0x4d609a87750d8e 0x52a363c9970ec9 0x10431048d9927a))))) (q (q (q (q (w 0x1140408973012e 0x237623083b8812f 0x13d42bc822b0135 0x1dac4d287708457) (w 0x8be117814a91c7 0xb6c076c0ed0295 0x23a63ae85b71086 0xaea496c7f10c21)) (q (w 0xfec45b42bb8282 0x157c5a185d4916f 0x24f656d87089263 0x1d8c09a875d17ae) (w 0x2b5c57c81b0928b 0x252e429882717ba 0x252c30886a709bd 0x20a428d84ef0a1a))) (q (q (w 0x26943b5876d0ebe 0x251456d870908f6 0x24943b483b30ec6 0xf9c4b743b38ee6) (w 0x12f410982b8928b 0x22fc0ae8233096e 0x197c30e8333066e 0xb6c24185ef12ee)) (q (w 0x8ce26087648427 0x37c0a542b98766 0x22fe16d85e48767 0x37c39488430a45) (w 0x1bbc25e88bf0296 0x214c45186650d4e 0x1d7c23d84990d2e 0x2cc09a875d0ee6)))) (q (q (q (w 0x136c1dd815e81bf 0x17bc4bb86a70c3a 0x38439484830426 0x37c3b1886911d2) (w 0x1d743b9876d0ebe 0x1c4206fc0b3026a 0x84e3b1840d0092 0x4445aa83871819)) (q (w 0x52c07180d30cb2 0x113c109847b117e 0x1d743b980df0eca 0x37e05982b9026a) (w 0x592088c8230295 0x1a5c1fc8665123e 0x100c209862b181a 0x272c01f80430886))) (q (q (w 0x2fbc50881db144a 0x26944118285061e 0x249c119875d0166 0x1c2409a876308f6) (w 0x11ec25786f701f6 0x167422380b30ec6 0xae406f87090466 0x2aac4b641658ee6)) (q (w 0x20a41f5861105ba 0x207c0908581080e 0x1d7c0b28895161a 0x4d43ae80b30eda) (w 0x1674223876308f6 0x1dcc06f87090466 0xd7c1f7885481bf 0x111c3b1847b01be)))))) (q (q (q (q (q (w 0x1dcc05982330b3a 0x1dd4450892681bf 0x1d8c09a847b098e 0x37c3b98adb0e12) (w 0x5961d58726826b 0x174a053c447014d 0x12c4462822b0b66 0xf941f180fb09ae)) (q (w 0x29c3b4851b0042 0x3034383840d0876 0x1dac1ae8ac702ca 0x37c09a844710fe) (w 0x1c22010c9a50572 0x4d438380210226 0xa240a540218a16 0x16544258ae6814f))) (q (q (w 0x8ca06fc14b085a 0x26cc0a540218042 0x114c0728432826b 0x1a5c37889128427) (w 0x8ac30f815e8457 0xbfc0a542338912 0x6ee0dd814a8513 0x52a0dac1b50295)) (q (w 0x20840a542a5854a 0xb76179814a8573 0x52a073c0e70295 0xaa40a542a7854e) (w 0x3c614880f08553 0x3da074c0e90295 0x35c0a540f78522 0x34e069814a81af)))) (q (q (q (w 0x52a06dc0db0295 0x3bc0a540e381c6 0x6e60dc814a81df 0x6fa142c2850295) (w 0xc0c0a541bf8522 0xbfe180814a85e7 0x52a180c8c10295 0xbb40a543039242)) (q (w 0xe1e473814a85db 0x52a1ddc93f0295 0x28640a542ef85de 0x101e508814a87cb) (w 0xc3224cc9d70295 0x28ac0a5430d8522 0x12c6371814a895f 0x52a285ca770295))) (q (q (w 0x2b240a5452394a2 0x3e607c814a8b67 0x52a315c84d0295 0x5e40a54427884e) (w 0xce619c814a82f3 0xc2232ccb410295 0x258c0a543098522 0x1bde520814a8dc7)) (q (w 0x52a34fc2910d3d 0xa0c0a54711942a 0x1d765f7814a8507 0x30523b9cc4d0295) (w 0xa1c0a5481f8522 0x20861488c18850f 0x52a31dc63b0295 0x21c40a5482390de))))) (q (q (q (q (w 0x213656f814a9087 0xc1a3e3c7c70295 0x8240a543078522 0x2186430814a8413) (w 0x2ba2009c2910025 0xa440b748698522 0x7ae0f5814a82df 0x23fa437c8730295)) (q (w 0x11c0a548718522 0xdd61488374808f 0x52a439c9550295 0xa443ab431d863a) (w 0x1d5e497814a8523 0x52a096c12d0295 0x17e40a545338a66 0x1c6038814a8bf3))) (q (q (w 0x52a173c2e70295 0x15bc0a547af8f5e 0xaae155814a8adf 0x52a08cc1190295) (w 0x118c3ea414b9096 0xf3650b83cc88c7 0x1772425c1a3053d 0x54a43fc623027e)) (q (w 0xb44395415388ce 0x1cae24a89d288cf 0x225653d88c71385 0x160e445882f0b05) (w 0x2a822e9c5b10ba5 0x228658183dd166e 0x21ca23cc15b08f1 0x2cc15248c18226)))) (q (q (q (w 0x231e61d87f2918b 0x1dc2473c1910c01 0x1c3c39d83b1117a 0x1ffc47389bf0322) (w 0x13043f98479080a 0x30ec4d7873a8763 0x146401a804d0e1f 0x213c3b8880703fe)) (q (w 0x203420283630a12 0x30c08184c10fe6 0xd63ff83b10e42 0x7fc28c831d00ed) (w 0xd8c3874077901a 0x13043f98103080a 0xd403b877100be 0xd63ff83b10e42))) (q (q (w 0x1fca03bc4c70fe5 0x21f440d84c711ce 0x1da0ffc2850226 0x113421e431d889a) (w 0x1dc08987bf082a 0x1efc146887d1036 0x6ac40d43b18226 0x6ae0c887f3098e)) (q (w 0x74c387cb630145 0x44c0c887f30356 0x4cc01f870e8357 0x2420c815701ee) (w 0x3de2908850807f 0xec40d5831d0ef5 0x206c19183cc863b 0x1fcc01f873b063a))))))) (q (q (q (q (q (q (w 0xec40d5877b089a 0x8140b6403f8226 0x5b461883cc82db 0x145c881330036) (w 0x266c18640058006 0x30c401582b51196 0x131c602881a8037 0x2004136416d843a)) (q (w 0x28c11e83411032 0x1cec00d820502da 0x7422687f3000a 0x2062002c03f0226) (w 0x131c40d82fb0bf6 0x1c041f881830e76 0x6e0c887f3031a 0x164426385d51035))) (q (q (w 0xac5ce82b50486 0x6443f9801b1862 0x2352002c113000a 0x1f9200dc88b10a6) (w 0x21da002c035000a 0x19b419a83db0976 0xf042a1402b8cbe 0xd616d85c115b2)) (q (w 0x136c1f784bb0c79 0x5b61b18422807f 0x305a0d5cadd0fc9 0x131c3ed423d93da) (w 0x1bea136c1ab0487 0x1ccc339818118b6 0x20f42b280c90d72 0x2df43ee836310c2)))) (q (q (q (w 0x1f6c08d8573171e 0x9b43f4851f0356 0x1f7c04387650fce 0xa1a136c7e5134a) (w 0x12bc15282dd0676 0x2c242b281a10166 0x19b4429882710a2 0x147c1f88363140e)) (q (w 0xb244d287df0fba 0x6345af86fb0f92 0x1d940d587db0306 0x1bca0c1c7e5010e) (w 0xa14097812b0776 0xfc412412b8b3a 0x177c3c38bc30d4e 0x4ac16d8b95107e))) (q (q (w 0x11ec28f83630a1a 0x1e5c5af87c90fba 0x1f7c3d687e10306 0x6ac3ed87e5134a) (w 0x293413680870eca 0x167201fc1ab0fb6 0x11f403d412b8556 0x18f2097c7e5171e)) (q (w 0x1b4c5398a3d020a 0x199445688a30d56 0x159435d86b10d72 0x1f745c784ef06c6) (w 0x46c3d687e10b3a 0x21c3b281ab0fb6 0x60e3f289a50fbe 0x1dbc06482cb0e65))))) (q (q (q (q (w 0x16745c7859b0fba 0x1f9408d81830fd2 0x1a920c1c0870eca 0x1e1c35c82971146) (w 0x2d7c3e4847b0aca 0x6ac3ed89a50fbe 0x2e543f280870eca 0x60c3f382db0fba)) (q (w 0x26943ef851f010e 0x60e04387650fca 0x2c240c6c1a11189 0x1f6a136c85310a2) (w 0x5e4143c1ab149a 0x5e60c180870fce 0x218c3e48b8f01bd 0x46c236848308f6))) (q (q (w 0x1f9404381ab0fb6 0x1f945af87c881bf 0x12c405380668557 0x1754376829280cf) (w 0x305c2af824513da 0x68411182cd05da 0x19c14282a50546 0x1f7403d83630df6)) (q (w 0x1d9428f80df007e 0x1f944d287df010e 0x5e415581ab0fb6 0x19e14381830766) (w 0x1d7203dc1830509 0x4a43d7809f0086 0x4b457d88a904e2 0x1bec35384db07d2)))) (q (q (q (w 0x1f743e4812f04da 0xfc08d8b5f0b3a 0x1d9428f818301be 0x1f944d287df010e) (w 0x19c3998179065a 0x10e03d81ab0fb6 0x27e584818d0ca1 0x1f245c784990ded)) (q (w 0x1bac42d86b5013e 0x46c3ee84ef11f2 0x147c0c180df007e 0x26943ef80870eca) (w 0x5e4196885f0fca 0x10c3f4807b00ce 0xd1419c834a8087 0x19e0218797007e))) (q (q (w 0x154401f832105cd 0x19e021879700ce 0x32423e82e50bc9 0x1ec4cd87e680f7) (w 0x6ac3ed80670556 0xfe0218797007e 0x1ccc02182d30f2d 0x21d4175403f807e)) (q (w 0x9ec15e874e8087 0x157c26c855105d2 0x19e19187650e2a 0x70c07d86e10231) (w 0x17542c889f70562 0x2694191834300ce 0x15542cd856d0fba 0x1f9438a87590eca)))))) (q (q (q (q (q (w 0x17ba033c797007e 0x1f9203dc2e50906 0x843b840878982 0x1232053c767013f) (w 0xa9a06fc4cd09aa 0x1dc208cc2890376 0x71c3b24129924a 0x1d9c09487710042)) (q (w 0x30c34241298e5e 0x4be56e8770825b 0x1c9a0bcc44d13b9 0xfbc1cb418d8896) (w 0x13541d141ab86be 0x2ebc23c41bb899a 0x26941d5818c838f 0x88e35584de831b))) (q (q (w 0x9161eb82db11b9 0x2dec5bf84f31071 0x9b6417847b05b6 0x30320ddc4670375) (w 0xc14422888f0936 0xa1e3b88021154a 0x2434149c1051305 0x173c384846d15ae)) (q (w 0x1d7c3b682f315b6 0x27c09487631052 0x26943b5851b09de 0x1ac445687690ee2) (w 0xaae35c86ab1146 0x228c20580c31279 0x1dac27784f90d72 0x4a43b18769134a)))) (q (q (q (w 0xaac2a485228597 0x20a427c82cb05e6 0x146c277809f0252 0x1dc44d2876b0ed2) (w 0x27c17983028557 0x41452f42cb8342 0x1a9c35f8a730972 0x4a43b1875f11a6)) (q (w 0x24f43b4851b09de 0x1dd44d2876b0b6e 0x30c149842085cf 0x228c3558adb0e12) (w 0x141c35886b9115a 0xb2c0d781ad05ce 0x20a43af876d0556 0x13bc04f81290ec6))) (q (q (w 0x26943b587690a36 0x24f204fc2870ee2 0x209c60b82cb11a6 0x1dac28d809f0cda) (w 0x20a43b18771134a 0x238a04fc7690252 0x1d9a0d7c7690a36 0x27e3b8809f132e)) (q (w 0x1092143c2f30b9d 0xf9c5fb42938b76 0x10741cc8569016e 0x214c33886c3130e) (w 0x101423c869b0d3a 0x3fa05bc37909de 0xedc1d1862d091e 0x1dd42d284c9099e))))) (q (q (q (q (w 0x2dc44c8281096a 0x6bc56e83790e12 0x11e43af876d1052 0x26943b584ef080a) (w 0x1d9409487630ee2 0x259c0538769013e 0x245a04fc129013e 0x27c094876315ba)) (q (w 0x56c09780a6816f 0x1c2207fc1290ec6 0x1dc405b80ff12b6 0x1224202815b014e) (w 0x1ca4094876308f2 0x2de36380a7813e 0x4a43b18adb122d 0x29e0538765013e))) (q (q (w 0x194410b84bb14bd 0x1a4c1f789ed0a0e 0x14340538b0910aa 0x1d9c010847d0b6e) (w 0x1d7c41481af016e 0x27c39481290ec6 0x1da44d2876b09de 0x128c44640218ee2)) (q (w 0x29e4618922813f 0x2de5d588210e25 0x7bc02b84871305 0x19cc45181271206) (w 0x1ac435c8619115a 0xd8c277851b0d76 0x8f434940ff817a 0x4a658483630a36)))) (q (q (q (w 0x141a097c4c51281 0x11f4382415b8a36 0xb242ed873c835f 0x844d18554847b) (w 0xfc38a82818eb2 0x1ccc18289008557 0x5c02f87dd15fa 0xaac3ed803f0e2a)) (q (w 0xb2442289008593 0x1de457e8733095a 0x1f6c00b81dd00be 0xfc38a87dd0556) (w 0x2fc02a89368593 0xb2e3ac802080ab 0x11ac1b442c98592 0xb243cb836b04ca))) (q (q (w 0x2e5402f893684cb 0xaf43ac82e78042 0x99416682f705fa 0xfc38a82c90f2e) (w 0x314409894284cb 0x209c31a874f05c2 0x18543ee82e71116 0x1f8415e81270c22)) (q (w 0xfc38a805f0f5a 0x26943ef80210a3e 0x10a428540c58e66 0x1e5c062859d08b2) (w 0x99401f82ab0592 0x12b42aa40c58eb2 0x9943ac8021018a 0xe62062c03f0e2a))))))))) (q (q (q (q (q (q (q (q (w 0xaae0298265806e 0x2bb215ec0670fd1 0x7ec01040418082 0x9ce139802083f7) (w 0x205a0ffc1ff007d 0x7fa164c52106c6 0xa8a0ffc03f15b6 0x1c2c3ea42a38b22)) (q (w 0x1fcc26081fe85c3 0x82095c8e70256 0x14a4010406580ca 0x26942608c0883ff) (w 0xba62b68b2885cf 0x12244ea80fb0e99 0xb9e173812b0192 0x301217dc2d30e69))) (q (q (w 0xb9c5cb82fb05d2 0x2b7417d42e78982 0xb4c25f873e85d3 0x1fda174c2e905ce) (w 0x16944c842fb95ba 0xba409582e705f6 0x13fc29f850685f7 0x197425b88030a36)) (q (w 0x1a4c4f688ad0236 0x1bbc464880b097a 0x1a3417389a51146 0x101409582e911ee) (w 0x6a416442e785f6 0x546252815085d3 0xb9c17dcadb007d 0xb9c23c82fa85cf)))) (q (q (q (w 0x2662128cb5f04a2 0x86a173c1a911a2 0x82086c10d0092 0x163450041f783ee) (w 0x44c1f242fb82fe 0xc4c12a8642861b 0xc5c29d8333066e 0x8b6137822c8627)) (q (w 0xef461886b705d5 0x552137c46b06d6 0x8141448081015a 0x2141fd892a815b) (w 0xbae1d9887282ab 0xa1e2538549050d 0x8218ec32311e5 0x2d7c3724321802e))) (q (q (w 0xce61d383af0752 0xea41d781e10dc9 0x3c20f0c679074e 0xc84217842b095a) (w 0x1efc48384470a52 0x78433e8aa10d06 0x19e41ac83390d02 0x113c10d40f186aa)) (q (w 0xebc07880f50dca 0x7861d483a70cf2 0xebc37285090595 0x3c433383a9074e) (w 0x78632d81e10d02 0xc864cb80170d05 0x2b6c340866708f2 0x3c407a87590042))))) (q (q (q (q (w 0x7841d483a7075e 0x148411840f18cf2 0x61e0c3826281eb 0x16fa0f0c28512c1) (w 0x14b42f34231882a 0xce609588c084c7 0x2aaa19dc61b08f1 0xb6c2c143418a5a)) (q (w 0x29623d80a4868b 0xa8a030c18100c1 0xa8e2c883bb0586 0x21240ad85b916c1) (w 0xe04010800109de 0x213c34e86c30ce2 0x226434d8827182e 0xd8c23c851b080a))) (q (q (w 0x9a613480208003 0x82135c26b0041 0x6d401041b7836e 0x97e12f8020836b) (w 0x82161c5250041 0x984010427584ea 0x1b6036802084c3 0x82035c06b0041)) (q (w 0x18c010406980d2 0x6e60dc802080c7 0x820f6c1ed0041 0x74401041cf839e) (w 0x7560ea802083a3 0x820e9c1d30041 0x7c401041f383e6 0x7e60fc802083e3)))) (q (q (q (w 0x76a010c1f50041 0x7740de41db83ba 0x6fe0ee81be837b 0x79a0eec1dd04f1) (w 0x3c43df41e78a5e 0x280c457865081e3 0xc8c02141f589de 0x9e60298bde8087)) (q (w 0x16821a5c2850f8d 0xb2c3df438183fe 0x11ec2c5865a874f 0x115433e86830cce) (w 0x19fc078844f08ae 0xea61d387bf134a 0xeae1d4859f0f7d 0x1a0a1d7cadb0f7d))) (q (q (w 0x19f42c58add08f6 0x3c40f58667075e 0x26941ac867f06aa 0x7ae3df865b074e) (w 0x3ec0598c430d05 0x400786a108f6 0xd8c21184050b16 0x269433f8b5f0cce)) (q (w 0x7ac0d480f10a32 0x1efc1d5865b074e 0x3c10d8182801f 0x94433b83a903d6) (w 0x2cbc341400f8f7e 0x3c28486808307 0xa4c5ed41eb8cb6 0x214c061836302b6)))))) (q (q (q (q (q (w 0x2d941ce421b904e 0x7ec4f6804d02b6 0x2c2433681a10d26 0x146c1b1821b0252) (w 0x2f5c23d867704e6 0x3c34080c301e2 0x60c4d2867f03fe 0x1efc0f581ff0cb6)) (q (w 0x3c4492866681e3 0x268c3df40f18f7e 0x3c4260867c8307 0x20c1c1830d06) (w 0x1a0432d81eb8206 0x199c078867d001e 0x1efc4d2867f0306 0x60e4f5891081e3))) (q (q (w 0xa1432d83630002 0xde4007868101e2 0xa4e16589a50cfe 0x199c4d184c10d05) (w 0x19f2149c7bf0526 0x3c400786810642 0xa4e3df83a70526 0x1f413a81891435)) (q (w 0x754161802080fb 0x7c49482928043 0x164407481188643 0x1cec61e89e28233) (w 0x20344d2880486ab 0x16b417e831e86b3 0x1c6c128879c863f 0x9ac0fd43a7934a)))) (q (q (q (w 0x9ac130820a8753 0xb3445588188757 0x1b5c13686d508da 0xd8c3f9882701ee) (w 0x309207bc5210352 0x14841b1802b098a 0x9e4477402b901a 0xaa136c52112e2)) (q (w 0x9e616782d708de 0xae16782d70055 0x1a4c4f685450da9 0xd8c13c802b11b6) (w 0x1b2c16b82db0a42 0xc2015c76f0ad6 0x19a4015839f07de 0x19b429083630156))) (q (q (w 0xb5c318826d1466 0x32c40680b9059e 0xb3c13682ab0ede 0x2e42908363101a) (w 0x19b4318876f0196 0x14c13281e48057 0xa5a0f2c66d0c62 0x9f41a887550f0a)) (q (w 0xe6441283ef07aa 0x6a41b18999073a 0x32c2f480ab0a42 0x1512132c76f0172) (w 0x159436a8383073e 0xa5c329878713da 0x6a41b181fd04fa 0xddc0e641fd8a42))))) (q (q (q (q (w 0x20942f086270cbe 0x19a40fe826d0bd2 0x7942b586cb0156 0xac1b181a90a42) (w 0x1dbc05c80cb0c62 0x73608d865d101a 0x1a4c32986091219 0x1d5401884fb13da)) (q (w 0x2ac3348395039a 0x14840f282650ede 0x19b401583630352 0x46c32e880d0c62) (w 0x27b45de82968063 0x107434b86930bee 0x6ac1f583510eaa 0x7940558031072e))) (q (q (w 0x46c32e866d0056 0x14840d48363101a 0xae07b876f0196 0x1fcc08d8b7d0faa) (w 0xa4a018c03f089a 0x1ac03281ed16b2 0x12241b188948157 0xdb4075843081ef)) (q (w 0x1c14941cd881a 0x1e4a003c00d0016 0xec04e400b8896 0x35409b400d8142) (w 0x2860358a4a8077 0x2f1409d810f0525 0xee085803a821f 0x4ee08780650525)))) (q (q (q (w 0x743bd80d10525 0x45c15a401d8332 0x51c14740d183a6 0x6662ce87f2828f) (w 0x26a0f6c99f02b9 0xa443441fd87fe 0xc571810c84cb 0xa2c1d5410d881a)) (q (w 0x43a136cbc103f2 0x1edc2b2410f9796 0x6e415442798352 0x2c1414940e381c6) (w 0x9c1c3427d8c8a 0x3ac149402781de 0x102075c78b110a 0x8fc0ed4041807a))) (q (q (w 0xa3408a89290562 0x70c35e87ca847f 0xa3405582b312f6 0x19403586830216) (w 0x1fb428d8379009a 0x7fc0fb428f934a 0x1a344568a030386 0x2cc57f81ef0342)) (q (w 0x420280fb0272 0x1fac14789a50fda 0xa5e0ff897a83df 0x1faa0f7c1ef0f96) (w 0x26943f680fb0002 0xaae0f784550f96 0xad4159838903f1 0xad40e7820a859f))))))) (q (q (q (q (q (q (w 0xb5e37986910516 0x1ac406588ad0fa5 0x6840da865115fe 0xea21b6c51b09de) (w 0x424083836d03fe 0xb5c3f5828f0002 0xde43d884d30fee 0x1f2c20289a50fda)) (q (w 0x42615581ef08aa 0x19cc0f7c5690199 0x209c0f2828f915a 0x2e424286b10d72) (w 0x162c2b283630196 0x2d7c3e5876f08f2 0x147c08d87ef0352 0x26943f684ef0212))) (q (q (w 0x3ec17587348557 0x1f2c2c580010912 0x9444308b5f0fea 0xaac08489a50fda) (w 0x72436c837a8213 0x1faa155c3790a3e 0x4263f9883b0212 0xbae0ea82c303f1)) (q (w 0x7da1b6c2d5086d 0x8ec0f941f7859e 0xe4c14f42cf855e 0x15040d684f68707) (w 0x6b617185411362 0x7821c3c3df081d 0x78616e8551039e 0x172417783c71261)))) (q (q (q (w 0xb762d5854711c2 0xe3c306845d0881 0x305c2b48af48713 0x3421c9c4ef02b6) (w 0x940b840d18646 0x5c607d81e2804b 0xe5616181d10871 0xe762518493000d)) (q (w 0x15ea19cc5330671 0x145427685770ea2 0x7442ad839504c2 0x7742bc439f8586) (w 0x10ea0eec5671532 0x17b410c43a9870e 0x5740af8143002a 0xe961fa83a4875f))) (q (q (w 0x158a1d8c04916a5 0x241411c43b7888a 0x1c8a11cc55714f2 0xec21dec7d70f76) (w 0x111440a85d907c6 0x2d442bd43c7881a 0x110a1e6c3f50aba 0xfd400343d7906a)) (q (w 0xfec2a5857887b7 0x102e2298b4487c7 0x1a207c883000d 0x220c27283f50922) (w 0x102e22981910816 0x4ea20ec9c9000d 0x114c0c8803b0142 0x27242b8840e8077))))) (q (q (q (q (w 0x6d461840a1888a 0x9cc0f083430606 0x279c0a880068277 0x3c20a8c1911392) (w 0x7ea078c06500d6 0x3c20fdc21f044a 0x6d4181421f851a 0x74c08b875c8687)) (q (w 0xbfe17f8342881f 0x1b2a084c1090fb5 0x1a0d9c1b30c4a 0x2a941ce4343916e) (w 0x1294003439d8f56 0xd60d980348843 0x21120d9c2530c81 0x1c8c1828aa5173e))) (q (q (w 0x1c24d884484a7 0x91e5528247060a 0x98e1b682630689 0x7c2182c3391711) (w 0x10fa11dc2ad0476 0xce60c5834904be 0x22c2084c1090e2d 0xbaa211c44d0226)) (q (w 0x42c19380f10756 0x7544198b93055e 0x1a214c5570586 0x163411c817f07f6) (w 0x1a0bfc5391402 0xbee2ab85d305f6 0xb0c13081d103f1 0xb0c4c982fa83a3)))) (q (q (q (w 0x1b720fcc2730aae 0x2c9400342618ad6 0xf5a17dc58f0b62 0x131431e4385870a) (w 0x2fe2082c4bb020a 0x442130c31504c2 0xefc5bf41118226 0xd0a1dfc47b105e)) (q (w 0x1a1a1caa50152 0xf5e58985d70b62 0x10ae18881050c81 0xa7a217c2d514ad) (w 0xd5c0d4883f0836 0xd5e3f5882705b6 0x13a2210c4950841 0xc4409744318312))) (q (q (w 0x29ac1e68006825f 0x10de13881890e56 0x96a21cc3d310d5 0x125c003425b80b6) (w 0x10ee5688aa50f56 0x1574145871f056d 0x2422145cbb910da 0xa2e14586a3039e)) (q (w 0x26a0bfc2c302fd 0x654438807f00d2 0x1a44191837f0756 0xf1c05089fb064e) (w 0x20540248621008a 0x5fc1d887930942 0x3a022c445081a 0x2cec39a400f81ca)))))) (q (q (q (q (q (w 0x12616d82d90fea 0x1c4a03fcc330fb1 0x24a407840e5835e 0x6be16181d504da) (w 0x9b637a85090dfd 0xe8a15bc3130ea9 0xc4e25c83ef0626 0x198433186130445)) (q (w 0x88c107842a8447 0x184444583150186 0x83a111c6190d5e 0x197a107c6650bee) (w 0x28a193c33311e2 0xeae165846d0f56 0x1c821e3c8691301 0x251a215c7d506fe))) (q (q (w 0x10d421fc72101c2 0x11063ea840d0e76 0xb1a22ac8570a09 0x25144a642c79112) (w 0x131433d82c701fa 0xb6c28286610c26 0xa2c1e9838c858f 0x1b92145c60d0712)) (q (w 0x168c2d881ad0872 0x1ffc277851b0bae 0x201c3de880d039a 0x12c35185d6835b) (w 0x6b44dc860d0516 0xb1c18783150622 0x11fc3de880d09ae 0x46c39d87d508e2)))) (q (q (q (w 0x206423d84830882 0x802025c46d0756 0x12c40d41ad8052 0x75402785108097) (w 0x1ef440682c7061e 0x110402585570586 0x11c423f846d1036 0xeac40c848308f6)) (q (w 0x19ea025c2cb098e 0x49c1cb83e706ee 0x13e308866d147e 0x4be1638315025d) (w 0xc9407d827b0de5 0x83412a81a312d2 0x1ef440682db025e 0x7160d181c48403))) (q (q (w 0x10d421f82010145 0x8063ea873b081a 0x68c0d487b5025d 0x13ea145c05f10f6) (w 0xa2a188c1a90f6e 0x2b1c05984350a62 0x17c0e2812e8517 0x118c3e887a90a3e)) (q (w 0x11fc23882010516 0x11b4025847b0906 0x1ce4070871a8517 0x1c640708736864b) (w 0xd7405983250622 0x269416d80dd158e 0x11c4100828b05c2 0x11b423d848308fe))))) (q (q (q (q (w 0x2edc40c40e18096 0x1ffa100c0a301c2 0x1ffa145c05f15fa 0xc963ea82e18a12) (w 0xae26b84350055 0x721c4c76f0ffd 0x131c405438d889e 0x20244d2846d0f56)) (q (w 0xe5e10089a501c2 0xada1c6c1130719 0xade30b86630986 0xeae3eb87ab0fb1) (w 0x10e623684c7112e 0x2a32075cb2d01d5 0x147434c843f8c22 0x38421c82008883))) (q (q (w 0x3ae22380ea8873 0x111c5638029078d 0x11763e683c7881a 0x17c09382b71005) (w 0x306c3fd87b50e32 0x1d1215bc46d0f56 0x185c33181050446 0x222c36886190d5e)) (q (w 0x1c8c02f81270c22 0xadc3e0881106ea 0x7942b485128447 0x1ae441388ad0ce6) (w 0x106c32e84fb0d62 0x6a4298876f0186 0x88c21a84ef0a3a 0x8041cb843915b6)))) (q (q (q (w 0x2282025c04b01c2 0x3860ce80a102ce 0xc420b3c7eb0f9a 0xd741b780b3167a) (w 0x3742238ac70052 0xf243f64201881a 0x1c1fd84e08447 0x112c15bc00b031a)) (q (w 0x225c1cbc7cb06eb 0x10e6025846d0793 0xb2c233c5090fd5 0x11bc56d871688df) (w 0x30c496811c891b 0x7a418c8724891f 0x123c38c86f50352 0xc1c78a3901f6))) (q (q (w 0x5ac1e8835d06e2 0xb3419884eb11be 0x223c1fd83fd0b92 0xe0400385190a8e) (w 0x112c005875b0b32 0x269420c87ab091a 0x10e4025846d0007 0x2694004823e82d7)) (q (w 0x8fe23387168013 0x140201ac3650069 0x3ec1ec81f70386 0x1a1405283d5009a) (w 0x1afc02781270242 0x86c28d83630c22 0x8fc0ff87eb09de 0x1fbc3bb848508e6)))))))) (q (q (q (q (q (q (q (w 0x207c4d287ed0f62 0x12c21c816b0e2e 0x197c4458356809f 0x1bf44d282db130a) (w 0x25fa198c38d0302 0x1ddc027833103fe 0x13e21c804b02d6 0x13c225846d056d)) (q (w 0x5ae2258380809f 0x1a7c1e885af16e9 0xfec04f835d0b92 0x117400383110a8e) (w 0x1c4c5d5875b0016 0x1cc416c832d078e 0xf1c1cb4331878e 0xe36237871686af))) (q (q (w 0x82c2b384f507c5 0x172434f81dd0b5e 0x1c2a383fb013e 0x1d6c3d589a50016) (w 0xcb4236877703bb 0x12243c7438f871a 0x5ac1c784890e0a 0x12c2368357071a)) (q (w 0xc443f5416b809e 0xd7402489a50fda 0x37456380b3052e 0x113c15b40498f96) (w 0x1dbc3f540498092 0x113c39a83810192 0x13c0b5804915ba 0x37a024c04b08da)))) (q (q (q (w 0x1ef4406862f0782 0x1f540ab80e11032 0x13e024804b0fe6 0xec41fd82fb1401) (w 0x37e40d879309c2 0x1114206846d009e 0x12c02487f30faa 0x5ae022881a809f)) (q (w 0x1c0214bc2e10e41 0xade390812d10ca 0x14d4403839505e1 0x23c434582cd0a36) (w 0x1ffc1b182b70c22 0x2a3214bc721052e 0xa5a178c33512be 0x13c02587f308da))) (q (q (w 0x2f6c1a042978092 0x197c445829f042e 0x1ef43178b7909aa 0x11cc16d87210186) (w 0xa5c40c804f090a 0x86c3ff42978092 0x5fc40382471032 0x1c04096861105c2)) (q (w 0xa5c40d872113a6 0x12c3f9846d009e 0x104c0bc404f8092 0x138c1fa83fb0dca) (w 0x13c0bcc44d030a 0x124236804b0fe6 0x76089801c809f 0xc9214bc9a7060d))))) (q (q (q (q (w 0x1c8402587f3088a 0x1e4c00342fb8092 0x2b32183c8b70152 0x2de421e866101f6) (w 0x103439080bb05b2 0x13c39d84890faa 0x17c06f83258092 0x206424487d5081a)) (q (w 0x1c8439d82fb060e 0x12402587f3009e 0x2ff41d140df88da 0x14418c84d510b2) (w 0x11440d832500ae 0x122423b848b0faa 0x1ef440683071032 0x1cec39080bb05b2))) (q (q (w 0x12402587f3009e 0x92a06fc0df08da 0xc9a125c2d911e2 0xbee40d8a35061e) (w 0x1f5424488190496 0x1c8416c80df088a 0x12c3f9804f0e76 0x99421640df8092)) (q (w 0x99622683068497 0x1243f980df08da 0xdfc06f404b8096 0x12c40c84890faa) (w 0x126024804f0e76 0xfec003853902c9 0x1e92025c4e10f26 0x8fa027c79908f6)))) (q (q (q (w 0xb2a06fc3bd08f6 0x164413741658efa 0x8fe17e8b170b9a 0x1102192c47d0fc5) (w 0x118c3e687310176 0x111c11f8325171e 0x1f2a192c46d086a 0xc9438b832788ce)) (q (w 0x111c02481650596 0x13c3ca41658b3a 0x37c26387ca809f 0x49c10d861081bf) (w 0x59406f82ca864b 0x1c4a06fc46d112e 0xb8c4254165914a 0xeac10083c686af))) (q (q (w 0x1eac40588030a12 0xb2c23685b7134a 0x308c1e380e48403 0x11b4100870d0e4a) (w 0x17c56040e58092 0x1e6c165820189f6 0x374563835d0166 0x2694236879d009e)) (q (w 0x37617c8a30809f 0x1f641c6c9150085 0x8f44d283bd08f6 0xe5642387d8871f) (w 0xe5e1bb837d08d1 0x10a1c7c925071d 0xeae0ff82730c52 0x24941ca89a5047a)))))) (q (q (q (q (q (w 0x592027c04f071e 0x124072804f124a 0x111c0cc404f81be 0x237c19287ea81cb) (w 0x30c4d287ed030e 0x26941d541998e2e 0x1f2c24487350332 0x1fdc3d5877701ca)) (q (w 0x11b406f804f0f32 0x299c4b5404f8092 0x1aec2bd861907be 0x37e27e87b316a2) (w 0x37c40381d71551 0x67c56186e50ac2 0x14d418f840d06d6 0x16bc45d853d05fa))) (q (q (w 0x1ffc0d487ff156e 0x37e02487a308da 0x1ffc02f85210535 0x11b406f873b0176) (w 0x2ac206fc04f0e42 0xbf413740e584be 0x11b455b85911176 0x5c20ccc0490f46)) (q (w 0xb3415782b504f6 0x2ec61880e5039e 0x1c8406f81990e76 0x1e8c236836b08d6) (w 0xda206fc049009e 0x1dbc23582fd04e6 0x1c84061846d0ffe 0x37c3ea847d0e76)))) (q (q (q (w 0x12402787a30fe6 0x396027807681bf 0x1cec0b8c1f90719 0x1fcc06f88190906) (w 0x1243d180e51036 0x26e416b4199809e 0x7340df822c83af 0x157437280850a96)) (q (w 0xc8c4de85d90b62 0x1243d18a5905f2 0x206c241873b0332 0x206423d87d501ca) (w 0x13c23687f301be 0x2161b2852a809f 0x10b412582910715 0x11143c9840d0052))) (q (q (w 0x11b439d84890faa 0x1e8c02780751032 0x1e8c0278c3b0092 0x9a461840df8092) (w 0x301c38940e593b2 0x77441b877c8333 0x13ac1c0809f0a8e 0x2c0c6800707f6)) (q (w 0xdd406f41bf8896 0xa4a027c46d009e 0x251c01480d5021a 0x10d43ea840d16fa) (w 0xa6027811b08da 0xa423e82d30e75 0x1fcc02487a3009e 0x122405087d48053))))) (q (q (q (q (w 0x13c03a88190322 0x37e01480490f46 0x37c39d844d02a1 0x13c02487a30052) (w 0x1b92014c04f15b6 0x89c2ae824903fa 0x26f452c85d90b62 0x65c2e389b900d2)) (q (w 0x301402180d10646 0x1fcc13984c71036 0x65c03183208093 0x754175899b03e6) (w 0x13e02482c304e6 0xc8414e827b12a5 0x75417581f30342 0xb9446486f10bee))) (q (q (w 0xb0c40d804f1032 0x1cec05d804903f2 0x12613987f30e42 0x1c0454083f1129d) (w 0xb54171863e809f 0x1240b880a280c7 0x25943d540498fe6 0x10ec40c40df954a)) (q (w 0x2a8a03dc61100f6 0xcca086c481098a 0x1abc332820f0cd6 0x15c07e85eb021a) (w 0x1ec0908127005e 0x1ef440684c71036 0xbe3d180bb05b2 0x206416c84c705f5)))) (q (q (q (w 0x1cec01787d517ae 0x1fcc39080490f46 0x1abc12284da805f 0x185c30c882f0cc6) (w 0x5f4282410d8c22 0xb6c2f781210cbe 0x54601487bd021a 0xb1c33d817d1139)) (q (w 0x43443384c50976 0x96c335812482e3 0x141419b8b0b062a 0x1abc3538665105e) (w 0x54405f80b502e2 0x91c40c82db021a 0x203401480771036 0xbc3f987a30f7a))) (q (q (w 0x28a017c7210092 0xbc02f812700f6 0x1cec39080bb0fe6 0x1ee25480a28093) (w 0x219c43580f50681 0x1abc1ab836d0b7a 0x1864445882f0c6a 0x12e426186110c2a)) (q (w 0x5462d2805f024e 0x206c52c82f90639 0x1ec40c804f02a2 0x1c843de880d0052) (w 0x1e8c024802f0fe6 0xfac189881a809f 0x1abc40c84db0952 0x185c30c810d0cc6))))))) (q (q (q (q (w 0x2034014805f024e 0x1fcc390804f0f7a 0xdba027c049005e 0x2c5c5428ab7004a) (w 0x960cf84ad05fa 0x18c32081a31071 0x17a412b80950112 0x25ac2178101129a)) (q (w 0x1a9c30c8607105e 0x2fc1f884db0d5e 0x23ca031c05f016a 0xc8c031870101ba) (w 0x9440c84c71036 0x2cc3de880d0052 0x2f82012c7f30f46 0x19942f48063951e))) (q (q (w 0x5c44b586af0202 0x12a440c810d05b6 0x203401484c71036 0x2fc05a80250f7a) (w 0x1fcc3908049009e 0xb840174025805e 0x9639080250faa 0x25340ba82570129)) (q (w 0x50402c8073023a 0x178c01b839a805f 0x2a7412e863f07e2 0x2f0c07a89991286) (w 0x185444586350ce2 0x14840d4805f0c22 0x18140bd8094806f 0x1261f889990c6e)))) (q (q (q (w 0xe6c1b084bb072d 0x18d4338893b1356 0x12412b8bc30ca6 0x6a405a805f07e2) (w 0x2fc4a681010a42 0x246c2c984ea8093 0x64c22285170ae2 0xd943438084809f)) (q (w 0x2ec0bb8b0e80b3 0x1bc430f86190e42 0xb9401485a50b82 0x943d180751032) (w 0x943d18c3b0e76 0x274124827680e7 0x30c41138229001a 0x10040c98acf0692))) (q (w 0x47c4a8890280f7 0x171c3ea80fb0ffe 0x5fc0688323008a 0x1ec54080731036) (w 0xa461d873b0176 0x1e8c13980250e42 0x8b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,463926292795531286),(1,5132066190362289622509777815347253),(2,1116998820728315957),(3,14631420108),(4,136903627268137),(5,1121520017039089871),(6,7674638256168252833927),(7,959350843269857414),(9,1139537709519003701),(11,436896446344929305),(12,7895661374394757095449),(13,15384998935372755279892),(14,972895727750717593),(16,1040428281952796712),(17,66498963705999737574629509),(18,1117015867319844917),(19,1121514519010517044),(20,14429167669),(21,5030569942167646258115477665914921),(23,3122474572623390921202153904707029149524566029),(24,614083849356421307383543144489),(25,31434469665959508711882760),(26,517249969381962189120424003314306714501157),(27,25669016446495397710444786399415991860110135803908),(28,124824173590529663033212935),(29,1013427027099983912),(31,14362550358),(32,972895731307323527),(33,140203169161404),(34,9150553418047001370664),(35,140200685658164),(36,170158797780176932152674918925960386617361),(37,1148541614803321047),(39,9150598488687891718289),(42,2213848002167801323525),(44,31435465893739871569346565),(48,534853873601235722806479700113),(49,122113314260292952658509865),(50,84121834545192),(51,140202094542912),(52,79723788017704),(53,84121834528808),(54,84122371432488),(56,138546787024920),(58,16980385985),(59,16644833407),(61,123708011577489),(62,8301741978034516303912),(63,9371900838335818244189),(67,16644751457),(75,69520577224711166858862737),(79,139103322087612),(80,123709488275616),(81,17047683169),(82,309517049787042104611669819408),(83,9335169517714041733273),(84,139103322202328),(85,1049422835884302376),(86,52291945363584463420923956),(87,5131915126614441855368617917579272),(91,954848893110493205),(98,139104932773974),(102,20771337599837721755763337266649415684),(103,16643858473),(105,84122639949876),(107,86321663205428),(108,534854480019739115804878225472),(109,117107988783156),(111,140204713115861),(112,1139534415213011101),(113,846760851511083048),(114,869299742181662760),(115,117108257234996),(116,86321663090740),(117,1139547609352544413),(118,117108525670452),(119,117107988668468),(120,689131016530862120),(123,2535568626940816239302622966947860),(124,118761551192116),(127,883921228384465493431310065689),(130,14943448025054197751874),(132,123159664394264),(134,84931650950845872730546229),(135,972894628239057032),(136,118210251923508),(140,1130498624762978356),(148,3800484193329771479060),(149,12953264180),(150,1261054628464893969),(151,20771337609744868847694398729321021465),(154,12617556020),(157,12952436776),(162,1139547607807819828),(163,7748474770410060284051),(164,986374640124461203),(165,990910679572586548),(166,1040455223410811033),(167,76472860098354192147685460),(169,121508518396059),(170,8302025737800416338077),(173,1603340847884836949),(176,3800421139084550152217),(177,262470492037476332790977060868),(178,9298113859840010592280),(179,9335020861535292227668),(181,74961702819331204459175976),(182,4612140928722553610269),(183,5111711971772292256281481385705525),(184,58488567378209363040694959970495701010),(188,9150598491436804710553),(193,440737787552008046814729281559),(195,12953297041),(198,136904298946775),(199,1013430876934185105),(204,7822122132365992763416),(205,123709554892945),(206,1139534415213011092),(210,89464348029149190027550728),(213,12101532540046731223110),(214,9150575971239645061330),(215,1040449721690660904),(216,7221260807318735326679160785797124),(217,122113314174702019280207889),(218,95118829191208),(219,95118829854760),(220,90718635196456),(221,314474552821401600472438513710),(222,94569074032681),(223,5132066191873631625730360821153845),(224,1139534415614607388),(226,37782769078487609153757192),(227,47834460495901),(229,32038674249289998237229062),(231,11745419304),(232,127005338173480),(233,11208286248),(234,15503515688),(235,9408956488508502999080),(236,1148544913740783751),(237,1035923583015108649),(238,5132066191873631625730361089499177),(240,106115556081704),(241,2213848007114865426452),(242,15348159481073740578823),(243,446471402992809861226161444759919227248658),(244,31434469665966105781633041),(245,463926292795531289),(246,386578382959305069783817540949022127398932),(247,2194779064678083270399406005850651511209328271270749454340),(248,792724804889280552),(249,1044931881714614312),(250,31435871794170939534786596),(251,1044926383082504232),(253,1067480666646577192),(255,16712015912),(256,31133566403653505049108500),(259,8781695134059420057773),(260,139102986395700),(261,12483674284),(265,1013427027905290373),(266,1072087508490764745174706987016),(268,1207024624592855044),(269,126035128844769811512074265),(271,806228455133192232),(273,1139537160098857056),(277,15938549880221713530900),(279,1013428127953821748),(280,126458267287699),(281,4612068857383009550348),(283,126941269622481847775969294),(284,1148555909259911376),(285,7047507506656709771304),(286,1135023664799686749),(287,139102986444957),(288,13825794191),(289,123159664648278),(291,17114833053),(296,16711688345),(297,1148504226843820056),(304,419245490041708581165140276767419340472324),(305,69292256571961900360634815544434196500),(306,1139534415548571801),(309,11879686184),(310,5608458763486846328848),(313,12953460776),(314,11879456808),(316,31133566480218547810541588),(318,7969961830872345886852),(320,1121520016635379737),(321,9335065901383682261044),(322,1466420),(323,1139534412393979956),(324,103915459944500),(325,9149877823675526520857),(327,2630071402835252347068176785925259131994065608155162787844),(329,9798992004),(330,119687567144357779625836585),(331,9371810785588952662069),(336,5679337158002905149120721946222617),(337,138000387440692),(338,97867541938228),(339,846774597487591476),(340,103365100077108),(341,3800470679781909012487),(347,693322895708502036036769718325),(348,95118292983860),(349,124826092160020613624643613),(350,117656200593472),(351,138552828133500),(352,8560329672984687091847),(353,15638257704),(356,30528956027997584028368913),(357,2039848),(359,8560140528398481260584),(363,140199276494888),(366,140204712763444),(371,30527590793275403088855048),(372,30528956027997584833716241),(373,127005405282344),(374,103915527053364),(375,139100905914420),(376,2398355979150169415700),(377,139100905775156),(378,106115556941876),(379,139101174472756),(383,139099831173160),(384,139098758217780),(385,12617809972),(386,123709487783988),(387,139103322210520),(388,1135012671898640437),(389,9408969986661927780404),(390,1148536114023440436),(392,31133566403657354145243156),(395,1441221704109383721),(397,1121515610737115160),(400,968365190423847046),(402,309516143387825283422421680136),(403,8265096160922996908057),(408,2821383226240577126038810783464465834923434025),(412,1013416031782412328),(413,463918596079656989),(414,2555893126203498307715122164056072),(416,32946918338680239438708780),(417,140204712927448),(418,15385147566805177770004),(419,136903560691796),(421,117110606078004),(423,32039855025580842439712786),(424,32039670540121858879045636),(426,703224901470980851875917242428),(428,876646),(429,1884387),(438,1387177408666705940),(440,14228693124),(445,188022327492615),(447,14430150809),(448,16711876648),(449,18135842811234582790307848),(450,9408911461311208611990),(451,129756265242800),(452,1116939440389169172),(457,3992318007128340062201930750295545948561506370),(458,9372081013107238641757),(462,17114833121),(463,8523183949169985880104),(464,4612235513111626752041),(465,15053020595190753755202),(466,9298172441827256950937),(467,136896043286552),(468,8707836098522014933168),(470,1148556459015676111),(471,3166854198917463134243431450031809169419567120),(473,86321931657268),(474,311998672632262977016006123528),(475,9408879932815282184399),(476,63144820480369490933441471402446692412),(477,97868145918004),(478,9298113859841822203945),(479,1032552009625728512242911510572),(482,129661279064764051601522700),(484,1121517267923501140),(485,37782510918663762923036697),(486,77078171621444793071435817),(491,17114431678),(493,123709689569484),(494,1139534415213011077),(496,7637744768020833730696),(497,1071980420131061933),(498,140199276494900),(499,1787965337627672585),(507,12101528030948404568089),(510,1013428677172764817),(515,11745280052),(517,123709353894041),(519,118206560108584),(523,13208620918393862373446),(526,1013429777422975136),(528,123709890871453),(529,123709487890585),(531,959364588843016244),(532,1148544908840575016),(533,136353870938136),(536,1013428677374091409),(537,8302007727800557142149),(539,631424381922875726148230324265),(541,17114833109),(543,228701170245652),(554,1589839392301105205),(559,68725181423645),(560,208915598630972),(572,8322211925),(597,31133566403653505653219348),(599,1032498816114906718314271637556),(601,13208364209916567371863),(622,31133049881308641494245398),(632,138554371571901),(634,12483698833),(644,454910295165706265),(645,139101174136884),(646,3837386691425694507076),(647,12101532543344930578500),(659,1117016417478754461),(664,876630),(665,109411675840564),(667,972895731106242695),(668,17114652891),(678,102762605791365006471888902),(682,963886874261528601),(690,13134545706773861802025),(692,108210962388052657274740804),(695,139102986444852),(698,12101519022650443505689),(703,4538385488073689104469),(709,3800484193329906098217),(729,139101979516980),(730,1144052860663316671),(738,6896281736338326593711902633959430),(750,1751936540138848260),(756,1823994134176776196),(759,15385147558008749203476),(760,228700096462856),(761,37782326446705681499455508),(762,14352044320389790793794),(763,3547445),(764,117108995465268),(765,4612122914325856165917),(768,12953321524),(769,3481873),(773,1130534363924848806),(779,3514649),(780,3547417),(782,3514653),(783,3547421),(786,3252517),(789,1148557007965921332),(793,3837359667078345834504),(794,3481897),(796,3547433),(797,8265010621120264962076),(799,1783483730447679532),(802,109413353537668),(803,262472305868950137102397882384),(804,17114341428),(805,2398355975300804935697),(807,3837283093786361249800),(808,13134550210374361849892),(811,14647975849154721423385),(812,968358592548855860),(814,548888),(818,3547457),(821,262463238002884740209696759812),(823,3449161),(824,3481929),(839,2941269),(840,17114325164),(842,1878056575789867028),(854,968378385436033159),(857,126034501659974905484714052),(864,3449191),(866,14942245541958624911366),(868,267426484283608800526548246569),(871,2398355975300804952081),(875,126034354072493372836585513),(877,1134992872366907445),(879,51177427936563469212387987541813526534),(881,139102919041076),(882,136354073264332),(883,108202698242201285109817351),(884,136349710737540),(899,136903627808918),(901,136903425425432),(904,1139548705977974836),(911,126457663250599),(917,123709756252305),(928,126037490032514844821200937),(929,15385147564608570695757),(930,122113314174702019548758057),(931,1121519466745888855),(932,15385052987366054699085),(933,138555177050236),(935,3726481021160122425364),(937,10920940901734180749329),(939,869290396600991796),(942,11141300276),(944,139646433140805),(951,454910295165706260),(953,139648044269620),(955,138555176222816),(958,7822284261948484132905),(959,8458309563629885174702225714749481),(960,4612068861781056102408),(961,29961965646353279914391517415375372036078223695893),(964,1860043276791988246),(966,140200283308198),(967,5755766986105516425241),(969,123709823844559),(976,9187491975735597891741),(993,89766579484054497595400233),(1016,15384967400829514850329),(1022,228704257384473),(1031,37783433323425292444385340),(1033,2150190453584401461496005454520324),(1040,702645110458195989),(1041,783716505653289012),(1042,14905446628855839596585),(1043,3416421),(1045,3383639),(1046,2810185),(1047,3416445),(1048,4612172460519632535612),(1052,15385147558008749203492),(1056,99137525667173525673771049),(1057,103364630306868),(1062,1148557008301629492),(1065,3416405),(1066,3579082728199984545812),(1070,17046683732),(1072,140204713123892),(1079,117110606028852),(1080,534854480019513913832874475573),(1081,105563183808564),(1084,9187455935386055524416),(1085,37781330178397317089099784),(1087,10810089280713934290948),(1088,126034427818946618084982790),(1091,529902414494705247877689942041),(1093,3416373),(1096,8486204891529061244949),(1097,16912449632),(1100,1540287703248683030),(1101,11363757328497979400217),(1103,8302030245797820891164),(1104,1139534415213011132),(1105,3514709),(1107,32039855016569794759639046),(1110,3383655),(1113,13171443699621292458022),(1114,12101532543344124690439),(1116,15384967400829514850324),(1119,4612100396326712680468),(1123,136352395141216),(1126,4686035995257544884284),(1127,106115489833105),(1131,4685765755087962161160),(1132,103366039478324),(1138,4612235510914415722556),(1141,17047683296),(1142,572025878327337020),(1146,1139534965237276850),(1149,13134536697924198768681),(1150,572025878327336989),(1153,12544240884268098887705),(1154,130857454665901),(1155,136904768676053),(1157,3948067158065498464297),(1158,1531279404817883218),(1159,1531277205324841037),(1160,31133566412668950641164313),(1164,12101519014403300991001),(1165,1117016417478811854),(1166,4612100396326712680473),(1169,139104865665236),(1170,16711868629),(1172,14429765779),(1177,15385147558010427047996),(1178,93091014645392451370721300),(1179,2213847999418284015624),(1180,3726656680785969577992),(1181,49183545467200383874201322732220628996),(1185,10920927384338228887577),(1188,1139534415615606868),(1190,1787965337627713540),(1195,153937466564628),(1196,15385052987366054330388),(1205,153934379556886),(1209,62870636653085369849487502),(1210,8117504253867792375965),(1212,137454121820307),(1219,1531279404482338836),(1221,37782916814591228576940092),(1223,1265562078530797588),(1226,124825649627337670324174870),(1227,16711950551),(1228,10920927384338698674184),(1229,16980123808),(1230,3837283092686849622024),(1232,27808430103887521675116552),(1233,16711950549),(1234,2040039),(1238,1535784652907249672),(1244,136353871487108),(1245,1261090910469521416),(1246,17114808513),(1247,17047683159),(1250,136342998949925),(1251,3394583752915957219336),(1252,123709555335328),(1254,1148557008838598869),(1255,32644834507279762436161544),(1257,123709823361169),(1263,2924825),(1266,1265568125979082774),(1268,9335065929974743187660),(1270,3481957),(1275,140200686010534),(1277,123709488275606),(1280,17114808551),(1281,1612345298226176038),(1282,120410953269398),(1309,137454390231218),(1313,193520556802065),(1314,140204713115700),(1315,2398355985746165399560),(1318,17047404641),(1319,314468810091717037653932163076),(1325,1121519466880598168),(1327,37480722203628425615786028),(1328,139650862424128),(1333,123708816752797),(1341,13134568226422474448964),(1344,136349105725449),(1348,12101532530699875459097),(1349,31433842382078812268691464),(1350,153934379556884),(1351,175930249584699),(1352,13134644787616005505101),(1355,1148545463832068262),(1359,139652204601428),(1360,1139534415213011140),(1362,17114833103),(1366,2398315440155648008200),(1370,176481749901320),(1373,37782326446710080351486012),(1379,1121517267924459668),(1389,16711868569),(1390,16711950489),(1399,1612380482732597335),(1405,17114218668),(1406,30527775260712291088408584),(1407,3800484189481279455252),(1412,1531279404817883156),(1414,3394583752915957235732),(1416,123709823385745),(1417,17114456254),(1418,11363577191111095369757),(1423,3210102802479491235860),(1424,153937466564616),(1427,1441187619047546897),(1431,136904768757975),(1434,123709823844433),(1436,1540287703248429078),(1445,2695489),(1447,7563957791726800871560),(1448,136355080093737),(1451,17114833089),(1454,122407650382623477678571586),(1455,16711852185),(1458,127555160875089),(1460,10921215642753537744913),(1461,11363649258601207734313),(1463,1441256895997812796),(1467,136904768757973),(1476,123709488152729),(1480,1116979029519540358),(1493,954848886466486293),(1511,153937466695705),(1512,1013427028106674333),(1515,4612122914324849532953),(1517,15385039467769401614361),(1518,1531292599561445461),(1521,107598235323386772274356229),(1529,1139532208471277596),(1530,11363487112520941248532),(1535,12101532534548031938567),(1536,2535563671855448907461402672087084),(1541,2089132),(1547,13134550211474074664996),(1549,684602124646391829),(1552,140204712886429),(1556,9408524072568282841111),(1563,15089819494548301324294),(1564,123709823770784),(1565,15101075613),(1566,1116978479696093205),(1567,1139547060267884750),(1568,8264843990133075779605),(1571,9371648634557662142485),(1582,136904834859108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756141 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5740af8093005d 0x195430186170c3a 0x6a4173889b0ca6 0xbe17280bb00be) (w 0x62c380873b0ffe 0x203401480a1009e 0x1d440c87210f7a 0x13e02280250f46)) (q (w 0xb94039c01b087d 0x1e8c03a88190052 0x13c3ea80c3004a 0x1cea022c0450e42) (w 0x943d180451876 0xf74438843c808b 0x943ea840d088a 0x21648e87d4809f))) (q (q (w 0x1cec16c802911d9 0x940b58089808a 0x86428d8a7a8127 0xf9c01085ff100e) (w 0x57c13a827f0342 0x15c02d8b15053e 0x187c4f6804d1502 0x1a5c34989c70bee)) (q (w 0x2ec3de890306c6 0x2062010c2d90e42 0x843ea804f0126 0x114014873b0ffe) (w 0xd8c4c782b68043 0xa407087d50186 0x206a027c0250e42 0x1114250804b11da)))) (q (q (q (w 0x11416d80250052 0x1ffc0278819010a 0x1140148021009f 0x1cc3ea40218e42) (w 0x111424f830680af 0x9c41e64073804a 0xf5c1db8691032a 0x12c050849d1236)) (q (w 0x1cc40c80891036 0x2ec16c8057088a 0xcb401280290e76 0x13c3908021008a) (w 0x8639080450052 0x1f52012c2db11d9 0x143ea404588be 0x13e010837f000b))) (q (q (w 0x1e8a02bc37f0041 0x127c132404f809e 0xfac28740738042 0x50c1e18a5f010b) (w 0x27b40ae815f14f6 0x1a5c349861f0ce2 0x1ffc58483630a36 0x8343f987bd0b6e)) (q (w 0x17d2044c11305ae 0x1e40ae85fd08ca 0xfac1f880150c3e 0x8cc2f9822b07de) (w 0x83404488190bf6 0xb643de880d05ae 0x28c3ea80c9100e 0x13c08987f300ae))))) (q (q (q (q (w 0x5601480210e76 0x5440382790ffd 0x1f54064804f05b2 0x56a00ac73b00ae) (w 0x14f4277851b1166 0xac414b85cb0ffe 0x163c2ca83730386 0x1f5421e8b890846)) (q (w 0x13c196834300e6 0x542268113100e 0x44c4fd40738042 0xe9438f40798042) (w 0x1cc03c8b890846 0x1ce0108015089a 0x5403cc1af0041 0x1f540648388802b))) (q (q (w 0x5439d88eb01be 0x206402b8044802b 0x1ca00ac73b002a 0x52022c021035e) (w 0x226010811313f6 0x54132814d187d 0x1ffa00ac0730042 0x224039c7d502da)) (q (w 0x5440c80450e76 0x8408d842a802b 0x10f420a8060808b 0xddc10a888080c3) (w 0x18cc35786a706fa 0x1741f882591486 0x91c40c40898a3e 0x243426283408127)))) (q (q (q (w 0x16042d38853121e 0x290c47288310d4e 0x1b9204ac2db07e2 0x2045a78a0507c2) (w 0x1c040368181012e 0xb5c106826b012a 0x1ef401480930226 0x1f54051804f002a)) (q (w 0xefa036c0210892 0x18a04bc8390346 0xb6c36680970cbe 0x18cc2308b5c80c7) (w 0x14c417866f0356 0x17a435386a906fa 0x2e40658063020a 0xc404982db117e))) (q (q (w 0x11243ea806d0a3e 0x20343de8029086a 0x13c40380150042 0x25438040318146) (w 0x7416b8181041a 0xa402280930226 0x13c00a80210f7a 0x182031c0310146)) (q (w 0x22405987010226 0x18c0228093117e 0xa402780a30062 0x201c00a8021101a) (w 0x61400e40318fe6 0xc400a8021089a 0x82018c079003b 0x1ffc3f980310056)))))) (q (q (q (q (q (w 0xae02780570faa 0xac0bc814d0a4d 0x5600e80150042 0x2a24204837d149d) (w 0x18544298671083e 0x271c093835f0c22 0x1b9a00ec05900be 0x22b420f854d0b0a)) (q (w 0x184430783eb10a6 0x271c093801d0722 0x26b4212401d80be 0x62c07283388043) (w 0xc607d88d68057 0xb6400dc01b0be1 0xb2c00a40458186 0x1fe428487ce809f))) (q (q (w 0x1664d283a700af 0x72030c9250029 0x1ed440187cd1836 0x18d44a1401d8e32) (w 0xd9c10886151026 0x24dc54581270e9e 0x18e02f81a90402 0x14c400e8509153d)) (q (w 0x9b40c3882080db 0x1c4c03cc2e90252 0x7600e81a900da 0x1464298806100b2) (w 0x540278029086a 0x16428f801c80db 0x10d403689070a62 0x7600a804f0052)))) (q (q (q (w 0xb9c37c824d00f5 0x2dc39882e5005e 0x17c3d487cd1876 0x6a017c4350a62) (w 0x306c61d878f05ca 0x1d43a5802f0a12 0xbe492805f064e 0x1d2c0b68c3b0e09)) (q (w 0x1c5c38c871300ea 0xa400e8925005e 0x298400ec04f002a 0x1b624f81be805f) (w 0x2cc05d889f158d 0x1c1c30b89ba8113 0x1cb4049c89b0caa 0x1ab204ac70d0112))) (q (q (w 0x14dc13d85970b6a 0x1e4c1ae80d90956 0x22404a84a10f42 0x6a4206806d0eee) (w 0x6341ad879b0efa 0x17c01788790f32 0x10d400e870d0f3a 0x760278015134a)) (q (w 0x147c3d480630f99 0x6e02f801b005f 0x61c37c804912d5 0x2d43d487cd006e) (w 0x6c06180bf1756 0xef42988043059a 0x2d5c4d2843500b2 0x1c640d480788037))))) (q (q (q (q (w 0x18400d871b0e26 0x7402789a50052 0x2494193401b802a 0x5400d89970e2e) (w 0x24943be401b809e 0x6e00a804f0036 0x25aa00ec0250eed 0x10f440e80fb021a)) (q (w 0x17c57e873f01d6 0x111c26387c51006 0xa400a82cb081a 0x142440140258036) (w 0x9426380378fb2 0x1ce2012c0150596 0x1263fc822315fa 0x59c027c49f0661))) (q (q (w 0x1cd202cc4190fd6 0x13a030c01501d6 0x2bf4030804f81c2 0x10644d2804900b2) (w 0xa402f801d002a 0x10640274059802a 0x5402c82ca809f 0xf2202cc0250036)) (q (w 0x18620c80150942 0x18439f80bb0125 0x17c02781a90eee 0x16440587f71006) (w 0x6c00a82cb134a 0x2fcc0014059804a 0xe3e680450e6e 0xc6404f82cd03d1)))) (q (q (q (w 0x53c3c986f9000e 0x7b2036c7310382 0x95432a83d30c3a 0x24d44a48361049e) (w 0x2ec0ee831105ce 0x1ea4036815705b2 0x15c00181a90a12 0x63459785190a62)) (q (w 0x10d402f83270896 0x74165832d134a 0xb2c0128059006e 0xe00d8029002a) (w 0x7600184c70e49 0x18439186db11d9 0xb2c00e8717009e 0xc39289a50e36))) (q (q (w 0x7601480150036 0x9605b89350e09 0x941fe81890839 0x131c38b844b031a) (w 0x18e42fb87530dea 0x7438985650d76 0x1c9438c851f0352 0x269416580030e36)) (q (w 0x2022001c01b002a 0x5c200ec7cf17ae 0x17bc09086a701fa 0x2092012c10d05b6) (w 0x17a43328215151e 0x25ac0b881010d5e 0x9408680bf016a 0x9602f87a90fae))))))) (q (q (q (q (q (q (w 0x112017c02f0f9d 0x2dc017878f00be 0x269421a82470a62 0x6c00182cb124a) (w 0x92017c029002a 0xef428f83cb0fa2 0x10d4165802f003a 0x5400d8925134a)) (q (w 0x265c193401d8052 0x54492801d0596 0x243416d8b6a803b 0x1ae42fb88a304a6) (w 0x1dbc2b288210d76 0x269438d82cb0e32 0xc00e89250e26 0x2b6c00a80290036))) (q (q (w 0x2a0408f4003802a 0x183c2c48788802b 0x40c16d895703c6 0x21a00dc0030fca) (w 0x105c4fb401d8006 0x26f42ec85910a9e 0x226440d85850646 0x183c41588ad09a6)) (q (w 0x1ec39d80bb002a 0x40c40383791876 0x1fcc39080030fca 0x563d18273003a) (w 0x7c037803d0581 0x754175807b03e6 0x1fcc13980150586 0xe0a00ac7a3003a)))) (q (q (q (w 0x40c05d82e5138a 0x1d440c80030fca 0x17c3d1801d0fe6 0x231a00ac721002a) (w 0x5439d87a3003a 0x7e00e87f2802b 0x137440d8c210e75 0x54390810309a6)) (q (w 0x201c00f8923093e 0xc3f288190026 0xb0c0ea860a8027 0x206c40385571402) (w 0x2ec269801b004b 0x1c8400187e50e76 0xa6200dc0150026 0x183c445882b1672))) (q (q (w 0x116a014c1230c22 0xcf43ff402f97a2 0x81c54b40378f7a 0xb0c0ea85570a72) (w 0x302c1358037100e 0x1c84269881b0206 0xde00980030fca 0x10040c4802f09d1)) (q (w 0xc00d80371502 0xa2c00dc01f0e42 0x24da017c0150e42 0x1c8400d805f138a) (w 0x4e009801505b6 0x1ffa01bc5b10dc9 0x274c38082591332 0x4c06187d50942))))) (q (q (q (q (w 0x185431a802f0e76 0x1f9400d805f179e 0x5400f87210006 0xa7c10b80348027) (w 0x20bc1a288b917b6 0x1f9200ac2db1116 0x7da00dc00309a6 0xb0c0ea82b3043e)) (q (w 0x3e06a800e803f 0x1fcc009803b0009 0x37c4df402f803a 0x1f9201ac0030fca) (w 0xaea01dc003137e 0x140c11a81cb0b52 0xa7432688ad0966 0x7c43ff81a109de))) (q (q (w 0x834135827b0a32 0xec16b82b303ee 0x74c1bc82b5061e 0x2cc0078807005a) (w 0x1f944068139003e 0x61439d82d90006 0x743f98453021e 0x3e01787a30026)) (q (w 0xab458980370bad 0x302c13581b703e2 0x1ba410984d31036 0x1f9401a8819001e) (w 0x4c00e87f30006 0x8140a9842c801f 0x614269881b05ae 0x42c14680b1026e)))) (q (q (q (w 0x3c07880d50822 0x1fcc00187e508a6 0x1ffa007c013003a 0x74c0f881a115fe) (w 0x61409980b31722 0xb5c135833b0e76 0x7c403801b1036 0x1014009801d0fe6)) (q (w 0xc3f2800f0faa 0x201c00087fe805b 0x3ec269881b0852 0x3c3ea8013005a) (w 0x1b92016c0030fca 0xdc41d6852702aa 0xcec39d8b910292 0x6c40d82d70156))) (q (q (w 0x1ac085801f100e 0x248c01680f100ca 0xc3f2800f0faa 0x3e009801d0fe6) (w 0x14f428c86c90ffd 0x3c2ac85790af6 0xf3400187e5080a 0x25cc006808e8037)) (q (w 0x5bc184821d0102 0x102c002401f82e6 0x1600e87f30026 0x197c229877f0ffd) (w 0x1f940e383370faa 0x743f980130006 0x3c12c851f05b2 0xb639d80050f46)))))) (q (q (q (q (q (w 0xbe4cc877f0c61 0x17439d82d90ffe 0x143d1800f04b2 0x302c5a88904806b) (w 0x3c48d83f50aba 0x1fcc403802d0076 0xcec3ea402d803a 0xc3f2802d006f)) (q (w 0x248a016c8070e76 0x114c0cd404581be 0xb43808037009f 0x1fcc00987e5100e) (w 0xb6001873b003a 0x114c00780cf0069 0xd6009801d0fe6 0x8e428c89c503d1))) (q (q (w 0xfd45898a01061e 0x1fcc01682d9001e 0xec00287a3003a 0x246c01a40058e76) (w 0x143ff816d0faa 0x1cec00e87f3001e 0xc01d80451032 0x1c040278072800b)) (q (w 0xec0228819000a 0x3c00980030e76 0x1f0a002c01d0fe6 0xb6290899906c6) (w 0xc3c1cd8b4b065d 0x201c2eb83790a3e 0xfa437285390b62 0xd661c84e714d6)))) (q (q (q (w 0xd2016c02d0ffd 0x3c3f2805d04b2 0xc053881905b6 0x61401d8c3b0f46) (w 0x4c00e87f3000a 0x13d4120878c806b 0x4c4006809904e2 0x1b94041801f1722)) (q (w 0x1c04200872b031e 0x29c61d8c39006a 0xec0018013030a 0x3600e87f3000a) (w 0x3c02e82590059 0x614053881905b6 0x1f540098c3b0f46 0x1400680030942))) (q (q (w 0x6a009c01d0fe6 0x302c009870104e2 0x128429387d507ea 0x1401d800d08da) (w 0x16007801d0fe6 0x1e7a006c1a700a9 0x1e6a007c71d04a2 0x1c52009c71904a2)) (q (w 0x3143f3401b807e 0x7e59a864e803b 0x12016c8870fb5 0x19c52640358596) (w 0x268c3ed40378006 0x1400187c9006e 0x98c1278336806f 0x434445866308fe))))) (q (q (q (q (w 0x49c0d186110c2e 0x147c16d806310f6 0x11c4097403b80be 0x7143d687e108fe) (w 0x26943ef851f00be 0x1400e8035006e 0x19ac22a403f8006 0xfc086896b02e2)) (q (w 0x3401d80b5038a 0x1f843d6851f00be 0xb6c01a89a50fbe 0xc002801d006e) (w 0x1bec2008430801b 0xb6c250802f04b2 0x1f7c28f8451003a 0xbe0018005134a))) (q (q (w 0x17c0178aad0e65 0x1f6c01b87dd0352 0xd400187c9001a 0x16c5b28020801b) (w 0x146c17280f70912 0x1f7439986fb06c6 0x9cc22c802b00f6 0x1f7c08d87970702)) (q (w 0x1064001801d134a 0x140ff800d0186 0x4b44e986fa8057 0x54399846d0c22) (w 0x30c2d2845f123a 0x7420c802b005a 0x5600680050006 0x9d416b81fb0af9)))) (q (q (q (w 0x48437d80fb0802 0xc94308804d00b6 0x543f487dd0436 0x7fc06189a50fbe) (w 0x3420c802b005a 0x560028003003a 0x3420c80030aa9 0x12b411f400d802a)) (q (w 0x1fac03180bb0e6a 0x147c03a87ef0f62 0x134c0064015806a 0xb61ff80068057) (w 0x19b441388fb0f69 0x341a6835307ee 0x269402b402f806a 0x3201bc035000a))) (q (q (w 0x1d043da403b8982 0xfdc28f866d0086 0xd343dc87910f8a 0x1401a800d134a) (w 0x268c3f6403f8056 0x268c3f54043934a 0x13e1da8776808b 0x17c0158005002a)) (q (w 0x13a00ac00d006a 0x1e9c3cc8b77139a 0xec0218045002a 0xc02f8347007e) (w 0xac0028035001a 0xd40b08036802b 0x5600a800d0832 0x1ce4250877f0ff9)))))))) (q (q (q (q (q (q (q (w 0x14643bb8afd05b6 0x2ddc22880490ff2 0x344d287cf0fda 0xd402f8015000a) (w 0x8d428140378076 0x19c444c81e70b0a 0x2d441588ad132a 0x183c30a84d10996)) (q (w 0xb6c0818bcf0052 0x17c00a843b0eee 0xdc1bc80350a3e 0xac01d8803001a) (w 0x140018347000a 0x1284081801e8053 0x7e3fb873f08a2 0x40c19e843b0eed))) (q (q (w 0xa457e8347003e 0x5401580050006 0xd428f803b00be 0xbc006803706f2) (w 0xd3c58f401f806e 0x1844265827f0fe2 0x20140818bcf03c6 0x30c2028005134a)) (q (w 0x7c006847905b6 0x7c0b08035002a 0x6a006c035001a 0x3400180158982) (w 0x4244d18004803f 0x1c2c001800d003e 0xa3a014c00d000a 0x7d435886b90392)))) (q (q (q (w 0x13bc24280b90196 0x1dbc1b181a90aca 0xe9c28f80130b16 0xa423c8005001e) (w 0xc00680350036 0x20940458236801f 0x1b7c13086c10aa6 0xaac28188a70bd2)) (q (w 0xd942c3827f1026 0x22e414c8bf506da 0xb6c202865d1116 0x1c740148479001e) (w 0x147c001801b06f2 0x3400289a50e36 0x229c4204013806a 0xdec268810713a6))) (q (q (w 0x1014336869b1132 0x2ffa015c51f06f2 0xbe28f837b105a 0x106c01784d10199) (w 0xac00980b90196 0x11b424284730332 0x7c08484050832 0x6c38e802908f2)) (q (w 0x144d2871b0006 0x1c62009c035001a 0x4c2c5402f801a 0x144d2871b005e) (w 0xc006801b0052 0x13449d4013806a 0x7940c28631027a 0x2e406588910dae))))) (q (q (q (q (w 0x1dbc1b181a90166 0x26942d0851918ba 0x3c16d80350cba 0x115c00d802908f2) (w 0x7c08480050026 0x1392017c003001a 0x2724210818508ae 0x6c19d8737030a)) (q (w 0x1400984570052 0xc006801f0212 0x1afc0f74005805e 0x1b5c0f284850cda) (w 0x162c48580b90196 0x1dbc1b181a909de 0xbc1bc851f000a 0x11e401a800f05b6))) (q (q (w 0xc006801b0052 0x160e782ae8007 0xea2006c3fb07b5 0xcaa007c00709e2) (w 0x24a40a382b1039e 0x22d2009c28d082a 0x11e400e401f80a6 0x1fc315823c803b)) (q (w 0xa22014c00308da 0xc152402f8006 0xde00182b8806b 0xaa201dc003054d) (w 0xc076403f8006 0x11600180d28087 0x3ba024c00301b5 0xc142404d8006)))) (q (q (q (w 0x14e00182f6809f 0xc0202ac00305e5 0xc18140578006 0x16e00182ec80b3) (w 0x180202ec0030269 0xc1dd40618006 0x19600182ee80c7 0x12ba033c003080d)) (q (w 0xc185406b8006 0x1be001850a80db 0x3e2039c0030b65 0xc32440798006) (w 0x5e001801680f7 0x236203fc003084d 0xc32c40818006 0x21e00186e28107))) (q (q (w 0x1c42044c0030289 0xc141408f8006 0x256001875c8127 0x30a204bc0030ee5) (w 0xc31d40998006 0x27e0018822813b 0x2912051c0031085 0xc42640a78006)) (q (w 0x2c600182088157 0x8ba05ac00310c1 0xc43740b78006 0x11e00180468173) (w 0x6c205dc00310e5 0xc3ab40bf8006 0x32600185328187 0x1c2065c0030bf1)))))) (q (q (q (q (q (w 0xc2b740718006 0x33e00180d6819b 0x39a068c0030765 0xc0a540d38006) (w 0x35e00182f481ab 0x4aa06cc00301d1 0xc15140db8006 0x2b600180ac81bb)) (q (w 0x6e206fc003050d 0xc1f240e58006 0x3a6001830c81cf 0xb72075c0030369) (w 0xc1a540ed8006 0x38e00180e281df 0x4ea078c00305fd 0xc20740f58006))) (q (q (w 0x3f600181e081f3 0x462013c003004d 0xc18241078006 0xe00181108217) (w 0x1f206cc0d90525 0x27945e7406980d2 0x4364cb872080fb 0x43e15f801d1245)) (q (w 0x195c54782950669 0xfe401641118542 0x40c03e402d8136 0x26e0d0805880fb) (w 0x2e605c80810525 0x466024804d0525 0xd602680e50069 0xa4c02481150175)))) (q (q (q (w 0x12602780f9006a 0x82a035c2cd00d5 0x20c01f82c501d6 0x1160718293008a) (w 0x13c07c80fd0171 0x2e606780d88107 0x22b4338851b0725 0x266c0b480cc819f)) (q (w 0x277c32840cd80de 0x1ae035893281b3 0x9f207ec2cb00ed 0x9e223804f004e) (w 0x25a08ec92500ed 0x174406880978226 0x2bfc20184428227 0x6841644117822e))) (q (q (w 0x1bc02e80f28247 0x47c07d806680df 0x1a5c0d086190186 0x1cf405e89030252) (w 0x36c004806e817b 0x77c06c405380a6 0x25407d8031024a 0xc602f87eb0386)) (q (w 0xe8c1688c37148d 0x1be24284731802 0x1ac32f86110221 0xc64019824f00de) (w 0xddc1be85a50742 0x1fbc3d880311222 0x26943f6851d09de 0xd8c07e805f00ee))))) (q (q (q (q (w 0x2cc05740318fd6 0xc43fa805500ae 0x44c38b805f06c6 0x1fac28e811d0f96) (w 0x3f403b89a50fda 0x1da019c4c70f32 0x121c067405795b6 0x271c307861508ea)) (q (w 0x3fc02f8031024e 0x9c3e58c4106c6 0x1cd402b87170012 0x1fac07e87990066) (w 0x131c3f687ef0f62 0x45a004c077134a 0x2cc05c86450342 0x274027805d00b2))) (q (q (w 0x1fac0ab80d70146 0x24943e589a50fda 0x9e26380770012 0x2a444a6868907e5) (w 0x27b408f856917c6 0x1a4c30c88ad0ce2 0x240c01086970d1a 0x1ddc0cb84890122)) (q (w 0x1cd4620805300c2 0x17c3e58363004e 0x2406d8717124a 0x1ec43f684ef0a3a) (w 0x1dc4d284c70fd6 0x26269824301fa 0x174404b80c91711 0x8c0de40278012)))) (q (q (q (w 0x265c3ff40238126 0xc626980090fba 0x129c039800b000d 0x9c086400b831a) (w 0x28ea013c0090036 0x454494808f03aa 0x3c40408293082a 0xb2019c04f01f2)) (q (w 0x654020808d04ce 0x27a403283cf0232 0x2284550819d0142 0xb622280a9081a) (w 0xcbc1ea82590c8d 0x11d424383990aea 0x271c3388663059a 0xd8c30a8617015e))) (q (q (w 0x1cec61e8a8d00be 0x1e8a020c11b101a 0x3fc06740578112 0x183c30a8475090e) (w 0xe7c0908b0d100e 0x1cec61e836301f6 0x19402a87d500ce 0x265c3de80330092)) (q (w 0x135c449811b0062 0x8a024c32d0012 0xd8c02f80af0166 0x2c04387d50162) (w 0x384253805501be 0x1f5418c80408017 0xc400484d70f7a 0xc4005802d132e))))))) (q (q (q (q (q (q (w 0xcb402484d71126 0x15a005c0090236 0x9c298800b00ea 0x2e00484d71126) (w 0xb3a011c0c50fc9 0x1940e881d50642 0x146c01980f9100e 0x1464597804f0a42)) (q (w 0x135c44980230016 0x1712005c0310012 0xa4a011c8530e86 0x3e405c89b90026) (w 0xccc55a80668027 0xfc54082cd00b6 0x2e400980e500d2 0x30ec07c87a30632))) (q (q (w 0x15d2009c0090ba2 0x19bc1d1802d87da 0x192c3308101186e 0x274c3808b270d9e) (w 0x1ef42368473090a 0x19bc01680228083 0x1b3c32f86610202 0x58a016c363164e)) (q (w 0x1b3c32580c109aa 0x6ea024c319004e 0x1ef452382f1049e 0x267202ac31900be) (w 0x30426a80a502c6 0x11cc242804900aa 0xd8c013805f0f7a 0x197c18b40498062)))) (q (q (q (w 0x4044a680230c7e 0x233416885a50742 0x1d0c32340238632 0x8c092899d0c22) (w 0xb406084d5099a 0x135c18c8049138e 0x9c02f87bd0012 0x1e8c009803106c6)) (q (w 0x2405b87d51876 0x8e298800b004e 0x1f5420684450359 0x2447e846d0912) (w 0x30f424489388093 0x15639d811b0faa 0x10cc19f8491001d 0x9f4040804d01aa))) (q (q (w 0x154206844500f2 0x1e8c03081931502 0x13c011873b0092 0x16dc01380310012) (w 0x3e00489970016 0x3c01385210025 0x2a0402a40138062 0x2403081930106)) (q (w 0x1cec02487a30a42 0xc400580270026 0x3c28c8b2f001e 0xa043f2400b8012) (w 0x2600480270016 0x30f424483631341 0x2e39d811b0faa 0x1e8a004c4d30011))))) (q (q (q (q (w 0x13c47a400f81ea 0x4e55280ed000e 0x8e149806d12f1 0x1602783290009) (w 0x162011c1190045 0xf434880eb0476 0x8c0e982b3055e 0x14027803500fe)) (q (w 0x9e03280328047 0xb3423d83631575 0x42c022830f0fe6 0x1f543ff87210006) (w 0xcb427e835b0046 0x14013881901f2 0x75a018c0091036 0x2440d80eb01ca))) (q (q (w 0x2e402d803e8067 0x9ac1c38230806b 0x146c07b853d0886 0x26e414980e7082a) (w 0xc408d8c3d0ffe 0xcc01a873b05be 0x1f94013881901f2 0x206c01187d5000a)) (q (w 0x2419684fd06b6 0x4040288038807b 0x17d42ee808b06ee 0x50431186250c7e) (w 0xd540ae80bf027e 0x1a4c29f861f13da 0x240c07b86970d1a 0x70c106851b06c6)))) (q (q (q (w 0x1ef4406809501ce 0x46c61e87ff09de 0x1cec24482df0062 0x206407c8033006a) (w 0x1f5400287e5004e 0x13f41ad881b0046 0x2401e8011065a 0x57443f80be8073)) (q (w 0x1a4c028861f13da 0xd8c481800b0d2e 0x4401c80fb0a36 0x30f416f8489007a) (w 0x46c01980350e76 0x3e401388190062 0x1427787bd0fca 0xd6c40d80230faa))) (q (q (w 0x243ff832d09fa 0x280c347890c8017 0x3ac04f873b0912 0x1ba404a80e70386) (w 0x101423c80050ffe 0x13f41ad80230faa 0x2bba008c0091036 0x3ec3468095115a)) (q (w 0x1cec2448001121a 0x1c8400880e300b6 0x101423c80050ffe 0x206c01187d50016) (w 0x2419684fd06b6 0x140f587fe800b 0xd6c40d80230faa 0x24005832d09fa)))))) (q (q (q (q (q (w 0x161658009004a 0x3a005c0091035 0x2172002c2cb000a 0x3a400a400f8012) (w 0x3bc5af82210fe6 0xc6c2ce40118196 0x3c00887170e42 0x1426080168023)) (q (w 0x8e05a80a6802b 0x1fb449283b50fb5 0x1ec43f98777134a 0x8c02f80150fd6) (w 0x3c00880050012 0xd1c21a80168023 0x443ea87cb0e16 0x2b743894011800a))) (q (q (w 0x18c60540158faa 0x268c390804f01a6 0x56008800f002a 0x2439280db0f4d) (w 0x9c41db83cc8047 0x12c05081951236 0x268c05b8c0b088a 0xed44034025800a)) (q (w 0x135c055889300be 0x144d187ff0f7a 0x155c2ec40278012 0xec5b487008063) (w 0x10c250802f13a6 0xce00287ff0a42 0x8a40ec81190075 0xf8c2bc8007044a)))) (q (q (q (w 0x1cec16f832f049a 0x13c500858d0066 0x135c05588931346 0x1a4429c800d0aae) (w 0x18d43318031061e 0x9c59086150c2e 0x46c4d180250fca 0x3c196801500be)) (q (w 0xd1a003c0050022 0x1c00ac7d5132e 0x1ec3d140078022 0x1c00780151346) (w 0x5c3f940078022 0x1064003400f800a 0x1454787448023 0x1ac32f86a7020a))) (q (q (w 0x2034053881908f6 0x1ffc29083630f7a 0x1c84001830f0fe6 0x1400387e5001e) (w 0x1fcc260800b0f46 0x3e1ce88188007 0x148440680410059 0x5600280070ffe)) (q (w 0x41c1b884a512e9 0x441eb85d707f6 0x149c2ab8384804b 0x6245888437015a) (w 0x544e387010166 0x154012830f0082 0x42c605872100be 0xd8c40687a3001e))))) (q (q (q (q (w 0x1400580030ffe 0x7d2007c011000e 0x68404a88070386 0x37404f86e91402) (w 0x14846058203006e 0x1400380d10ffe 0x1c0436281b2802b 0x261c0d28bff151e)) (q (w 0x18d433886630862 0x185430b83e910a6 0x40c5e7899d0c22 0x54390845b00be) (w 0x14841b187bd101a 0x1c3f2810f0ffe 0xc3d180050022 0x175200ac00f0016))) (q (q (w 0x155c006857916de 0x14f4403865f0a72 0x262c2c589330b46 0x1cec16f8489101e) (w 0x1f940878405002a 0x1ffc3d18363001e 0x1400380030016 0x2f743c140038022)) (q (w 0x1d244298671130e 0x364ce86110c2a 0x10d400b8adb0e49 0x1fda007c0050012) (w 0xc004800f132e 0x12ec16683b8801f 0x68432f86ef00b2 0x143403588551146)))) (q (q (q (w 0x5941b18b090252 0x1c5c38c871b00e2 0x4400389a50cba 0x2564017809a802b) (w 0x49c3c086110e6a 0x1fac449836300be 0x18c0598015002e 0x14640028007009e)) (q (w 0x4c56d859b1816 0x10d400189a506b6 0x2b6c386400f801e 0x1e640018435002e) (w 0xc4cb8005001e 0x6c2608108801f 0x46c52d4013801e 0x44001800f0026))) (q (q (w 0x6c00c87dc8027 0x560038005001e 0x5e0098add0005 0xc56e807d0e31) (w 0x1400a84050026 0x1a540154019800e 0x11cc0cc80bb0166 0x42c580fb08da)) (q (w 0xc007801d0e3a 0x5400c80170026 0x5e0088005000e 0x13c00083790305) (w 0x2400380050ec2 0xcdc0ef8c168037 0x19b42dd8665104e 0x246448889cf0cea))))))))) (q (q (q (q (w 0x162c1bc836300be 0x1474001800f003a 0x5400b801909de 0x1c9200bc007000a) (w 0x2f3a00cc0090036 0xd8c02f8103001a 0x2b7438d859b0a32 0x5c3dc83590ff2)) (q (w 0x3c00e89a5002a 0x1400380130006 0x2b7404c8000801b 0x1e9c3cd879d0f2e) (w 0x26940078013001a 0x600480070006 0x36c0004003865a 0xd441f783c4801b))) (q (q (w 0x2c242e180c702b2 0x1bb4042801f121a 0x1ae44f6866d1146 0xd8c0ad857f0d66) (w 0x3e00280070a42 0x27dc0ed820315f5 0x1c844d2804f008e 0x400680050046)) (q (w 0x1ec00540138006 0x564d2800b8002 0xe5402c81230e05 0x200c06680d7119e) (w 0x440048005000e 0xb341d740178002 0xfac1f7861f00b2 0x3c04886970342)))) (q (q (q (w 0x65c58481290042 0x311c39f8029017a 0x1484030801700a6 0x200c40587f70ec2) (w 0x17c15e85310f8a 0x4c00680070016 0x1400880090002 0x2002c003002a)) (q (w 0x202a002c00500f6 0x12003c8030032 0x44005800d0e8e 0x144cb800a800b) (w 0x3400382bc800b 0xc0028009002a 0x100f6 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h36 h44 h47 h58 h59 h64 h81 h91 h92 h114 h120 h122 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756141 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4146 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),Z3380⟩,⟨Z287,(R u57 Z1254 57),Z2344,Z3670⟩,⟨(R u15 Z517 15),Z1544,Z2617,(R Z3915 u60 60)⟩,⟨Z814,Z1785,(R u57 Z2924 57),Z4041⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3467⟩,⟨Z405,(R (R Z1336 u92 92) u122 122),Z2368,Z3746⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u91 Z1584 91),(R u36 Z2663 36),(R Z3937 u60 60)⟩,⟨Z883,(R u37 Z1879 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),(R (R Z2221 u111 111) u123 123),Z3524⟩,⟨Z474,(R u85 Z1481 85),(R u47 (R u15 Z2389 15) 47),Z3787⟩,⟨(R u15 Z621 15),(R Z1653 u92 92),Z2771,Z3981⟩,⟨(R (R Z934 u81 81) u114 114),(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64),Z4099⟩⟩,⟨⟨Z172,(R u120 Z1215 120),(R u47 (R u37 Z2278 37) 47),Z3616⟩,⟨Z498,Z1517,(R (R Z2482 u111 111) u128 128),Z3861⟩,⟨Z698,(R u36 Z1724 36),(R u120 Z2842 120),Z4021⟩,⟨Z992,(R u101 Z1988 101),Z3319,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3412⟩,⟨(R u15 Z308 15),(R u121 Z1271 121),Z2348,Z3691⟩,⟨(R u15 Z530 15),Z1548,Z2627,Z3922⟩,⟨Z818,Z1810,(R u57 Z2928 57),Z4045⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),Z2156,Z3501⟩,⟨(R u65 Z437 65),(R (R Z1340 u92 92) u122 122),Z2372,Z3760⟩,⟨Z595,(R u91 Z1597 91),(R u120 Z2691 120),Z3943⟩,⟨Z898,(R u101 Z1894 101),(R u57 Z3112 57),Z4081⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2253,Z3546⟩,⟨Z478,(R u85 Z1493 85),(R u47 Z2394 47),Z3810⟩,⟨Z651,(R (R Z1657 u92 92) u128 128),(R u120 Z2794 120),Z3995⟩,⟨Z946,(R u101 Z1934 101),(R (R Z3205 u122 122) u128 128),Z4114⟩⟩,⟨⟨Z179,Z1219,(R u101 Z2322 101),Z3651⟩,⟨Z502,Z1529,(R (R Z2486 u111 111) u128 128),Z3875⟩,⟨Z710,Z1729,(R u120 Z2886 120),(R Z4026 u114 114)⟩,⟨(R Z1015 u28 28),Z2011,Z3325,Z4132⟩⟩⟩,⟨⟨⟨⟨Z35,Z4158,Z35,Z35⟩,(R u21 Z1078 21),(R u121 Z2100 121),Z3433⟩,⟨Z353,Z1288,Z2356,Z3710⟩,⟨Z547,(R u15 Z1556 15),(R Z2642 u123 123),Z3927⟩,⟨Z822,(R u36 Z1819 36),(R u121 Z2941 121),Z4065⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R Z2168 u122 122),Z3509⟩,⟨Z455,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2376,Z3775⟩,⟨Z606,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3950⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121),Z4085⟩⟩,⟨⟨(R u36 Z150 36),Z1188,Z2261,Z3566⟩,⟨Z486,Z1504,(R u47 (R u15 Z2400 15) 47),Z3820⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 (R u1 Z1677 1) 37),Z2823,Z4003⟩,⟨Z969,Z1957,Z3211,Z4118⟩⟩,⟨⟨(R Z190 u100 100),(R u120 Z1224 120),Z2332,Z3656⟩,⟨Z506,Z1536,(R (R Z2537 u81 81) u114 114),Z3879⟩,⟨Z722,(R (R Z1762 u100 100) u114 114),(R u120 Z2898 120),(R Z4031 u60 60)⟩,⟨(R Z1036 u92 92),(R u36 Z2029 36),Z3333,Z4136⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4165 u60 60),Z61,Z61⟩,(R u21 Z1086 21),Z2117,Z3439⟩,⟨Z401,(R (R Z1311 u28 28) u58 58),Z2362,Z3716⟩,⟨(R Z560 u79 79),(R u15 Z1563 15),Z2647,(R Z3932 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1842 36) u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4070⟩⟩,⟨⟨Z113,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3515⟩,⟨Z469,(R u21 Z1461 21),(R u47 Z2385 47),Z3782⟩,⟨(R Z615 u92 92),Z1634,(R u101 (R u85 Z2745 85) 101),Z3954⟩,⟨Z923,(R u37 Z1908 37),Z3166,Z4089⟩⟩,⟨⟨Z158,Z1199,(R Z2271 u100 100),Z3589⟩,⟨Z492,Z1512,(R u47 Z2437 47),Z3833⟩,⟨Z688,(R u101 (R u65 Z1703 65) 101),(R u120 Z2838 120),Z4015⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4123⟩⟩,⟨⟨(R Z270 u5 5),Z1229,Z2340,Z3663⟩,⟨Z511,Z1540,(R Z2565 u58 58),Z3907⟩,⟨(R u47 (R u15 Z740 15) 47),(R u36 Z1773 36),(R (R u120 Z2909 120) u128 128),Z4036⟩,⟨(R Z1040 u92 92),(R u120 Z2047 120),Z3340,(R Z4141 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4147 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z2064,Z3395⟩,⟨Z288,(R Z1256 u27 27),Z2345,Z3677⟩,⟨(R u15 Z519 15),Z1545,(R Z2618 u59 59),Z3917⟩,⟨Z815,Z1791,(R u57 Z2925 57),(R Z4042 u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1108 85),(R Z2142 u58 58),Z3488⟩,⟨(R u1 Z408 1),(R (R Z1337 u92 92) u122 122),Z2369,Z3749⟩,⟨(R (R Z589 u28 28) u44 44),(R u91 Z1586 91),(R u120 Z2678 120),Z3938⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z3105,(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨Z475,(R u85 Z1482 85),(R u47 Z2390 47),Z3789⟩,⟨(R u15 Z622 15),(R (R Z1654 u92 92) u128 128),(R Z2776 u56 56),Z3983⟩,⟨Z936,(R u37 Z1915 37),(R Z3183 u58 58),Z4100⟩⟩,⟨⟨Z173,Z1216,(R u47 (R u37 Z2287 37) 47),Z3618⟩,⟨Z499,Z1518,(R Z2483 u111 111),Z3866⟩,⟨Z700,(R u36 Z1726 36),Z2849,Z4023⟩,⟨(R Z1011 u28 28),(R u101 Z1996 101),Z3321,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2080 57),Z3417⟩,⟨(R u15 Z320 15),(R u121 (R u91 Z1274 91) 121),Z2349,Z3696⟩,⟨(R u91 Z541 91),Z1550,Z2630,Z3923⟩,⟨Z819,Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R Z2164 u122 122),Z3505⟩,⟨(R u65 Z441 65),(R u91 Z1379 91),Z2373,Z3762⟩,⟨Z598,(R Z1603 u79 79),(R (R Z2697 u100 100) u114 114),Z3944⟩,⟨Z899,(R u101 Z1895 101),(R u121 Z3132 121),Z4082⟩⟩,⟨⟨(R u65 Z130 65),Z1180,Z2255,Z3559⟩,⟨Z479,Z1496,(R u47 (R u15 Z2395 15) 47),Z3813⟩,⟨Z654,(R (R Z1658 u92 92) u128 128),(R u120 Z2795 120),Z3997⟩,⟨(R Z957 u27 27),(R u101 Z1936 101),(R (R Z3206 u122 122) u128 128),Z4115⟩⟩,⟨⟨Z181,(R u120 Z1221 120),(R Z2325 u111 111),Z3652⟩,⟨Z503,Z1530,(R Z2487 u128 128),Z3876⟩,⟨Z711,Z1732,(R u120 Z2889 120),Z4027⟩,⟨Z1019,(R u36 Z2016 36),Z3327,(R Z4133 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4159,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1079 21),(R u121 Z2102 121),Z3434⟩,⟨Z369,Z1296,Z2358,Z3712⟩,⟨(R u91 Z548 91),Z1557,(R Z2644 u123 123),Z3929⟩,⟨Z823,(R u36 Z1822 36),(R u121 Z2943 121),Z4066⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),(R Z2169 u122 122),Z3510⟩,⟨Z459,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2377,Z3776⟩,⟨(R Z612 u92 92),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3951⟩,⟨Z906,Z1905,(R u121 Z3144 121),Z4086⟩⟩,⟨⟨(R u36 Z151 36),Z1190,Z2262,Z3568⟩,⟨Z488,Z1506,(R u47 (R u15 Z2401 15) 47),Z3821⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),Z2825,Z4006⟩,⟨(R u91 Z970 91),Z1958,(R (R (R Z3258 u111 111) u123 123) u128 128),Z4119⟩⟩,⟨⟨Z258,(R u120 Z1226 120),Z2335,Z3658⟩,⟨Z507,Z1537,Z2560,Z3881⟩,⟨Z723,Z1765,(R u120 Z2901 120),Z4032⟩,⟨(R Z1037 u92 92),(R Z2035 u56 56),Z3337,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4166 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2135,Z3454⟩,⟨Z402,(R (R Z1312 u28 28) u58 58),Z2365,Z3718⟩,⟨Z565,(R u15 Z1569 15),(R u36 Z2650 36),Z3933⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1843 36) u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4071 u114 114)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1157 85),(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z471,Z1470,(R u47 (R u15 Z2386 15) 47),Z3783⟩,⟨(R Z616 u92 92),Z1635,(R u101 (R u85 Z2746 85) 101),(R Z3958 u60 60)⟩,⟨Z926,(R u37 Z1909 37),Z3178,Z4090⟩⟩,⟨⟨(R u36 Z159 36),(R Z1205 u56 56),(R Z2273 u100 100),Z3613⟩,⟨Z495,Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3835⟩,⟨(R Z693 u16 16),(R u101 (R u65 Z1704 65) 101),(R u120 Z2839 120),Z4017⟩,⟨(R Z985 u81 81),(R u47 (R u37 Z1969 37) 47),(R (R Z3263 u111 111) u123 123),Z4124⟩⟩,⟨⟨(R Z271 u5 5),Z1235,Z2341,Z3665⟩,⟨Z512,Z1541,(R Z2567 u58 58),Z3908⟩,⟨(R u47 (R u15 Z742 15) 47),(R u36 Z1774 36),(R (R u120 Z2910 120) u128 128),Z4037⟩,⟨(R Z1041 u92 92),(R u120 Z2051 120),Z3341,(R Z4142 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u57 Z2067 57),Z3397⟩,⟨Z293,(R u121 (R u91 Z1265 91) 121),Z2346,Z3689⟩,⟨Z521,Z1546,(R Z2620 u59 59),Z3918⟩,⟨Z816,Z1808,(R u57 Z2926 57),Z4043⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3491⟩,⟨(R u1 Z420 1),(R (R Z1338 u92 92) u122 122),Z2370,Z3756⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1588,(R u120 Z2680 120),Z3939⟩,⟨Z896,(R u101 Z1889 101),(R u57 Z3106 57),Z4077⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1169 85),Z2250,Z3539⟩,⟨Z476,(R u85 Z1487 85),(R u47 (R u15 Z2391 15) 47),Z3791⟩,⟨Z625,(R (R Z1655 u92 92) u128 128),(R Z2777 u56 56),Z3987⟩,⟨Z942,Z1931,(R (R Z3184 u58 58) u64 64),Z4101⟩⟩,⟨⟨Z175,(R u120 Z1217 120),(R u47 (R u37 Z2291 37) 47),Z3619⟩,⟨Z500,Z1519,(R (R Z2484 u111 111) u128 128),Z3868⟩,⟨Z708,(R u36 Z1727 36),Z2850,Z4024⟩,⟨(R Z1013 u28 28),(R u101 Z1997 101),Z3322,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u121 Z2093 121),Z3418⟩,⟨Z332,(R u121 (R u91 Z1277 91) 121),Z2351,Z3707⟩,⟨Z542,Z1551,Z2639,Z3925⟩,⟨Z820,(R Z1813 u100 100),(R u121 Z2939 121),Z4048⟩⟩,⟨⟨Z88,Z1128,(R Z2166 u122 122),Z3506⟩,⟨(R u65 Z443 65),(R u91 Z1384 91),Z2374,Z3763⟩,⟨Z600,Z1606,(R u37 (R u21 Z2710 21) 37),Z3946⟩,⟨Z901,(R u101 Z1896 101),(R u121 Z3137 121),Z4083⟩⟩,⟨⟨Z141,Z1182,Z2256,Z3563⟩,⟨Z481,Z1500,(R u47 (R u15 Z2398 15) 47),Z3816⟩,⟨Z663,(R u37 (R u1 Z1666 1) 37),(R Z2804 u114 114),Z3999⟩,⟨(R Z962 u27 27),(R u101 Z1937 101),(R (R Z3207 u122 122) u128 128),(R Z4116 u114 114)⟩⟩,⟨⟨Z184,Z1222,Z2329,Z3653⟩,⟨Z504,Z1532,Z2488,Z3877⟩,⟨Z718,Z1756,(R u120 Z2892 120),Z4028⟩,⟨Z1025,(R u36 Z2018 36),Z3328,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1080 21),(R u121 Z2106 121),Z3436⟩,⟨(R Z378 u16 16),Z1305,Z2359,Z3713⟩,⟨(R u91 Z554 91),(R u15 Z1561 15),(R Z2645 u123 123),Z3930⟩,⟨(R Z824 u79 79),(R u36 Z1825 36),(R u121 Z2944 121),Z4068⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),Z2170,Z3512⟩,⟨Z462,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2380,Z3778⟩,⟨Z613,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z920,(R u37 Z1906 37),Z3155,(R Z4087 u114 114)⟩⟩,⟨⟨Z155,Z1193,Z2265,Z3569⟩,⟨Z489,Z1507,(R u47 (R u15 Z2402 15) 47),Z3823⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2830 u56 56),(R Z4011 u60 60)⟩,⟨(R u91 Z971 91),(R u37 Z1959 37),(R (R Z3259 u123 123) u128 128),(R Z4121 u60 60)⟩⟩,⟨⟨Z261,(R u120 Z1227 120),Z2336,Z3660⟩,⟨Z508,Z1538,(R Z2562 u58 58),Z3895⟩,⟨(R u15 Z735 15),(R u36 Z1770 36),(R (R u120 Z2906 120) u128 128),Z4033⟩,⟨Z1038,(R u120 Z2045 120),Z3338,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3456⟩,⟨Z403,(R Z1313 u58 58),Z2366,Z3721⟩,⟨(R (R Z586 u16 16) u28 28),(R u91 Z1580 91),Z2651,Z3934⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1844 36) u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1159 85),(R (R Z2219 u111 111) u123 123),Z3519⟩,⟨Z472,(R u85 Z1475 85),(R u47 Z2387 47),Z3784⟩,⟨(R Z617 u92 92),Z1640,Z2753,Z3959⟩,⟨(R (R Z932 u81 81) u114 114),(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64),(R Z4097 u60 60)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1206 u56 56),(R Z2275 u100 100),Z3614⟩,⟨Z496,Z1515,Z2474,Z3840⟩,⟨(R Z694 u16 16),Z1712,(R u120 Z2840 120),Z4019⟩,⟨Z989,(R u47 (R u37 Z1972 37) 47),Z3317,(R Z4125 u114 114)⟩⟩,⟨⟨Z284,(R u57 Z1242 57),Z2342,Z3666⟩,⟨(R u15 Z513 15),Z1542,Z2594,Z3909⟩,⟨(R u47 (R u15 Z743 15) 47),(R u36 Z1775 36),(R (R u120 Z2911 120) u128 128),Z4039⟩,⟨(R u21 Z1046 21),Z2052,Z3372,(R Z4143 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u57 Z2070 57),Z3399⟩,⟨Z300,(R u121 Z1268 121),Z2347,Z3690⟩,⟨(R u15 Z525 15),Z1547,Z2623,Z3920⟩,⟨Z817,Z1809,(R u57 Z2927 57),Z4044⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1110 85),Z2147,Z3500⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),Z2371,Z3759⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u91 Z1592 91),Z2682,Z3941⟩,⟨Z897,(R u101 Z1890 101),(R u57 Z3111 57),Z4078⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2252,Z3545⟩,⟨Z477,(R u85 Z1488 85),(R u47 (R u15 Z2392 15) 47),Z3792⟩,⟨Z650,(R Z1656 u128 128),(R u120 Z2793 120),Z3990⟩,⟨Z943,(R u101 Z1933 101),Z3192,Z4102⟩⟩,⟨⟨Z178,(R u120 Z1218 120),(R u101 Z2311 101),Z3620⟩,⟨Z501,Z1527,(R (R Z2485 u111 111) u128 128),Z3874⟩,⟨Z709,(R u36 Z1728 36),Z2858,Z4025⟩,⟨(R Z1014 u28 28),(R u101 Z2000 101),Z3323,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4157 u60 60),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),(R u121 Z2096 121),Z3432⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1280 121),Z2353,Z3708⟩,⟨(R u91 Z546 91),Z1553,(R Z2641 u123 123),Z3926⟩,⟨Z821,(R Z1814 u100 100),(R u121 Z2940 121),Z4049⟩⟩,⟨⟨(R u1 Z90 1),Z1129,(R Z2167 u122 122),Z3508⟩,⟨(R u65 Z449 65),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2375,Z3764⟩,⟨Z604,(R (R Z1627 u16 16) u28 28),(R u37 (R u21 Z2716 21) 37),Z3948⟩,⟨Z903,(R u101 Z1898 101),(R u121 Z3138 121),Z4084⟩⟩,⟨⟨Z149,Z1187,Z2259,Z3564⟩,⟨Z484,Z1501,(R u47 Z2399 47),Z3817⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 (R u1 Z1672 1) 37),Z2806,(R Z4001 u114 114)⟩,⟨(R u91 Z967 91),(R u101 Z1938 101),(R (R Z3210 u122 122) u128 128),Z4117⟩⟩,⟨⟨(R Z189 u100 100),(R u120 Z1223 120),Z2330,Z3654⟩,⟨Z505,Z1533,(R u57 Z2490 57),Z3878⟩,⟨Z719,(R (R Z1761 u100 100) u114 114),(R u120 Z2897 120),Z4029⟩,⟨Z1028,(R u36 Z2022 36),Z3331,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),(R u121 Z2109 121),Z3437⟩,⟨Z400,(R (R Z1310 u28 28) u58 58),Z2361,Z3715⟩,⟨(R u91 Z558 91),Z1562,(R Z2646 u123 123),Z3931⟩,⟨(R Z825 u79 79),(R (R u36 Z1839 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4069⟩⟩,⟨⟨(R u1 Z104 1),Z1154,(R u47 Z2188 47),Z3514⟩,⟨Z463,(R (R u91 Z1393 91) u123 123),(R u47 Z2383 47),Z3780⟩,⟨(R Z614 u92 92),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),(R Z3953 u114 114)⟩,⟨Z921,(R u37 Z1907 37),Z3158,(R Z4088 u114 114)⟩⟩,⟨⟨(R u36 Z156 36),Z1194,Z2268,Z3570⟩,⟨Z491,Z1511,Z2435,Z3830⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R u120 Z2837 120),Z4013⟩,⟨(R u91 Z980 91),(R u47 (R u37 Z1960 37) 47),(R (R (R Z3260 u111 111) u123 123) u128 128),Z4122⟩⟩,⟨⟨Z262,(R u120 Z1228 120),Z2339,Z3661⟩,⟨Z510,Z1539,(R Z2563 u58 58),Z3900⟩,⟨(R u47 (R u15 Z737 15) 47),(R u36 Z1771 36),(R (R u120 Z2907 120) u128 128),Z4035⟩,⟨(R Z1039 u92 92),Z2046,Z3339,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3458⟩,⟨Z404,(R (R Z1314 u28 28) u58 58),Z2367,Z3742⟩,⟨(R (R Z587 u16 16) u44 44),Z1583,(R u36 Z2657 36),Z3935⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),(R Z2220 u123 123),Z3521⟩,⟨Z473,(R u85 Z1478 85),(R u47 Z2388 47),Z3786⟩,⟨(R u15 Z619 15),Z1646,Z2770,Z3960⟩,⟨(R (R Z933 u81 81) u114 114),(R u37 Z1911 37),(R (R Z3180 u58 58) u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨(R u36 Z161 36),Z1213,Z2276,Z3615⟩,⟨Z497,Z1516,Z2476,Z3854⟩,⟨(R Z697 u16 16),(R u36 Z1723 36),(R u120 Z2841 120),Z4020⟩,⟨Z990,(R u101 Z1985 101),Z3318,Z4126⟩⟩,⟨⟨Z285,(R u57 Z1245 57),Z2343,Z3668⟩,⟨Z516,Z1543,(R Z2615 u59 59),(R Z3910 u114 114)⟩,⟨(R (R u15 Z745 15) u16 16),Z1782,(R u57 Z2923 57),Z4040⟩,⟨(R u21 Z1057 21),(R u120 Z2053 120),Z3375,(R (R Z4145 u60 60) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
