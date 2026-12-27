import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 118210990497927) (lf 15906676909)) (node (node (lf 110511187370119) (lf 116561655005256) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 132505178595529) (lf 1126035161941164210)) (node (lf 99516071190661) (lf 34088551858198) (lf 123709622493337) (lf 3326217)) (node (lf 1297071879269580816) (lf 140200551833775) (lf 15436906723) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 119311039013063) (lf 13503584176538181550126)) (node (node (lf 9731940485) (lf 131955757547606) (lf 9731940485) (lf 9731940485)) (lf 132503030849705) (lf 6107603027) (lf 17114816699)) (node (lf 10256777027746147745798) (lf 106115288719513) (lf 14967070875) (lf 3211553)) (node (lf 55528894308389) (lf 869299194036617376) (lf 1062975421309026468) (lf 3342675))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 1794253) (lf 7584202860)) (node (lf 216182128902242312) (lf 3691421747) (lf 5704925252) (lf 140204578824415)) (node (lf 1677901832) (lf 4228341811) (lf 69825364451415) (lf 3162411)) (node (lf 125906229436549) (lf 11953868503918762827780) (lf 8781695141208057757862) (lf 3228003))) (node (node (node (lf 40134925950983) (lf 109963377180726) (lf 40134925950983) (lf 40134925950983)) (lf 7449600047) (lf 6375989319) (lf 1007699)) (node (lf 14161191059) (lf 4026966066) (lf 51682885550102) (lf 141303419248833)) (node (lf 7969822190145161560200) (lf 69823350956091) (lf 53332622934048) (lf 3195197)) (node (lf 10847144912193109417990) (lf 1630279) (lf 1080992019110232232) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 26391030841352) (lf 127007486173319) (lf 1957999)) (node (node (lf 110510650499205) (lf 126457259802696) (lf 110510650499205) (lf 110510650499205)) (lf 62125695672361) (lf 123709085556937) (lf 16577781975)) (node (lf 14295408773) (lf 105015777091735) (lf 1008925627905638552) (lf 3211535)) (node (lf 15100813465) (lf 35738356260913) (lf 55531981545509) (lf 3260743))) (node (node (node (lf 11074117765) (lf 1753174) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 119310502109321) (lf 140203907735759)) (node (node (lf 13758472325) (lf 131956428636256) (lf 13758472325) (lf 13758472325)) (lf 97318390276241) (lf 12470404365078758055954) (lf 2048236)) (node (lf 118207768879251) (lf 101716973658265) (lf 53332555817045) (lf 3326241)) (node (lf 55528894275589) (lf 9445602264933327044768) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 6241755205) (lf 7584186416)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 118761551708308) (lf 9445881521099734106302)) (node (lf 101715094462613) (lf 12819325083) (lf 12913288357382577635406) (lf 3309867)) (node (lf 1368103) (lf 125907840344261) (lf 132506789404901) (lf 3195245))) (node (node (node (lf 40134925950981) (lf 125356540198966) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 7449731087) (lf 679987)) (node (lf 12013756563) (lf 101716973625493) (lf 8191327264458147414166) (lf 3195139)) (node (lf 119859250946194) (lf 69823216705591) (lf 141302345490593) (lf 3326269)) (node (lf 100616656707719) (lf 56630687899719) (lf 62129722662957) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 1646665) (lf 69826572574799)) (node (node (lf 92919001391241) (lf 123159530176596) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 123709085556881) (lf 2056315)) (node (lf 30238247673875) (lf 9076653869361651925142) (lf 1794139) (lf 3277079)) (node (lf 106113677861009) (lf 35738289143856) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 13221798021) (lf 1966192) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 8560262138234951729288) (lf 140203773452463)) (node (node (lf 96216999387271) (lf 139653278580836) (lf 96216999387271) (lf 96216999387271)) (lf 106114751733905) (lf 14698602707) (lf 69827243663423)) (node (lf 118209782145171) (lf 833265998702641304) (lf 1567303803656110156) (lf 3309861)) (node (lf 99517413531813) (lf 55530505183301) (lf 60480052543526) (lf 3211615))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 486439342458830860) (lf 132507057856721)) (node (lf 1204243) (lf 12148170899) (lf 1761367) (lf 17249067249)) (node (lf 101715094446217) (lf 1126004372998078618) (lf 140202833862871) (lf 3244337)) (node (lf 56628540153895) (lf 125907571875973) (lf 132506789404841) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 12819226767) (lf 16040730831) (lf 2023635)) (node (lf 99516071190675) (lf 99517749035156) (lf 9076798001593970114710) (lf 3293443)) (node (lf 10738679948) (lf 11732696719620923932718) (lf 1153045214564909216) (lf 3277119)) (node (lf 127005338427527) (lf 56630687883271) (lf 1639371844329504812) (lf 100065222246416)))) (node (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 40136872591368) (lf 69826438094895)) (node (node (lf 7379382255801213173892) (lf 139652204838996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 2089211)) (node (lf 47832447000599) (lf 106115288719541) (lf 6241869851) (lf 3244315)) (node (lf 1351717) (lf 106115691323553) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 2617319431) (lf 105564391079976) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 745549) (lf 1144046262788145326)) (node (lf 113261375774854) (lf 8855301943827497320616) (lf 1744981) (lf 69827176546366)) (node (lf 963870385950048390) (lf 4228358203) (lf 69825498701915) (lf 3227943)) (node (lf 125906229469349) (lf 55530236715013) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 13758931085) (lf 9445818464107209818288)) (node (lf 369322658980085779) (lf 837769598330101906) (lf 52232641372183) (lf 141304358772929)) (node (lf 7969714099905612644488) (lf 1423171021246464044) (lf 1144037465621479630) (lf 3162419)) (node (lf 56628540137479) (lf 125908377182341) (lf 128108474212521) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 16040845519) (lf 2056371)) (node (lf 117110136283283) (lf 34638307680279) (lf 123709622509769) (lf 3178761)) (node (lf 35736342700049) (lf 106115691372719) (lf 1859683) (lf 3195205)) (node (lf 1035927981531652230) (lf 118211393167559) (lf 132507057823917) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 1245208) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 127007083520135) (lf 130307497500845)) (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 62126769446959) (lf 114912858284177) (lf 17114783975)) (node (lf 117108257235077) (lf 30239925518358) (lf 119311307448473) (lf 3178765)) (node (lf 1297089473536073744) (lf 864796144299327662) (lf 1876069) (lf 3162439))) (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 128106595147913) (lf 140203907735783)) (node (node (lf 95117487743109) (lf 139652339056726) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783057) (lf 5704933395) (lf 17181917420)) (node (lf 10256777044238889312262) (lf 101717107875993) (lf 14698569883) (lf 3244321)) (node (lf 55528088969221) (lf 1153027620231119024) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 3984766962290204639244) (lf 1794255) (lf 62129789829168)) (node (lf 216190375440793608) (lf 3959857203) (lf 6174711876) (lf 140204578824383)) (node (lf 17593863946248) (lf 4228341787) (lf 69825364418639) (lf 3195179)) (node (lf 810742502202318980) (lf 11953940561512800755716) (lf 9076843046387410583718) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 116560447045686) (lf 13745036271621) (lf 13745036271621)) (lf 4058562945784431820814) (lf 7449731143) (lf 1007667)) (node (lf 10403111059) (lf 3557179428) (lf 122610110881991) (lf 1157564758318907584)) (node (lf 155037179535378) (lf 35738356211759) (lf 6510329888) (lf 3244349)) (node (lf 100617059377319) (lf 47834058006599) (lf 1080992018976014504) (lf 3277179)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 26391030824968) (lf 127008023044231) (lf 69826572574823)) (node (node (lf 92919001325701) (lf 131954818023496) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 132505178579145) (lf 16577781943)) (node (lf 14295670933) (lf 105015642742935) (lf 977398781112287384) (lf 3244303)) (node (lf 12953329809) (lf 35738356260897) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1835104) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 8560262142083443769540) (lf 140203907735727)) (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 14430150867) (lf 2097388)) (node (lf 100615582834823) (lf 106115288604825) (lf 53332555767885) (lf 3178789)) (node (lf 10773132750418941878276) (lf 1153027619828400288) (lf 56631493189671) (lf 3293533))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 7315497029) (lf 132507192107241)) (node (lf 7674638256168252850316) (lf 11289668611578937106450) (lf 972894631594852500) (lf 9445881521099733975230)) (node (lf 101715631349911) (lf 16845889723) (lf 123710025195735) (lf 3326251)) (node (lf 30239724216359) (lf 112713432342661) (lf 128108608659657) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 495447641359433742) (lf 67076786634802)) (node (lf 14161240211) (lf 101167217918116) (lf 9076798002144061571222) (lf 3227907)) (node (lf 10403094669) (lf 69823216672815) (lf 141302345441489) (lf 3162431)) (node (lf 127005875314855) (lf 47833655336967) (lf 62129722466349) (lf 1179664)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 101716168319113) (lf 40136939708425) (lf 69826572574767)) (node (node (lf 110511187435657) (lf 125358553464916) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 132506252353737) (lf 8523833435)) (node (lf 47830433718291) (lf 9076626847213796245654) (lf 6376104027) (lf 3293463)) (node (lf 123705863905425) (lf 35738289143840) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 2080894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12483674284) (lf 8560262142083443769480) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607913) (lf 14430134419) (lf 69827243532351)) (node (lf 118209782145159) (lf 864792845495894168) (lf 1567305453124878412) (lf 3326245)) (node (lf 95119098552453) (lf 42336097181701) (lf 56631426072614) (lf 3244383))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 14027432133) (lf 141303419347153)) (node (lf 1812127763) (lf 12550856883) (lf 52232641470535) (lf 17249067233)) (node (lf 119309428007061) (lf 35738222026805) (lf 140202833862863) (lf 3260721)) (node (lf 56627600613383) (lf 125908377247941) (lf 128108608430249) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 116561118134336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 14027448463) (lf 2023603)) (node (lf 117108257235091) (lf 101167217803412) (lf 123709622509781) (lf 3318163)) (node (lf 10335977612) (lf 11732696719070832541742) (lf 1153045214564843680) (lf 3326271)) (node (lf 127005875298439) (lf 12027664488512367419398) (lf 1639370194458083372) (lf 105562780467216)))) (node (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034123428) (lf 4899520520) (lf 13503584177088541540430)) (node (node (lf 7379454313395251101828) (lf 123159664394326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494649641645491191824) (lf 8855446076609906966728) (lf 2056411)) (node (lf 47832446984211) (lf 101717107974313) (lf 6376087635) (lf 3293467)) (node (lf 29140078370853) (lf 141300197744817) (lf 1062977070778040516) (lf 3162451))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 745551) (lf 1144045712428351662)) (node (lf 1187857) (lf 8855234388183685070992) (lf 51132995625029) (lf 69827176415294)) (node (lf 1253401) (lf 4094124083) (lf 53332690001999) (lf 3260711)) (node (lf 125905424130181) (lf 55531042086981) (lf 131407143297191) (lf 3342687))) (node (node (node (lf 13745036271623) (lf 131953475846196) (lf 13745036271623) (lf 13745036271623)) (lf 3154436111) (lf 15906480269) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 1482805) (lf 51682885648454) (lf 17248952545)) (node (lf 7969822190145161576596) (lf 1423172670715232300) (lf 1843297) (lf 3227955)) (node (lf 10846928735012546469894) (lf 954875284611965060) (lf 132506789159081) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622121) (lf 14966972559) (lf 1859795)) (node (lf 10268876933) (lf 30239992635415) (lf 123709622509721) (lf 3211529)) (node (lf 53328528744465) (lf 140200686117047) (lf 6913040483) (lf 3227973)) (node (lf 1384489) (lf 127007486189767) (lf 16175177933) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 26391030841380) (lf 127008023109831) (lf 15906480301)) (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 132506252353743) (lf 17114783959)) (node (lf 117110136316053) (lf 34088551759894) (lf 123709622395033) (lf 3195149)) (node (lf 10805780625) (lf 1144019871287689390) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 119311039013061) (lf 132507192058063)) (node (node (lf 11611021453) (lf 125359358771296) (lf 11611021453) (lf 11611021453)) (lf 132504104607919) (lf 6107619411) (lf 17181917420)) (node (lf 10256777044238822162438) (lf 106115288703145) (lf 16846119067) (lf 3277089)) (node (lf 29140078338053) (lf 1153027620231119008) (lf 1892455) (lf 3195229))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 14631420108) (lf 62129789829168)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 117112149942421) (lf 140203773386943)) (node (lf 2147688456) (lf 8254906427) (lf 12913153249393756520526) (lf 3244331)) (node (lf 1026915284316102788) (lf 11953940565911115702276) (lf 9076870068535266164902) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 117659958689846) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 5302181903) (lf 811091)) (node (lf 12013723795) (lf 4026966052) (lf 118211661586583) (lf 3162371)) (node (lf 155037179789339) (lf 69823350956087) (lf 6510313504) (lf 3277117)) (node (lf 96218610196615) (lf 56630151028807) (lf 1941613) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 963883583378350214) (lf 62129856897103)) (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446957) (lf 114912724066449) (lf 16577650871)) (node (lf 117110136283269) (lf 7010591510958326464662) (lf 1008925627905540248) (lf 3211543)) (node (lf 15100813457) (lf 35738356162593) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 11074183301) (lf 1867876) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 7969930299079227113608) (lf 132507191861423)) (node (node (lf 1216014781417381894) (lf 126459138850916) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 106114751766673) (lf 14698586323) (lf 2089087)) (node (lf 118207768879239) (lf 864792845495992488) (lf 1567305453124927572) (lf 3195173)) (node (lf 10773348923201055662084) (lf 1613893) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 7315628109) (lf 141303419363565)) (node (lf 7674638256168252850312) (lf 12282405043) (lf 117112082825364) (lf 9445881518900173848766)) (node (lf 101715631349909) (lf 12550824091) (lf 140202833862875) (lf 3178801)) (node (lf 56628003282983) (lf 125908377215173) (lf 128108608659625) (lf 3260781))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 14027448519) (lf 2056439)) (node (lf 7748434236364146507923) (lf 101167217918100) (lf 9076770979996205891734) (lf 3252619)) (node (lf 10805747853) (lf 11732417495893935570990) (lf 1153045214564909264) (lf 3211583)) (node (lf 127004935774343) (lf 56629748359175) (lf 1639371844329701452) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 128105521160357) (lf 4899520580) (lf 69826438291535)) (node (node (lf 110512261177481) (lf 126458065109076) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 123709085524113) (lf 8523833403)) (node (lf 30238247673863) (lf 9076653869361651826838) (lf 6241869907) (lf 3326231)) (node (lf 123708011454617) (lf 35738289045536) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 8560262142083443753096) (lf 1144046262788341966)) (node (node (lf 95667176464518) (lf 139653412798566) (lf 95667176464518) (lf 95667176464518)) (lf 132503030800529) (lf 14698569875) (lf 69826438225983)) (node (lf 819738705199775878) (lf 864792845361676440) (lf 1826911) (lf 3162407)) (node (lf 125905692598437) (lf 55531042054213) (lf 60480052314150) (lf 3277151))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 3422740499) (lf 12282388627) (lf 52232641470487) (lf 17249067201)) (node (lf 119307817394313) (lf 35738221977645) (lf 140202699612375) (lf 3309873)) (node (lf 30239724199943) (lf 117111747289221) (lf 132506789388489) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 117660629778496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452239) (lf 14966972615) (lf 2056419)) (node (lf 12147925139) (lf 1499191) (lf 119311441764553) (lf 3326211)) (node (lf 10738630796) (lf 106115691405495) (lf 9445746397715736690848) (lf 3350935)) (node (lf 819750800968704134) (lf 12027736546106405347334) (lf 16175177957) (lf 109960827043856)))) (node (node (node (node (lf 4630814725) (lf 1376296) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 4899504136) (lf 13503521126143398363182)) (node (node (lf 1206988890464952324) (lf 125358687682646) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 106114751783081) (lf 1728595) (lf 2056379)) (node (lf 47832446984199) (lf 101717107974297) (lf 4501428942933745877018) (lf 3326235)) (node (lf 55528357437477) (lf 141300197695665) (lf 1062977070778040484) (lf 3277139))) (node (node (node (lf 1543626759) (lf 116559507521576) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 181425459019852) (lf 1974385)) (node (lf 26940249612297) (lf 8855301943827497320592) (lf 50583239802948) (lf 69826371108926)) (node (lf 18143619768329) (lf 4094124059) (lf 69825498701911) (lf 3309863)) (node (lf 99517413499013) (lf 46734412128261) (lf 9076870068535266394310) (lf 3162467))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 1062963875027648652) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 33538661834789) (lf 51682885648406) (lf 17248952513)) (node (lf 7969822186296669536392) (lf 1564735) (lf 53332690051105) (lf 3309875)) (node (lf 10847144907794660253702) (lf 1026932878649892996) (lf 1080992019110461640) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 131954281152576) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 8781650092566125265038) (lf 1859763)) (node (lf 12147957909) (lf 34638307581975) (lf 119311441666201) (lf 3227913)) (node (lf 53330676293657) (lf 140200686117039) (lf 194620404039779) (lf 3260741)) (node (lf 26940786663461) (lf 113812943986823) (lf 16175177901) (lf 126453501706256))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 22542538801160) (lf 118211393151111) (lf 1080994217999302828)) (node (node (lf 92918464454789) (lf 125357748158536) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 123709085573265) (lf 17114783927)) (node (lf 12147925125) (lf 105015777091751) (lf 1008925627905638600) (lf 3293453)) (node (lf 12953329817) (lf 1581121) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 10000375941) (lf 1736788) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 128107668906181) (lf 132507192058031)) (node (node (lf 13758505101) (lf 126458870415456) (lf 13758505101) (lf 13758505101)) (lf 106114751766697) (lf 5839151123) (lf 2097402)) (node (lf 100615582834835) (lf 106115288703129) (lf 1126021967331868826) (lf 3293473)) (node (lf 55528894341157) (lf 1153027620231053472) (lf 61029808365639) (lf 3244381))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1679437) (lf 7584202800)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 118761551708356) (lf 9445881521099734106334)) (node (lf 88520954929301) (lf 4501284810151336230938) (lf 12913288357932669026382) (lf 3260715)) (node (lf 1026919682631049348) (lf 117111747322053) (lf 9076870067985174806694) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 7449862223) (lf 811059)) (node (lf 14161207443) (lf 101716973740181) (lf 9076798002144061571270) (lf 3187075)) (node (lf 14698111123) (lf 69823350956079) (lf 141302345490649) (lf 3309885)) (node (lf 127005338443943) (lf 43435608825863) (lf 62129722662989) (lf 3342715)))) (node (node (node (node (lf 9798992004) (lf 116558433779736) (lf 9798992004) (lf 9798992004)) (lf 101716705222821) (lf 1035941177416278150) (lf 62129856897071)) (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 35737416572945) (lf 132506252353741) (lf 1144050110474928310)) (node (lf 1237015) (lf 9076653869361651925158) (lf 1008925627771322520) (lf 3227927)) (node (lf 15101075617) (lf 35738221944865) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 13221666949) (lf 1884262) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 8560226109437932765320) (lf 140203773452495)) (node (node (lf 1216014783430647814) (lf 131956697071716) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132504104607917) (lf 14295916691) (lf 69827243663455)) (node (lf 118209782161559) (lf 864792845495992472) (lf 1567305453124927564) (lf 3227941)) (node (lf 10773348927599370608644) (lf 46734412161093) (lf 60480052543558) (lf 3162463))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 1062946280693858444) (lf 6241755149) (lf 141303419347177)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 118761551593620) (lf 9408965512754617893054)) (node (lf 119307817394325) (lf 16845856923) (lf 123710025162959) (lf 3211569)) (node (lf 30239321546759) (lf 117111478853765) (lf 132506789404873) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 14966989007) (lf 2023651)) (node (lf 10268876947) (lf 828761849185206420) (lf 9076798002144061472918) (lf 3260675)) (node (lf 10738679956) (lf 96114251527134608856891438) (lf 1013431976446263456) (lf 3244351)) (node (lf 127005875364007) (lf 56630687948871) (lf 1639371844329701420) (lf 98965710602256)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 40136872591368) (lf 69826438291503)) (node (node (lf 110512261243017) (lf 131955623329876) (lf 110512261243017) (lf 110512261243017)) (lf 91880723694654925561987088) (lf 132505178546321) (lf 1702429936633724986)) (node (lf 47830433718279) (lf 9076653868811560468630) (lf 8255152219) (lf 3195163)) (node (lf 123708011454609) (lf 35738154827808) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 1543577607) (lf 100066832859176) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 647245) (lf 1080995317645164718)) (node (node (lf 113259362508934) (lf 139654083887216) (lf 113259362508934) (lf 113259362508934)) (lf 132504104607889) (lf 981902380739747986) (lf 69827176546398)) (node (lf 963853893275631750) (lf 1531963) (lf 53332690034775) (lf 3211559)) (node (lf 99517145063557) (lf 46734143692805) (lf 131407277777063) (lf 3293535))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 15906480325) (lf 8892402629997261095088)) (node (lf 5570224147) (lf 12550824083) (lf 47834326425623) (lf 141304358904033)) (node (lf 6789122479188201341064) (lf 1423172670715281452) (lf 140202699579599) (lf 3326257)) (node (lf 56628540203047) (lf 125907840311429) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 123158187999296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715618958) (lf 16040714439) (lf 2056403)) (node (lf 14295408787) (lf 34638307680295) (lf 119311441764505) (lf 3350935)) (node (lf 1318945) (lf 140200686117051) (lf 1153045214162190496) (lf 3178821)) (node (lf 1035923583082487942) (lf 12027736550504854511622) (lf 132507057823949) (lf 117657408552976)))) (node (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (lf 8560118005452542083208) (lf 114912455614661) (lf 13503584177088541343790)) (node (node (lf 1207006484530044932) (lf 126458199326806) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 97318524493969) (lf 5839167571) (lf 17114816731)) (node (lf 10256632912558071889926) (lf 106115288719529) (lf 14967070931) (lf 3178785)) (node (lf 29139809902597) (lf 141300197695649) (lf 1044961022799544484) (lf 3293523))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1695949) (lf 62129856946225)) (node (lf 144124534864314376) (lf 1466419) (lf 6174711890) (lf 141304358756543)) (node (lf 2147688470) (lf 8254890043) (lf 69825498701903) (lf 3326247)) (node (lf 125906229502117) (lf 55531042021381) (lf 9076870068535266394278) (lf 3195235))) (node (node (node (lf 40133852209159) (lf 105565330604086) (lf 40133852209159) (lf 40133852209159)) (lf 4228243471) (lf 1695823) (lf 1007715)) (node (lf 12013707411) (lf 32988906012708) (lf 47834259308566) (lf 17248821441)) (node (lf 7969822190145161576584) (lf 35738356244535) (lf 6510329948) (lf 3178813)) (node (lf 10847144912192706764806) (lf 1026937276964839556) (lf 1080992019110461608) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 139650862661696) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688745) (lf 123709085573321) (lf 1728691)) (node (lf 14295441557) (lf 34088551858214) (lf 123709622493385) (lf 3293449)) (node (lf 53330676293649) (lf 140200551866551) (lf 15504023779) (lf 3293509)) (node (lf 22542605918217) (lf 127008023060679) (lf 15906676941) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136a45cc3e909b5 0xc5245dc3ef0a76 0x1112186c30d0ce6 0x6f417943158aaa) (w 0xb3418848bd820e 0x41c0db82f2917f 0x230e24f84dc9183 0xdf61bb837d0465)) (q (w 0x2aa462c6610d75 0xb0417048c788b2 0x232e19382ec9193 0x2336342855709cd) (w 0xbfa467c3e909c1 0x6b4115836b0396 0x1b9c376872b0e8a 0x234600386e50dd6))) (q (q (w 0x234e339867d0b7d 0x1ae246ac119027d 0xbc1ee48d78c16 0x1a8c26384c90bea) (w 0xc0246cc4ad0d36 0x19a426e48db8cc6 0x1a8c33b84c891bb 0x2386160830091bf)) (q (w 0x12fa471c6990d45 0x19c427748e5893e 0x153c1fc84e989d2 0x239e1e784ca89df) (w 0x1f5c39d48e9821a 0x216c2fa88568e77 0xca4193883891d7 0x23be2bd85ae91db)))) (q (q (q (w 0x23c634c86d50d4d 0x238a479c1050991 0x1f843c848f58bea 0x1f363eb87cc91ef) (w 0x1a9a47cc1951055 0x23c440d48fb8d32 0x1b4c47d48fd9016 0x2214281889091ff)) (q (w 0x141428088809203 0x13f444d49019202 0x14144414903910a 0x208a481c90309f6) (w 0x19942c84905832a 0x21c42ec8878920f 0xc8c42f49099072 0xcac41b490b9072))) (q (q (w 0x202a485c90b0642 0x242c4048805063e 0x243e1ff85c2921b 0xb8a488c3ff09d9) (w 0x198435b49138582 0x202a48bc4db122b 0x24664768805064a 0x21da48dc3c7098d)) (q (w 0x20aa48ec8710a0a 0x13a248fc8250a0a 0xd9435d49218802 0x1c5e3f087169247) (w 0xbb2492c1871045 0xa9c11949278ce6 0x24ae195881c9253 0x54489492d9046))))) (q (q (q (q (w 0x97c12d82fe925f 0x24ce1e384ce9263 0x1aa249ac2b30755 0x124c2bb493788b6) (w 0x24ee2f286a89273 0x1c4a49ec5f50d55 0xcac41a46f38de6 0x2262389c8ed109a)) (q (w 0x225a41ac85d020a 0x1aea476c85b020a 0x1ee43cb493f8d22 0x2506115843d0e92) (w 0xbb24a1c1e90625 0x11a448b494585a2 0xacc1d1446588ca 0x245e200800e88d3))) (q (q (w 0x1d2e11586f70e95 0xc424a3c4ab0991 0x7a418649498d0e 0x253624f84c09297) (w 0x8ca4a7c6670b21 0x1f7438749518d3a 0x3f407f88508e1f 0x10c4229843292a7)) (q (w 0x1c5637b871492ab 0x1aaa4abc2450465 0x3dc26749598bf6 0xd941ca495b878e) (w 0x257e16a800e92bb 0x8ca4b0c1e30619 0x654426437f86fe 0x15ec2c8496390aa)))) (q (q (q (w 0x6240c3887692cb 0x15a62b486a692cf 0x1aaa4b4c1891055 0x152c490496b8bca) (w 0x25b60c481589243 0x25be15986dd0755 0xc4a4b8c6930d75 0x149a4b9c6710cfe)) (q (w 0xafc18949758d36 0x25e633484c092ef 0x1af23a4c7490455 0x59c293497b8c16) (w 0x182c2d7497d896a 0x231426e497f8af6 0x4b4094800e9303 0xc4a4c2c8291307))) (q (q (w 0xb3417649878d1a 0x4ac093800e9313 0x176c15982209317 0x263e0c383aa931b) (w 0x264620283fb1105 0x5824c9c36505fd 0xf342cf499581f6 0x266633482e0932f)) (q (w 0x266e21e88f70fa5 0x198c491499d8c3a 0x268629e8993133f 0x1fa24d1c6990d8d) (w 0x1f7437549a580de 0x26a60038745134f 0x10f400389a70f25 0x26ae16082de934f)))))) (q (q (q (q (q (w 0x136a4d6c7dd0f25 0x17fc2cd49af8a7a 0x26ce2ff859c9363 0xb5c4dac69d0d01) (w 0x26de16082fe85af 0x16424dcc0a7018d 0x1bdc37a49bb8342 0x1bde16880ec8deb)) (q (w 0x12f44dec6650b19 0x27061698680937f 0x26224a2c0f51289 0xd7449f49c381ea) (w 0x27160d08204927f 0x26224e3c2d30465 0x127c26d49c9820e 0x27361b289b69397))) (q (q (w 0xe924e7c69b0d01 0x19a425e49d186ea 0x21e41da887093a7 0x275e350823293ab) (w 0x12f24ecc2910411 0x198425f49db876a 0x1bb4375800693bb 0x9ac13283a28dd7)) (q (w 0xb8c33484be8ddb 0x9ac13283a693bf 0x278e038841893c3 0x279642783b510ad) (w 0x4fa4f3c74b0fb5 0xed443049e9821e 0x271c18849eb90d2 0xb3417549ed83de)))) (q (q (q (w 0xb4c1a5868093df 0x27c60f7823313da 0x106a4f9c1e70465 0xac41d049f580e2) (w 0x26a64d4822a93ef 0x8aa4fcc66305c1 0x199c17f47458e8a 0x27f60bb814493f7)) (q (w 0x10523c9c7930879 0x19e417849ff876a 0x280e14889c49403 0xb62502c97905c5) (w 0x2840ba40e981d2 0x1c403687ec940f 0x2826300859c8fdb 0x12f2505c6630d75))) (q (q (w 0x1b940034a0d8a56 0x43c27046e58dce 0x283e08a81428dcf 0x279a508c6990d91) (w 0x1aec130861d06c2 0xb041814a138d6e 0x285e1ec859e942b 0x133a50cc1a1040d)) (q (w 0x1c450c4a1b87b2 0x20fc29e88489433 0x334053849a943b 0x13aa50fc185018a) (w 0xd343404a218956 0x23dc3d8434f869e 0x288e2a488f7887a 0x1ada512c28f072d))))) (q (q (q (q (w 0xeb42674a278c26 0x28ae2f286429453 0x28b617186670b1d 0x822517c26d0171) (w 0x19942d74a3180e2 0x1ada51ac4df1467 0x8bc15c4a378c16 0xe1251cc267070a)) (q (w 0x8ca51dc22d045e 0x4da51ec37506f2 0x8ca51fc00b0012 0x153c2734a418c62) (w 0x12c42a584e69487 0x4c425984ec948b 0x241c2604a478d1a 0x15443654a49876a))) (q (q (w 0x1fd2525c68d06f6 0x1682526c07100d6 0x27542604a4f875a 0x294e2bd85b094a3) (w 0xbaa3bcc7e10ef1 0x295611782cf038a 0x295e02a80570625 0x250252cc4770c71)) (q (w 0x16ca52dc6150c2e 0x15fc2df4a5d8cca 0x2986024815e94bf 0xabc15289d10465) (w 0x197c2d749d18756 0x2996244857694c7 0x299e24f89e50981 0x29a6242854f0ae9)))) (q (q (q (w 0x2652535c54b0ae1 0xf842e34a6d811a 0xc4a538c60914df 0x29d60e48a73821e) (w 0x29de0af802102b5 0x107253cc0fd05e5 0x19e41764a7b80de 0x15ec1f485b294fb)) (q (w 0x2a0652e84de94ff 0x16ca541c6090d6d 0x1b7c3534a8587c2 0x2a261ba8232950f) (w 0x2a2e343837b061d 0xbca546c4f31441 0x292a547c0210046 0x297426d46d98db2))) (q (q (w 0x14c0fa4a4b87d2 0x1a92185c26b0616 0x182c44a4a5d8bea 0xfa44454a91912e) (w 0x99c4ab4a939142 0x2a5602585c292af 0xbb417982cf12ad 0x4142654a978756)) (q (w 0x2a6e33e82ea9533 0x107254ec6830b85 0x12ac54c4a9f875a 0x2a8613486c89533) (w 0x1a551c4550aed 0x152c27446f58dea 0x2a9e2a884e8954b 0x15fc2e486890b85))))))) (q (q (q (q (q (q (w 0x2aae0f983129553 0x2ab645b82931001 0xbba1bfc38106fd 0x9bc1874aaf8382) (w 0x22fc13583129563 0x1a741198ab3859a 0x1a2c45f4ab58cda 0x2ae62018432956f)) (q (w 0x2aee0e4835d0619 0x1ffa55ec60b0c85 0xc3a55fc291051e 0x9941864ac186ba) (w 0x2b1601481749587 0x1aa2563c57b0b65 0x2b2e2f28ac98d22 0x2062566c24b0d55))) (q (q (w 0x712567c7e90526 0x173c2194ad1879a 0x13c0624ad38926 0xa4c3fa4ad58092) (w 0xa4c3fd4ad79116 0x14c1874ad9915e 0x17dc1e4859a95b7 0x2b7e2bf85bc95bb)) (q (w 0xea61bc8ac30751 0x2b0e1df83bb134d 0x275a569c40315a5 0x18ae36686cb0c56) (w 0xf0c21e89ad0ef5 0x26b633a85a08d9b 0x2a5c1d24ae18d46 0xa412481c4952f)))) (q (q (q (w 0x231e01588c695c7 0x13ba027c04f145d 0xd3407444ef89f2 0xd3627b8a9881d3) (w 0x27b2465c0fd1195 0x150c23249ed8d16 0x27c634589f088cb 0x1a378c6f1000d)) (q (w 0x1bbc00346e98dd2 0x1bbe3a0822a800f 0x8aa3a0c7430455 0x1d6c165422b8e8e) (w 0x1d1e3ae82ca8e87 0x10f2165c7590595 0x1e4421e47598f1e 0x1d763ca843c8eb7))) (q (q (w 0x10f23c7c7970879 0x1e7c254443d8f32 0x1e563ce84a88f23 0x12a23cbc7a10951) (w 0x1f042be44a98f36 0x1e6e3e2857c8f33 0x15f23cec7bf0af9 0x1ef42be479f8f86)) (q (w 0x1e863f186968afb 0x1a5a3dec7e70d2d 0x1f7c3b546978fca 0x1cd63ef87348ed7) (w 0x1eba3c1c7df0f05 0x1f7c37747af8fbe 0xb2e3ef82ca8ddf 0x12a23acc7df0eb1))))) (q (q (q (q (w 0x1f7c2be44a98fbe 0x1c163f087048afb 0x1d82396c7e10e59 0x1f843d247618fc2) (w 0x1efe3f087c88f4b 0x1d02374c7e10dd1 0x1f843ad47418fc2 0x1e763f0879c8eb7)) (q (w 0x1cba37ec7dd0df9 0x1f7439c472f8fba 0x1dee3ee877a8e73 0x1d0a3c3c7dd0f0d) (w 0x1f743cc47438fba 0x1df63eb877c8f33 0x1e223a9c7d70ea5 0x1f5c00347898fae))) (q (q (w 0x8ae3eb822a800f 0x1bfa3aec7d70eb9 0x1ee438346ff8f72 0x1c6e3dc871a8e0f) (w 0x1dfa393c7b90e4d 0x1ee43c5477f8f72 0x1eae3dc87aa8f17 0x1bc23dbc7b90f6d)) (q (w 0x1ee43c746f18f72 0x1e463dc87908f1f 0x1cca3b9c7750ee5 0x1dd438e47338eea) (w 0x1cfe3ba873e8e3b 0x1da2380c7750e01 0x1dd439447698eea 0x1d5e3ba87568e53)))) (q (q (q (w 0x23623bac9ed0619 0x199c17147b98882 0x1f0e0d08a2c8f83 0x133c25783cf001d) (w 0xb0c4d447c58992 0xb840cf87c9858a 0x1a2c2e147d785ca 0x1a9a3efc1eb0fbb)) (q (w 0x1f8e26487e18cee 0x252215ec2670579 0x40c00747e586fe 0x112c4a047e781e6) (w 0x23662c785910476 0x27b642783e910b1 0x268c36582730705 0xfac37543838d32))) (q (q (w 0x28b626e84e1094e 0x28be42d860b10b1 0xbba54cc2950729 0x2b9e1668ae5836e) (w 0x3a574c4850ad9 0x68416f4aeb895e 0xa8c1568a8895db 0x1332544c3ab074a)) (q (w 0x2b541894aef875a 0x1ae2578c68d0266 0x19d434885c70c12 0x2bd60be856495e7) (w 0x2bde13382710189 0xb3c57cc02d05d5 0x2b8c0ba4a5594aa 0x269a57ec2f315f7)))))) (q (q (q (q (q (w 0x181a57fc4a30942 0x19b43534b018496 0x2c1629a84f09607 0x2542583c97905c1) (w 0x254635586a7048e 0x2c260e681d31351 0x712585c6990d95 0xbac176802d0496)) (q (w 0x2c3635586a70cf2 0xc3c0cc81c90409 0xbb2587c2cd13de 0x8ca52ac2cf14aa) (w 0x1baa588c2ad0546 0x7442d84b138222 0x178a58ac57b0c16 0x25c258bc5c707fe))) (q (q (w 0x179c21e4b198a72 0x2c76358866a9637 0x2c7e10482fd0281 0x362590c0f5001d) (w 0x1bc428a85190592 0x17409e855f087a 0x1ad43a5874900ca 0x58a28cc369163e)) (q (w 0x19e43544b1f81a6 0x29c17886071647 0x2c960ba8ae3014a 0x1e3c593c5e70c81) (w 0x157c29f85390d6a 0x13b2594c3690e92 0x8041824b2b8cee 0x7445294b2d8282)))) (q (q (q (w 0x1c3888124965f 0x2cce49d86489663 0x2cd63a0876d06e5 0x1a9a59bc111134d) (w 0x2cee35d8b398d22 0x163c2bc8b170b7d 0x2c5e0fd81c903fa 0xbfc0d182c71351)) (q (w 0x18fc58b4b3d840e 0x158a58bc63d0c12 0xe5a59fc6470d6a 0x2bfc25f4b418522) (w 0x179c30885189687 0xdac32486470bd2 0xc644108519905a 0x2d1e58887f0968b))) (q (q (w 0x14645a3868d161d 0x5ec5a28a550742 0x14661ae81fb02ee 0x1fc2587c3191041) (w 0x146459f4b458316 0x2cfe36a88328a33 0x2cfa059c0b30889 0x179c4d345198a32)) (q (w 0x1f3c2f94b478346 0x112c2614b498f1e 0x4445a38b490a56 0x82411f81cf0282) (w 0x157425f4b478416 0xc0433186690d76 0x191c3088b47027a 0x2d0a5a3cb190c92))))) (q (q (q (q (w 0x4fa5a5c06500ba 0x17437a4b4d8222 0x2d3e5a6814500ca 0x158c295853f0879) (w 0x2d4e5a78b518aca 0xb241804b559632 0x2d525acc11116af 0x274c1a34b47968e)) (q (w 0x1435d81630aba 0x1d2c0f0835b0d2a 0x10f438e873f0ed2 0x8fc58c85e70b16) (w 0x15745a5820b0412 0x10f43a586950d76 0x184c41685e70bd2 0x1924323860b0c22))) (q (q (w 0x58e1c382db1632 0x191c35785850cd5 0x130441685630c92 0x1bd409f80d501ae) (w 0x2d440a2806500ba 0x14645a381631632 0x58e36a8833104e 0x20a21adc17713d1)) (q (w 0x14a425e416382c6 0x5dc58783a48a33 0x14a429c856093a7 0x16240f08204968f) (w 0x81453a813e9697 0x2d463428b0a94eb 0x19aa5aac96b0c91 0xdec4194b5b8b12)))) (q (q (q (w 0xc644f74b5d9042 0x58e0b18b5496bf 0x208a5b0c6690601 0x1a645994b6382fa) (w 0x2d943718b5496cb 0x58e0b1863d0ab6 0x1d925b3c69d0d4d 0x2dae1ac8b698456)) (q (w 0x231a5b6c52b0ac9 0x5d42668b25049a 0xbc2463c10b0d52 0x2dbe085817515c6) (w 0x1fac592c10b1649 0x18f40bb817b16e3 0x19e44634b7383f6 0x13d452648c796de))) (q (q (w 0x42c46384c90316 0x18f40a284ab03f6 0x91612281c496df 0xc644f7819914e9) (w 0x2dba53ac68d059a 0x231a5b7c16316e6 0x231e31e81fb0956 0x115c178803107b9)) (q (w 0x1324266867909ea 0x12ac08586a70d56 0x2dd629a86ba96e7 0x18f42ad86e316e5) (w 0x3a0b1cb6f02c6 0x7442d94b6f821a 0x20a45b2816296ef 0x2d961fe842c82c7)))))))) (q (q (q (q (q (q (q (w 0x23325bcc10b0991 0x162c32448cd87f2 0x2b2e56586b696f7 0x10f43088b7d8c82) (w 0x1d2c29585290aba 0xbfa594c3691652 0x14ac4a04b7f8cc6 0x1aec2af86110d2a)) (q (w 0x2b0a5c0cb190d7a 0x14fc59684c3022a 0x2d6458c8b810aba 0x2b0e144827f1652) (w 0x2ca618281cf0de9 0x2e0603883b50839 0x20b25c1c1cf0605 0x2240674ac39586))) (q (q (w 0x1b541d34b858142 0x2c2a5c3c8331046 0x9e45c34b898daa 0x17943204b8b8522) (w 0x1b5458b88e3171b 0x20cc411882f0d0a 0x45409e8b3d03a2 0x2e2c1ae8b59165a)) (q (w 0x5dc144827f0522 0xdb2561cac3105a 0xc4258bc7730d2a 0x2bc40074b2d8632) (w 0x27bc4e489c315c6 0x20843f582cd0632 0x9e45618af19046 0x7ec0bb82930522)))) (q (q (q (w 0x2b0e41381631052 0xa4c13c81fb15e1 0x62c3f54b3d8522 0x208a5c7c2931717) (w 0x2cf45c7cb8f0522 0x2d4e5a38b52967b 0x2d4c5c8c8f11065 0x58c59e82911046)) (q (w 0x2b0e4148ac3104e 0x50a589c1151625 0x1c40a24b3d80e2 0x2b0c463882896a7) (w 0x1dc20b1c163171e 0xce41b8822b8456 0x116401583dc918f 0x42c0ba84cd1587))) (q (q (w 0x2e4e27a84c8971f 0x12ac4388b958216 0x164c03283c0972f 0xb1c3354b998416) (w 0x2e7634286ce9737 0x2e7e12a82570d71 0x1af25d0c6dd1061 0x238a5d1c25504ae)) (q (w 0x19a417f4ba58daa 0x173c41781d1097e 0x277435c86090cb6 0x1b7424b83a706ba) (w 0x7ec4188af10fd6 0x27760bd817d02ee 0x20cc1be85fd1749 0x5dc4ee8831170e))))) (q (q (q (q (w 0x27760be882302fa 0x2622578cb4f0879 0x1ac0a24b4f8632 0xbc41668332970f) (w 0xfc1034ba585e6 0x15925d3c05d0286 0x2ea60b1827913ba 0x1d3a5d5cb811049)) (q (w 0x2eb614d85f10f7e 0x17c25d7c3b51049 0x2eaa5d8c7590f8e 0x1b745b94ba99752) (w 0x5dc5b8c82716e2 0x2e5c4394b7382f6 0x2dce2088b7302fa 0x5ec0bb81fb16e1))) (q (q (w 0x21cc2558b8e972f 0x2ece0be8177172e 0x2e7a5dac23b1761 0x2dfe12a825316fe) (w 0xa6c5dbc6ef0e99 0x7ec5b98bb29773 0xffc2734b739752 0x8ec2f84ba98d12)) (q (w 0x2eee10181449767 0x13aa5dec3f90889 0x268a5dfc4ab09ea 0x188c4d14bc18da2) (w 0x50c10083029787 0x2f1e0328144978b 0x1e325b9cb730ac9 0x2d425e4c3f70dea)))) (q (q (q (w 0x1d0c3a24bcb8da2 0x187435c4bcd8682 0x2f4633385b2979f 0x2f4e0998131001d) (w 0x16ca5eac5870cd5 0x94c5294bd78082 0x15ec2c74bd984ae 0x130c1dd8afe97b7)) (q (w 0x119c2d74bdd897e 0x2f5a5f0c46117bf 0x1bac3a84bd7807e 0x2f961ae82fe97c7) (w 0xe8a5f3c57b0b19 0x1b744364be986f6 0x11342c94beb90be 0xdb435c4bed8892))) (q (q (w 0x2e7c14d861d044e 0x197c3b887570fb2 0x163c3ae843d0f1e 0x2eec5f68bb517b6) (w 0x2e1c29f85130aba 0xc644114bef8aba 0x50408788bf17e3 0x2ee434a86bb06ba)) (q (w 0x2e8c34682370406 0x2eb611d8bac97e7 0xb343468bf1061d 0xd0c06c86e897eb) (w 0x2ee614d8bb90e9e 0xf0406c852902c9 0x1db438b87790dd2 0x4f45dc822706da)))))) (q (q (q (q (q (w 0x81c038806500ba 0x1aec1ae8bf50392 0x164c333865f0cca 0x2fcc5f68bad0b1e) (w 0x1c5e5d1816302f6 0x158a3bcc4ab1725 0x2dcc5f58bef0e2e 0x4443744b9382c6)) (q (w 0x50c3a78bb9822a 0x8dc10181a30536 0x2f1c59b8bc497e7 0x2fb45da858f0cce) (w 0x113c04f4b37974e 0x1c2438180af017e 0x45408886e90dca 0x80c0d18bf30286))) (q (q (w 0x144c29f8b37046e 0x80c0a040af8aba 0x68c14d874f1772 0x8040a040bf846e) (w 0xbf4103444f8606 0x197c35d844f027a 0x2fb45d6858f0cce 0x2fe5bf817b017e)) (q (w 0x2e4c5bf80af0ac6 0x274a227cb7302c6 0x1c5c42f8b3b06ba 0x15742278163017e) (w 0x2dfc05740bf96e6 0x19e435340af97de 0x158a384c2f1089f 0x2fc5b98163015e)))) (q (q (q (w 0x2fe2268bb4815f 0x2f3a38bc17d1775 0x25043ad83610fa6 0x2fb42c78bdb0cbe) (w 0x144c29f80bf0e2e 0xa1413d8b7302c6 0x1d2c3e840bf815e 0x2fc2b149d39766)) (q (w 0x1aea057c0af02fa 0x2cde1b080bf8d2a 0x2cee36886d510f9 0x2cec43f86dd116d) (w 0x2e4e2898a229677 0x208a5d6c44d0b19 0x2f160578bb99722 0x20c25e7c3ff0b79))) (q (q (w 0x15ec5eb4bef8da2 0x2fd625584cc97e7 0x2e4a38bc7171789 0x2f6c0f04b9397da) (w 0x2e4e5c9856297ef 0xffc5fcc497085d 0x223445a88010b9e 0x1a643544bfb916e)) (q (w 0x13041d68bfb17fb 0x2ecc3e787ab0a62 0x2fbc5fd4bff8bca 0x2fb45ff8593075a) (w 0xeb447d8bfa97ff 0x2ffc35585e50b26 0x118459880d7158e 0x8045c985630876))))) (q (q (q (q (w 0x2e9c0a2805900e2 0x2f1c0be828f027e 0x2bc5b981630e2e 0x512057cbc502fa) (w 0x1d241af82ff0402 0x1f445d9858f0cce 0xa1413d86f50de2 0x4fc0888bc717da)) (q (w 0x58c0578bbb174e 0x2be5e2817d16e6 0x158a38bc5e50d45 0x12ac5ca4b738a7e) (w 0x2cb61668b2c9727 0x3a5cac17d0289 0x2e4c4134bbb8062 0x2f160a28071104a))) (q (q (w 0x20b25ffc05d141d 0x2dcc1b940af815e 0x8145d38bf69803 0x1d0439d819d0482) (w 0x2daa5fbc76d0ee2 0x300e1ca83970672 0x2e640f0873f0f01 0x2fb45d38b5317b6)) (q (w 0x300c0ce8241040a 0x1941054b99872e 0x144c2b14c038346 0x10dc2a48562980b) (w 0x1ebc3d58c050a62 0x15261ac875f0ece 0x1ebe25584f51221 0xb6c11283670a91)))) (q (q (q (w 0x2e641cb83950672 0x7fc1814b9985b6 0x81417e813e980b 0xd942a48c07833a) (w 0xe5419c82db1732 0x30043ad4549872e 0x2f6c5d381e10e6e 0x2dac0ce8241040a)) (q (w 0x14a4295833917ee 0x173c2174b9985b6 0x41c0074ba7892e 0x1a9c36888b303e6) (w 0xc5c5fd8699174a 0x4fc260810f075a 0x1a3416680d10946 0x1ac0cc88210dca))) (q (q (w 0x1d7c02c807100ba 0xd640a2820514a6 0x894130836704b2 0x7ec16d813b1732) (w 0xe5419c835d070e 0x2bc2a48c03072e 0x301c1ac454982c6 0x2d345ff80070eca)) (q (w 0xe5419c8c030a92 0x152605782db072e 0x21fa5ccc68d1659 0x2fee59d8bf791f6) (w 0x3341d382710465 0x125c15b869d0bfa 0x1fc45a286a70d56 0x29d44368beb10c2))))))) (q (q (q (q (q (q (w 0x51402c807100d6 0x152405781631046 0x9c65b98792815f 0x29d65ff86eb17f6) (w 0x7140b9800b02d1 0x9c4419417395c6 0x2d16152823284e3 0x2ffc37588f104e1)) (q (w 0x2d3453a8bc7169a 0x14ac29480af178e 0x2be0b18549178a 0x9c6255810b0999) (w 0x1aea2a4cafb1749 0x20cc1d38a7586ba 0x17f4348869d168a 0x20c436e86ab0d4e))) (q (q (w 0x15745b188f102ee 0x13a2057c163015e 0x43c57dc3e10a6a 0x2fee0578564978b) (w 0x1aea600c7d50c39 0x1a5435c4c038a7e 0x30262bc8590980f 0x2fea605c5fd11c5)) (q (w 0x12e45cb4c0d96c6 0x1fac15b89dc972f 0x5ec4138831104a 0x2e045b849dd972e) (w 0x5dc0bd8c0d13ba 0x58c0fd80af17f6 0x58e36888fa815f 0x277608781c9062d)))) (q (q (q (w 0x1872057c0af1059 0x1e1c3c94b718fb6 0x9ec1428748972f 0x30360858ba497f7) (w 0x16fa607c3670729 0x20a2608c62703de 0xde41d140af815e 0x305605c80c89827)) (q (w 0x1a34200813309d9 0x302c1bf86ca982f 0x13c260cc6990da2 0x1a743544c1b8956) (w 0x267e4cf8300983b 0x106260fc4050b8d 0x42c5a74c218772 0x30960e882069847))) (q (q (w 0x2ea2613c49d0979 0x10ca5d4c4f50956 0x3e42644c2987fe 0x30b634e86a49857) (w 0x1e3a542ca8509e1 0x1e4a617c53f0a72 0x1462618c53f0a72 0x182435e45198942)) (q (w 0x30d62f486409867 0x13c2157c2af1689 0x170a5a2c10f07c2 0xeaa61bc4f10cf6) (w 0x12ac4744c39856e 0x25541ef843091d3 0x2dbe07c8b6e9877 0x10aa4cfc365133d))))) (q (q (q (q (w 0x10aa61ec433004a 0x3e42654c3f87be 0x2be657c82ec9883 0x2d444d182730c6d) (w 0x13a408783048c6f 0x310e259800e96a3 0x238a622c0a702e9 0x19fc1784c478bf6)) (q (w 0xb441784c4995c6 0x313623886389897 0x158a627c06d0839 0x21a2628c41508c2) (w 0xe52629c8430636 0x146c3354c5597b2 0x316622b83dc98af 0x158a20bc3e1082d))) (q (q (w 0x10c1f94be197c2 0x317602c821c98b7 0x317e1b181d705fd 0x2c4c630c1d90605) (w 0x318e3a487450de2 0xe5a632c7d30c3d 0x1554273428b8516 0x31a611f81aa98cf)) (q (w 0x47a635c0e302d1 0x158a388c0070e22 0x4740ee4c6d82f6 0x31c61b2839298df) (w 0x3a639c47f0ae9 0x4040b04c758102 0x1b7c54b4c77811a 0x28463438a1098f3)))) (q (q (q (w 0xaea63dc6db0d45 0xdec1d24c7d848e 0xeac63e86aa98ff 0x32061da84c298fb) (w 0x56a555c68b1555 0xed420c4c83825e 0x321e025840e990b 0x322627584ed0a9e)) (q (w 0x163254ac0491529 0x4bc2754c8b8bca 0x323e08784dc991b 0x274263fc6d518fd) (w 0x25cc2764c918dba 0x11d42074c93825e 0x18341f285ae992b 0x56c0238160992f))) (q (q (w 0x2b461e78ad09933 0xf0a64dc10f1185 0xfd264ec6e50eee 0x18043544c9f88c6) (w 0x17e40df859c9943 0x2c1624e8b049947 0x329607780fb001d 0x55a653c57f0b39)) (q (w 0x2ac2654c0fb010a 0x12ac2764ab184e6 0x2b4656884ce9957 0x1ada656c11909b9) (w 0x45c37a4caf8c22 0x10f45168cb18226 0x91c1d14cb38f26 0xf8c232846a996b)))))) (q (q (q (q (q (w 0x1cbc3c944658c22 0x32de1d684c688d7 0x164265cc4ab098d 0xf342634cbb876a) (w 0x13fc5684cbd89fe 0x251e279894695a3 0x2a2265fc4930cb9 0x41c5574a89832e)) (q (w 0x330e4de84c09983 0x12fa590c1071641 0x137a662c5130a36 0xc9449a4cc78232) (w 0x131c01784c8926b 0x332e04589949993 0xbcc17682d11775 0x333e0be813e999b))) (q (q (w 0x19aa666cccd0999 0x14044794cd18582 0x124c27c856c91e7 0x4241e784ce99a7) (w 0x1b6c24c857299ab 0xfee1fd85bc99af 0xbca66cc6830c5e 0x1b1a66dc3290372)) (q (w 0x2e6a66ec6830c46 0x11fc2b74b9b867e 0x1a245e74cdf8a9e 0x338e34484ec99c3) (w 0x263a672c24b0385 0x1a244884ce78566 0x6e419282f29223 0x33ae2cc84cc99d3)))) (q (q (q (w 0x30fa265c3cd0995 0x13e42fd8c3f987a 0x238a676ccbf0926 0x7c0ac4cef8c02) (w 0x13b2678c0fb02ea 0x1562679c4eb08ea 0x33d627584ed08ea 0x13aa67bc28f0729)) (q (w 0x181a67cc4e700aa 0x101c2744cfb88ae 0x33f62fa859c880f 0x33fe2fa85fb07b9) (w 0x246a680c06d0285 0xc12681c4ab09ea 0x3fc2644d058392 0x342625584f71a0f))) (q (q (w 0xbc2685c4810869 0x1aaa686c2ed042a 0x6542b84aa39546 0x12242b74d0f8dbe) (w 0x12241e4842c9a23 0x34561e684ce9a27 0x3c416884b301d9 0x24842224d178252)) (q (w 0x12bc264492189de 0x30b62fa8c2c9a33 0x153c203c12d080d 0x100468989209a37) (w 0x132a490c081025a 0x15fc2cf4d13895e 0x25d62a589749a3b 0xe4268fc05902b1))))) (q (q (q (q (w 0x33e40074d2186ca 0x131c33b86a29a47 0x349e22984551a4b 0x34a634483ff0b89) (w 0xb04695c3650601 0x34be14a86469a5b 0x191a698c4b119f1 0x12cc4884d338522)) (q (w 0x34de31686549a6b 0x13a4040846f0859 0x2040ac4d39825a 0x34f620784e69a77) (w 0xc5a65cc3cd1971 0x12c42754d3f86ba 0x350e0bf8a989a83 0x1b626a2c67b0b35))) (q (q (w 0x33942cd46d98d32 0x351e33d8ce58b3e 0x57a689c0f31a25 0x352e0958d498102) (w 0xe5a6a6c18902b5 0x1b6c49e4d4f82fe 0x354e34683169aa3 0x1a8a6aac3211921)) (q (w 0x355e34c85f50da2 0x324a6acc1eb0625 0x356e34680490096 0x2882220c4410ab1) (w 0x32d44714a218d1a 0x357616682ee996b 0x357e0dc80f105dd 0x3586282809702bd)))) (q (q (q (w 0x7826b1c3450721 0xc6c1764d658e72 0xc6c0dc8d5c9acf 0x30f422b83de9ad3) (w 0x23741814d6b8856 0x13ac2058c429adb 0x18e2621c68909d2 0xb3c1754d6f84d2)) (q (w 0xa744944d718372 0x35ce345830e9253 0x16f26bac49f09bd 0x144c21e4d778d06) (w 0x1a243d74d79889a 0x270634589c08f5f 0x35ee1b4836b1281 0x76a6bec0310385))) (q (q (w 0x35fe2d785b304ba 0xd5a6c0c57f0fbd 0x4f42b14d838eca 0x1faa6c3c41b1b0b) (w 0x5f44014d8982fe 0x363636e86aa9b17 0x1bda60ecc1d0465 0x25d237bc4af01f2)) (q (w 0x122422249758962 0xdfc508448988fe 0x46446e83009423 0x37c17382d89b1f) (w 0x1f263e482e085cf 0x319e34284b118cd 0xb04162801d0e21 0x13a26c8c2e105ca))))))))) (q (q (q (q (q (q (q (q (w 0x16826c9c12f09f6 0x17346c046038c06 0xc0c02184de9b03 0x14f44c04d95823a) (w 0x1e3c34b4d9786ca 0x3340b680c89b33 0x5b60868ae48193 0x23a24a1c1331285)) (q (w 0x38c09b48e989ea 0x7bc52f4ae583d2 0x366e3c387d494bf 0x158a48ac91509b9) (w 0x367e29e8d9d82fa 0x28226d0cd5b02bd 0x13d42654da3837e 0x1c0403a4da58956))) (q (q (w 0x36a614a8b329b4f 0xf6a5e7c57f179d 0x43c2784dab88ae 0x36be4cd861e9b5b) (w 0x36c62df84770819 0x36ce095807f02ad 0xc3a6d8cdb10fbd 0x141449c4db585a6)) (q (w 0x36de19083a49273 0x36e622d824d0c0d 0x56c0ab80970a0d 0xf0c3be87649b77) (w 0x25c0ac476586ae 0x11be23785769b7b 0x15da6dfc6930cd5 0x297a6e0c49309fe)))) (q (q (q (w 0x14d42b14a5f8d16 0x34d60948d349b87 0x28426e2c03107b5 0x1972508c5fd0c46) (w 0x24426e3c5fb091e 0x12642ba491189fa 0x1b5467744998326 0x32e627a8cb88aeb)) (q (w 0x34d2677c5031a25 0x1b744ac4d1389fa 0x2b9e18d8ae69a6b 0x250a66fc4f919bd) (w 0xca46af49438d1a 0x36ce1918db29abf 0x324a3e2c4ff0f89 0x13f44904c938d1a))) (q (q (w 0x30663438c189243 0x2a2231bc6850c6d 0x19b45794a898dbe 0x11962a1846495e7) (w 0x1712676c6db19d9 0x357a2e0c5c10cde 0x12bc61545c585a2 0x357e0d089129857)) (q (w 0x10f26e4c1b116bd 0x26ea6e5c5290a56 0x19dc6754dcd8af6 0x33ae35386ab0e12) (w 0x18b42224dcf8216 0x85410784250cb6 0x115c0e2860707ba 0x133417682330062))))) (q (q (q (q (w 0x1a7434d824b0992 0x1c2435586770cf2 0x2032107c10b0d4e 0x5d210aca4d134a) (w 0x269635584259b72 0xb8a526c79b0cd5 0x1741034db98352 0x1b4c4d14dd183a6)) (q (w 0x37560e883029ba7 0x1aaa6ebc69b0d4d 0x12542bb4dd988ae 0x129c08984de9bb7) (w 0x184c3a44ddd87d2 0xb1416186b70de2 0x17a42c582e30cc6 0xce419d82fe9bbf))) (q (q (w 0x27ee4fd85b09bc3 0x3a6f1c25704aa 0xfa42d74de580fe 0x2bba6f4c57b1bcf) (w 0x2bbe26d8415093a 0x1a026f5c1190281 0x1aaa6f6c6990d0e 0x199425f4def8bfa)) (q (w 0x37ce01c81da9be3 0x269a6fac11309b9 0x230c26d811307de 0x1d6c3d885469bef) (w 0x37ee2f3858c9bf3 0x13c26fec6650762 0xc0a6ffc6850962 0x1882700c11b0592)))) (q (q (q (w 0xca46dd4e0384ba 0x381e11b81ae9c0b 0x382609480f102b5 0x20ca705c10505d9) (w 0x383e4148e0d8a7a 0x171a708c4570d51 0x15c2520c6831482 0x146c2af446f88de)) (q (w 0x9743234e138a2a 0x19846574e1584a6 0x385e27984c6995f 0x1904323823b1691) (w 0x386e28d87949c33 0xa2a6b3c2cd1acd 0xfc090428b82f2 0x13a270ec30105fe))) (q (q (w 0x250270fc0470096 0x16442c7844b0bd2 0x1a241ff8a449c43 0x1a4c2a086b6948b) (w 0x236e46d86b89c47 0x1302712c78d07e9 0x150c4a043bd877a 0xb0c1704e278a82)) (q (w 0x124424384449c53 0x38ae07b800e8923 0x38b603f81e90441 0x38be30886151165) (w 0x38c6378873d03b9 0x2f3a719c75d0f51 0x17342df4bcf8b96 0x21a271ac57f03d6)))))) (q (q (q (q (q (w 0x3742934e378342 0x163c22585f09c73 0x38ee0d0857b1b9a 0x19b433c81e30625) (w 0x1be271ec6a9183a 0x390603b8e3f8dca 0x390e3a2873903b5 0x3662722c5430d79)) (q (w 0x36663358bdd0a2e 0x1e84723c53d0d79 0xd7c5fd47a18cd6 0x1052724c393072e) (w 0x62c1d34e4b87c6 0xc0c33385b09c9b 0x4c42754e4f83a2 0xb8a728c4b30d1a))) (q (q (w 0x23c0074e538342 0x884011821a9cab 0x93612681749caf 0x56272cc31d1565) (w 0x288272dc12d1c3e 0x28c0624a21825e 0xe9a062c0851622 0xed42604e5d848e)) (q (w 0x150c1f184da9cbf 0x398e0d382de9cc3 0x1e4a732c31b13dd 0x1872733c53b0a6e) (w 0x78c4e34e6984ae 0x2aba4e3c30d0fca 0x1b3a557c101063a 0xebc4d34e6b86fe)))) (q (q (q (w 0x35663458d589cdb 0xf3c0818503099d 0x39c618d816c9cdf 0xc02739c1c914dd) (w 0x171a73ac2c10232 0x1a2c71a4e778392 0x39ee0d0820a9cf3 0x39f62df80570b79)) (q (w 0xfd273fc0711bd5 0x29fa740c7930f0e 0x4bc1894e8383a2 0x3a1e0e882fe9d0b) (w 0x3a1a744c1d10411 0x36c0b04e878582 0x4744d34e8b82be 0x3a3e0bd85649d1b))) (q (q (w 0x1702527c199149d 0x1c454f4e9187c2 0x389637a8e249d27 0x1b9e18b83e10dcd) (w 0x331a74ac68b0b8e 0x46474bc3030cd2 0x16746be859a9d33 0x3a6e3cc866a9afb)) (q (w 0x137274ec6b30cd5 0x1bc1044e9f8236 0x3a8e079800e9d43 0x320a530c05314c1) (w 0x4bc0af4c838642 0xbc06e800e9d4b 0x14f408c899e81bb 0x3aa6077800e9d4f))))) (q (q (q (q (w 0x382e166831d1c15 0x27fa755c71109bd 0x282c17f4ead87c2 0x4645b08cc69d5f) (w 0x385e2558e1696c3 0x1d02758c4ab1991 0x398a759c737047a 0x3ad67218e6386aa)) (q (w 0x2b1c75bc4d90609 0x8f4120858e9d73 0xd4c1aa874a9d77 0x10ca75fcdcb1d7b) (w 0xb145844ec18126 0x2f444c94ec38586 0x13f47604bd183a2 0x3b161da8dcc9d83))) (q (q (w 0x1d2763c19f0415 0x4745404e3f9c7e 0x5f41ca4a8187e2 0x3b2e39787449d93) (w 0xbaa4d0c1d11341 0x14d47574ecd8ce6 0x3b46038820a9d9f 0xd945e88eb71d5d)) (q (w 0x134c3354eb783a2 0x103e02b840e89a7 0x2f6a769c60f1281 0x361c2704ed58342) (w 0x14f42b14d8787d2 0x3b661df8df69daf 0xb9276dc6f10e79 0x179c4a04edd8332)))) (q (q (q (w 0x127425f4edf8bd2 0x3b8e0338b129dc3 0x1d12772c1990b41 0x1bd43cb4ee79626) (w 0x1644634858c9dd3 0x3bae16382fe98d3 0x3bb629f86150d6d 0x82a777c2c51661)) (q (w 0x502778c19d050a 0xefc2c84ef38226 0xfc45634ef58346 0x11242b24ef783a6) (w 0x2eb42b24ef9883a 0x17c5f14efb8762 0x301a5f1c29900ce 0x1c40a04efd86c2))) (q (q (w 0x3c06164866a9dff 0x15ba781c0710839 0x9641044f05892a 0x1d140e786ea9e0f) (w 0x3c2e14883909e13 0x1d12786c1191185 0xa341c84f0f8c26 0x3c4e11d86409e23)) (q (w 0xec420a4f158c8e 0xd4c14189409e2f 0xec01c8e969e33 0xd0c0b24e978232) (w 0x1cda78ec0d91e37 0x118420a4f1f8e82 0x3c7e78f81dc9e43 0x3c8e1b383610e91))))))) (q (q (q (q (q (q (w 0x3c963058a6311ad 0x10f26bacbf31ae9 0x1b7c3554f2788c6 0x286e0848a1a9e53) (w 0x16c2795c0fd1c09 0x182c51b8f2d8cbe 0x3f40878e049e5f 0x7645404f319186)) (q (w 0x96413085b09e67 0x40e081815c9e6b 0xe444db81fd05bd 0x1f044dd4f378582) (w 0x19223e0c1a1076a 0xed448349bb8482 0x33de0bf8cf6920f 0x8726dec4fd1b79))) (q (q (w 0x6644894f39838e 0x3cf623186469e77 0x45c374878507ea 0x127c46184db0226) (w 0x17408b81409e7f 0xec02182089e83 0x32c426f8f4387ea 0x3d163ad843d0f0a)) (q (w 0x3d147a3c4670c8d 0x5e454c4f45998a 0x11247a28f3e9533 0x3cfe24f84bf0982) (w 0x388c33586131695 0x1d6c39f80d50d26 0x3d0c3c2878d0dd2 0x2d2e26d8f3d0082)))) (q (q (q (w 0x2c2a79ec01d0415 0xfc426f4f458da6 0x39127a4ccb10dea 0xf0c366877f1e46) (w 0xd0419d83909e97 0x1b6c3534f4d8e8e 0xeec5d684bc9e9f 0x2b1c231861e975b)) (q (w 0x2ecc5ed81fd14a6 0x187e5ec87d10fb6 0x1d2421e8541166d 0x2f6c0fe8a530c2a) (w 0x1bc43e8861f1766 0x3bdc13d82851e92 0x3d4628b866a9767 0x1bc43d68f4d0a5e))) (q (q (w 0x38cc2974f539e92 0x137c66284611eab 0xb6c7a981131186 0x13041df84bf0892) (w 0x3d4e77b857b093e 0x10f46fb83ef17bd 0x296a5efc49f1e92 0x3d265298205033a)) (q (w 0x2f6a6bac3f11ae9 0x80c6628461176a 0x44c77988c309be 0xefc25f84491766) (w 0x20ba5d9c49f0982 0x2ecc4174f539ea6 0x14ba5d9cf530522 0x136c6588cc50f5a))))) (q (q (q (q (w 0x12fc260844909be 0x124c2844f53893e 0x2f0a7abc431085e 0xf847a94f598d16) (w 0x4ec26884b91eae 0x173c24f84c1075a 0x3d7621d852e9eb7 0x1e343d68f531e86)) (q (w 0x3d6c02c81411962 0x127c25f84c10892 0x13041df83b50b4a 0x3cfc4184f5b893e) (w 0x13041df83b51eb6 0xfd279fc5a5093e 0x1eb47adc52f0876 0x50408b8cb10f1a))) (q (q (w 0x13441f08f5700b2 0x12e47a98f5f8276 0xed425f8449075a 0x169424f84c1077e) (w 0xd043354f538b9e 0xa447a988309ec3 0x13025d9cbb31e7e 0x2ebe5d9849f175e)) (q (w 0x11245d9ce670ac5 0x45c08986eb097e 0x13041df817d027e 0x2ebe40e8baf093e) (w 0x3c8c2a18e69180d 0x3d4e14888309e7f 0x158c29d8dcb0ac9 0x269a7b1c17d1962)))) (q (q (q (w 0x3a047b2c1d11c02 0x11241da83bf1d2e 0x12fc2608deb198a 0x230c24f8cc708c2) (w 0x2ebc40e8f678232 0x1b7c35d887e975f 0x3da45f88b0c9ed3 0x20ac2c1882111fe)) (q (w 0x145c33587470682 0x2ebc16d84bf0a52 0x127c2bd88c30226 0x3bd45d686f117be) (w 0x45c089849f0af6 0x2e3443e4bf19186 0x21fc34c81630d52 0x21bc3458b2c9ed3))) (q (q (w 0x2d747b5c8f1116a 0x2e8c7834f6d9ed2 0x1a541b6813d1e0f 0x3db435b86bd0ac6) (w 0x2ebc7b6c10f0a5e 0x32c43d684bf0892 0x118c21d86e90eda 0x13041da83bf1c4a)) (q (w 0x2fc44618113022e 0x7825f8c49f09b6 0x3dbe103820b04a6 0x60a7b6c4631ed9) (w 0x11842ae843d0e52 0x3bcc26f813f00d6 0x12fc6628bdf0226 0x3bd477b8bf1175e)))))) (q (q (q (q (q (w 0x1ca624f857b175a 0x14ec09f8cb11b95 0x2f7e24f84bf0aba 0x1bd4779c05d0281) (w 0x141fa4f719962 0x32c47b8878509be 0x3daa7b9c43d0eb6 0x150c26f8b5d021e)) (q (w 0x208c7b9849f08c2 0x331422483b5077e 0x3dae24f84bf0982 0x3daa7b9c043040d) (w 0x3d9c5d78bf10e52 0x1b7c5864729903a 0x2d641648f1c975f 0x3a5c21e871d0dea))) (q (q (w 0x37ac6628449077e 0x331c23084bf0982 0x2fc608c88c3093e 0x372c35b8b170d79) (w 0x6bc11387469e3b 0x1cc428b8f6f0cd6 0x1c41f18cb30e6e 0x327437486f10f36)) (q (w 0x45c08981191962 0x1ada7b3c44909b6 0x3dd63548f6b8d22 0x22c44558d51116d) (w 0x3de647f882a9eef 0x355c4374f779eee 0x3dda7bdc86910da 0x16b4148838d0d7a)))) (q (q (q (w 0x2f1c103820b02fa 0xfa464e8017003a 0x1e943c58f5a9efb 0x3dbc0be87370e7a) (w 0xedc00b801d178e 0x136c16d8f7d1ece 0x45c0898119093e 0x12fc26088230892)) (q (w 0x7827adc8c3093e 0x381c0d78209044a 0x1ca47ad41af9ede 0xeac36f882a9eb7) (w 0x1a4451b4f7d8632 0x219c2fa8a8710da 0x3dd478e8f7d10d2 0x9e44788833070e))) (q (q (w 0x82c0bb81cd0b5a 0x5c00e8bc7040e 0x4641f483ef193a 0x136c46181170226) (w 0x127c25f84c10892 0xfd421d8f6c9e3b 0x1ce43d2878b0ede 0x747b787370e7a)) (q (w 0x3c747b383b7002e 0x230c08b811905b6 0x1304224838709b6 0x32723b7c49f097e) (w 0x45c0898f6707d2 0x3d6a3d2c44909b6 0x32723b7c7290ede 0x3c7626c811313ea))))) (q (q (q (q (w 0x3ddc7adc5430eb1 0x14bc3d188230522 0x5c00e820b0aba 0x3d042248f1d178e) (w 0x12fc39484c1198a 0x1e8a7b3c76f093e 0x23c429788331eb6 0x3c745e38f670aba)) (q (w 0x3d043b78cc50e52 0x127c25f84c10892 0x1c403286cc9eb7 0x3d6c26f814108c2) (w 0x12fc2608cc50892 0x1ca63b78729093e 0x19aa3b7c18f1055 0x1cc40d74f5b8d2e))) (q (q (w 0x3d9e37486f10e6e 0x73c21e83af1c49 0x15041b28eb7060a 0x3db624f84df08c2) (w 0x8227bbc8f110dd 0x21a2703c2071c0e 0x9841b84f7f969e 0x5c2098c9c86e3)) (q (w 0x5c20986cc9f03 0x3e0e26f814108c2 0x2f7c2ae80170289 0x2f7e24f84c1097e) (w 0x3e0a394c7291039 0x130422488c3198a 0xc127c1c49f097e 0x19227c2c8db0b5a)))) (q (q (q (w 0x3aec1ab4f87852a 0x68417282c31f13 0xd5471d4f8b909a 0x280a71dc1a105ca) (w 0xb0c71d83551612 0x3e2c40f81a105ca 0x145c712857b0cd6 0x1bc43b3852f0876)) (q (w 0x13042248117076a 0x3dc43e887ad097e 0x230c089849f09b6 0x28c412c83909613) (w 0xb743a4882317f6 0x14bc28b866b0586 0x1bc43cf8f710f5a 0x32741f48f6f0336))) (q (q (w 0x44c7c086e90e6e 0x46422484db022e 0x230c26084bf0f4a 0xd5a584cb09093e) (w 0x38ee11c8b6996d2 0x207a7c5c5ad0d79 0x82c411838f05ca 0x2c2400b801d178e)) (q (w 0x2c26394849f0982 0xb9412082c306ad 0x207c3e181a105c6 0x44c3788767070e) (w 0x3027c6c8c3022e 0x1d2413e820904b6 0x60c28b866b0586 0x3dbc0cd852f013e)))))))) (q (q (q (q (q (q (q (w 0x32740a283e90f3e 0x4647c687a51f02 0x32c43d686f1070e 0x1c0c37487370e42) (w 0x45c26d81130dca 0x12fc26084491186 0xb0c71d425b893e 0xe1c40f82e305ca)) (q (w 0x1e962d68f6e8e07 0x1c0a71dc3ef1281 0x74103820b04a6 0x2c2412d80650982) (w 0x3c7212dc729093e 0x12fc26084491e82 0x3d1a381cf83093e 0x1f4421e85f104fe))) (q (q (w 0x3aec7b886f10e92 0xb8c17282c50586 0x207c3e181a10b0a 0x13042248cc51e82) (w 0x1ca4381849f097e 0x1bc43a3458584b6 0x142c23f84448e07 0x1d1e394881e8a17)) (q (w 0x119c39b85af1edd 0x82c12989410e82 0x199c1618239040e 0x82c3a382e305ca) (w 0x504224801d09b2 0x12fc2608cc51bd6 0x96c2c2800100ca 0x1cfc3d2425b893e)))) (q (q (q (w 0x1616103843d1c32 0x1cdc6fb8d851edd 0x4641df81a10dd2 0x130446181170226) (w 0x127c25f852b0a52 0x32741f1843c8e8f 0x1e9608b81131962 0xb0c11c825316d1)) (q (w 0xb8c17282070416 0x5f43d2801d1613 0x14ac3a38f81028a 0x207c25f84c10a52) (w 0x230c26d8113022e 0x1ca412d8bdf093e 0xd540d382e484b7 0x1af428b8f268e53))) (q (q (w 0x1bc43a3cf230d76 0xefc3948cb10f4b 0x361608b81130892 0x19b44a889e1062d) (w 0x278636f86a7074e 0x3a78ec25b1039 0x5d40408ae31896 0x62407e8cf102b2)) (q (w 0x247643b8871123a 0x1f645fd8b4b0c39 0x19ac2bd83f50f16 0x248c1b3871101aa) (w 0x10459b86bb1c46 0x2132625c43b09b6 0x145c4018c4b123a 0x230c0878f1d093e))))) (q (q (q (q (w 0xed41df85830892 0x20643488f4e9897 0x118c1f78b4b0d6e 0x1b943ac8bfb0236) (w 0x112429787a30f56 0x12fc40984db0082 0x13041da83bf1186 0x3c9e4058b37093e)) (q (w 0xb34188868b105d 0x6741024f4f863a 0x1d1c5fd81e11ee3 0x24e23a3cb370e7a) (w 0xa445a54f8d8db6 0xd947a788209697 0x118c1f78e4506ba 0x112408788231eaa))) (q (q (w 0x207c461849f09b6 0x12fc78e8c4b1e4e 0x206a625c49f0982 0x187a793c81311fe) (w 0x1bc437a8f4d0522 0x187e2bd866b01aa 0x9641acc3590721 0x8140f08229044a)) (q (w 0x16247b78075051e 0x19ac3b0873f0e02 0xfd406a87850f1a 0x187e020861f1c4a) (w 0xd623b0c44909b6 0xb1c5fd8205033a 0x15ec0e8866b05f2 0x46c3788e250ece)))) (q (q (q (w 0x104087891d0ec2 0xbe6793858309b6 0x6242378a650889 0x279442e85050da6) (w 0x145c79382f910aa 0x3c7424f843b0a22 0xed41df85831186 0xd6678e880285f3)) (q (w 0x12fc3b0c4491ea9 0x3c9e24f891d8982 0x3d362e784930855 0x20ba7a7c8ff1065) (w 0x1414249842b0b9e 0x179432088251062 0x20cc36986990d46 0x118c1f083b5075a))) (q (q (w 0xbe41ac8f2707de 0x136c62584bf0982 0x3c400742f9893e 0xbe44154c4b83e6) (w 0x3e3e0c4893885f3 0x1a2c1898af91895 0x312e19382cd169e 0xc9c57ec0fd15f9)) (q (w 0xc9c4b38afc9f23 0xbe4401881f070e 0x19aa17cc5831e3a 0x145c71183f50b4e) (w 0x3e4e2978afd8876 0x1ddc3bd87830f4e 0x112464e83c301aa 0x6ba7cac4db0082)))))) (q (q (q (q (q (w 0x1d643c9872b0e72 0x17d42ea865c9f2f 0x1bd408d81ae9f33 0xfa421e87330e7e) (w 0x26227cdc3e30826 0x381a7cec0fd063a 0x6ba7cfc66b05f6 0x15f43cd872b0e7e)) (q (w 0x104c1f4866b1f43 0x248c3888f9501aa 0x3e527d1c4db0082 0x11247d185171f36) (w 0x230c41184db0082 0x3e2c43d4f95893e 0xc34189835d0d16 0x3e2e0e4831d059a))) (q (q (w 0x172c619cc330b81 0x217c17e81d110f6 0x213443c88711f16 0x127c26d83e1021e) (w 0x2bf471d4f8b8392 0x1cdc3a2874303c2 0x327c35e47438e82 0x1e2c3a183651d6e)) (q (w 0x3e2c59b828517f6 0x74105820704a6 0x3e5400183b7002e 0x127c26d80410892) (w 0x3d3c41547439186 0x19ac28b8f96993f 0x38ee7b380d51f42 0x1e6c39885171f3d)))) (q (q (q (w 0x3e2e379811e9ecf 0x1e2c3cf4f958e7a 0x10ec28b83f50cd6 0x1d0e3a18c9e9f2f) (w 0x21347cdcf9d10bd 0x327400e82069f3f 0x3e867c083e903a2 0x269e1db83e3134d)) (q (w 0x127c25f87430981 0x1d0e78e82f91006 0x19ac39985ab1c0d 0xf0c06a85170f02) (w 0x1042248c9d0d9a 0x3e8e36f83aa8b57 0x24f27d2c327032a 0x22944548fa78dba))) (q (q (w 0x3e3442d4fa99f4a 0x3ea442a884f12c6 0x16b4711858512c7 0x74105820704f2) (w 0x230c02084490b56 0x136c1f783e9070e 0x169c7114585893e 0x1b3406a85170cd6)) (q (w 0xfbc2c280171f02 0x136c020844907d2 0x6ba2c2c8c3093e 0x1ddc3c087350e66) (w 0x17cc32041af8786 0xfd423189630512 0x1cdc39e87bf0f16 0x741058f6f04f2))))) (q (q (q (q (w 0x38ea2d5c387035e 0x127c2d583b707c6 0x229a2d5c0410892 0x207c54388671896) (w 0x1ddc2be866b0d22 0x104c7c083c301aa 0x43c2c285ab002e 0x127c26d80410892)) (q (w 0x118c72245859186 0xbf417d8f971d02 0x3e0464e801d040e 0x1124020811b1f42) (w 0x1bd43788f668b57 0x3e0424f83b7134e 0x1124020811b1f42 0x136c2c285ab12c7))) (q (q (w 0x22aa2c2c8c3093e 0x16162c288f11e9e 0x16ae2e5857f1539 0x3c7440185850e85) (w 0xbe424f84bf0982 0x161637a87a485f3 0x1b8c329864f0855 0x193e2ad86a90d4e)) (q (w 0x3a045fd85ad1e91 0x1a4435b84630f1e 0xf843568b370c9e 0x194e405880d0a52) (w 0x17943a1c2910c91 0x312e35488190f4b 0x194c40d869902c6 0x134425c85091016)))) (q (q (q (w 0x127c26d80411e3a 0x3912329c55b1186 0x25042318563071a 0x25027b3cb3704f6) (w 0x1d127d4c3ef039a 0x39141b38d659aca 0x8247d48e8108c6 0x3e6c59b8ef11ece)) (q (w 0x1d240ce82069f57 0x39141b5836905fa 0x1bd43788dcb08c6 0x136c0208fab0236) (w 0x3eae29488c3093e 0x1d27b3c2851ecd 0x3ea43808ebb1a9e 0x15ec1f78f491b96))) (q (q (w 0x1bfc3a34d4f8a52 0x5fc1b380750e02 0x3a0423185631c8a 0x3e6c59b8f671a9e) (w 0x230c24f84db0082 0x1d1203acfab0a52 0xdac1b482fd1ee2 0x118c2b18e45017a)) (q (w 0x38fc37a86eb1b96 0x1047d580750236 0x1d6461849f09b6 0x170c1ae867d062d) (w 0x118c34585cf1c8a 0x3a0442c884b10b6 0x7247d4811b1696 0x43c77882090b0a))))))) (q (q (q (q (q (q (w 0x136c02083e10892 0x2e9c3f74701966e 0x158c699817f10b6 0x353c740885908c6) (w 0x2cdc7b3870100b2 0xeb403a884d13ca 0x136c02083e10892 0x160c29488c3093e)) (q (w 0x21ba03ac3b5077e 0x1b4435347019f3a 0x20c434c87010e8f 0x2d2e14887018e02) (w 0x187c34b833f1ac5 0x34cc380461f8f1e 0x3e6c5a5861f08c6 0x197c0fe858e8c3f))) (q (q (w 0xe3c163834705fe 0x19aa380cbfb071a 0x1d241c88b4b867e 0x72c17e82fb0b12) (w 0x17c438082090416 0x34cc0bf8e3f1de2 0x118c58f8f690ac6 0x1bc43e88dcb0e32)) (q (w 0x187c08d86f50dd6 0x127c26d80410892 0xed41df85291186 0xed4329881f00ea) (w 0x1d622483ad1e3a 0x1b3438a8003023d 0x248c231861f9b96 0x203432786910d6e)))) (q (q (q (w 0x1041f08449075a 0x194e356880b0a52 0xf8c20989631c75 0x112424f88b9076e) (w 0x142432947018082 0x1c662ad84b909a2 0x206c34c8d571895 0x1c0440a880b0e32)) (q (w 0x1c66461849f09b6 0x118c10382fd1c89 0x3e0464e8e81003a 0x258e020811b1f42) (w 0x187e29484490c3d 0xf0c0d78da70f01 0x6bc00b8f3c835f 0x187c45d856302fe))) (q (q (w 0x1c044b180411ece 0x127c26d84490a52 0x11244b18f9f1186 0x127c26d87010a52) (w 0x2e3258fc7191186 0x3a04354887d08c6 0x46c7d086991aae 0x10443c8f9f10fe)) (q (w 0x34cc7ce8f7a974f 0x312e020861f08c6 0x24c24b85cb085d 0x223440088b5116e) (w 0x16ac4594d4f9162 0x353c0b188af1116 0x81c699828f0392 0x3a0400e84630416))))) (q (q (q (q (w 0x46c7d08f81193a 0xf8422483ad1896 0x166a2d5c5290082 0x34cc2bf85cb11d6) (w 0x215c45d846310b2 0x187c0018fa091d7 0x213c47586cd1d02 0x1c6458f8ba70b56)) (q (w 0xeb478e80750e02 0x127c26d80410892 0x3e4203ac5291186 0x1c6640f85ab830e) (w 0x1d478e85831006 0x91c12882ba91d7 0xe941d0836d0dba 0x5dc1ae83451eea))) (q (q (w 0x158c72286b70176 0x22ec231876b035e 0x1041e186cd0eee 0x6be26d8963070e) (w 0x3a024b1c1870741 0xd7435e84630b5a 0x82c103827912c6 0xc9c0d78017003a)) (q (w 0x207c26d80411006 0x3ddc16688ca835f 0x17cc3e687249197 0xa4c14486410302) (w 0x158c0bb83ab1676 0x74231820b04f2 0x3e847c08c9d1d02 0x3c7419388cb0236)))) (q (q (q (w 0x127c26d80410892 0x1c961c385291186 0x200c39288f110b9 0x1d44758701035e) (w 0x127c26d88c31e3a 0x130417c85290892 0x25ea03ac49f097e 0x202a0d7cf2f1576)) (q (w 0x16ac40142f99f36 0x170a17cc2f90e03 0x24fc1d2472583e6 0x29d418848cb8d4e) (w 0xc42475c66d0d22 0x3e2c5fd4963947a 0x2c7e36986a69577 0x1faa5d3c69910ce))) (q (q (w 0x1d1c40c4c4b8326 0x1cdc7b747478d32 0x358e23186409a9f 0x136c6d3c0410e21) (w 0x31e271dc8c3093e 0x20244338327032a 0x9f43a24f3d969e 0x66c1aa82e484fb)) (q (w 0x82c1c48a0a9e93 0x5c00e82e305ca 0x13047a484490b0a 0x66c11c82e49ecf) (w 0x118c349843c9ee3 0x1b327bbc6bd0d76 0xfa41f7860b1c46 0xe243a58f769ef7)))))) (q (q (q (q (q (w 0x118c7aa4f8b84f6 0x3e4635d86bd0d26 0x104c1f481e10411 0x1d143bf87390786) (w 0x3e2c7c883671e46 0x6840cd8823166e 0x38ec16282e305c2 0x112446184db0082)) (q (w 0x3e2e24f84bf0982 0x23444d3836912e1 0x244c0d0819b193a 0x136c02082c10236) (w 0x12fc26084491186 0x3e2e7c58971893e 0x21f439c8a371edd 0x8e41298d510e8a))) (q (q (w 0x21dc43c86630586 0xb8c172820b040e 0xefc00b8f671226 0x13047c58003033e) (w 0x127c26d8041097e 0x3e2e78e80751186 0x1f0c17282410be1 0x67c4b84f9b8342)) (q (w 0xc844e849719226 0x258a4e8c869115e 0x21b433686790642 0x27446a886010d4e) (w 0x274636f86ab032a 0x1aec3cc83390e89 0x1a9c348866b144e 0x6840cd89d11ef6)))) (q (q (q (w 0x38ec16282e305c2 0x1b7c26d88c3021e 0x127c25f84c10892 0x1cdc51b81e0944f) (w 0x8e4129874113a2 0x82c10386630586 0xefc00b82e305ca 0x1040878a27033e)) (q (w 0x127c26088c309b6 0x355445749d192e2 0x184c35e4a2790d2 0x104c1f48f6e9ef7) (w 0x3e861b480be9f3f 0x2346160819b11a1 0x3e2c78e89d106b1 0xb1471d49d180ea))) (q (q (w 0x13040d083bf05c6 0x6844684f8b893e 0x27464e8882a91a3 0x3eae1298f7116d1) (w 0x13040cf80171611 0x2d3c4044b09893e 0x1ce47b74fad900e 0x3ebe10387451f52)) (q (w 0x3ec645d88b90d99 0x3ece34a83390d75 0x824791825d0d79 0x1da42098ba306ae) (w 0x372c740878f1282 0x3ed67d9852b0a52 0x118c1f18f4b0ec9 0xb847d88fb31f6a))))) (q (q (q (q (w 0x67c0cd8e3b058a 0x130446184db0082 0x12fc7c5852b0a52 0x2c2471d4765893e) (w 0x1d9417182c51ece 0x127c26d8041097e 0x3c7403a89711186 0x23d4436476593a2)) (q (w 0x238a4b8c86f13d6 0x22c445688af1422 0x22dc47f88a891c7 0x238c57085f513a3) (w 0x1912471c3ad12e2 0x191613f820904ba 0x25c6020819f0e21 0x369c00b8abb0415))) (q (q (w 0x1044b882e30586 0x191459d88e292e3 0x19ac2f982c30e8a 0xfa44d3879f0a2e) (w 0x3e0464e87d10822 0x66c37a86eb0de2 0x127c0cc819f0342 0x3e2464e4a118892)) (q (w 0x1ba43b187371f3e 0x12fc26084490dd6 0x230c24f84db0082 0xb8c161866705ca) (w 0x81c7d5820a8ec7 0xb941618763002e 0x13044b88a1105c6 0x127c26d8041097e)))) (q (q (q (w 0x1b4c45447639186 0xfa432488e3116e 0x190c4e848e38822 0x17d44718f970b4e) (w 0xeb441685a10bca 0x127c28b866b0af2 0x238e13d81a10332 0x1d643be83e30785)) (q (w 0x112429787a30f52 0x1dec1f483c293a3 0x238c33587450f32 0x127c1a989d10a2e) (w 0x238e0cd81a10892 0xfa4508c78f0f3d 0x1e3c7ad4abb87c6 0x19aa570c3e31576))) (q (q (w 0x238c5dc4b098f3e 0xc16282e305c2 0x10425f84c10ec6 0x1d4461849f09b6) (w 0xc5a3b1c7651e3a 0x9fc3a248e38d0e 0x11342f94e3b8512 0x9f6143827c9e97)) (q (w 0x9f41298e3f040d 0x3d7213ec6eb0e8a 0x17b41214287886e 0x269c3cf8f508487) (w 0x12fc26081a10892 0xfa424f82c11226 0x13042248c9c8bdb 0xcfc3de4e3f897e)))))))))) (q (q (q (q (w 0x67c48947bd8a2e 0x357c2f68e3e9eb7 0x46c7ad86f1093e 0xc9c40f45ed823a) (w 0x19aa7b3c1571ebb 0x1d27c4c2ff068a 0x1d8c46184db0bda 0x2d2c1704763893e)) (q (w 0x2aec4d382c515c2 0x14ac2608abb893e 0x157c570c49f0a52 0x127c46184db0082) (w 0xe2c2be87a09f17 0x158c3bb877d06a6 0x22ec23183c305c2 0x25c430f8003058a))) (q (q (w 0x230c24f84db0082 0x230c2f6852b0a52 0x17b67c5849f09b6 0x1df664e8f811d8d) (w 0xcfc3358fb10f3d 0x1dfc0cd876906ae 0xf0c17082e30f02 0x3eba3d0c003058a)) (q (w 0xb8c10382c304a6 0x1df40cf8f5b1ee2 0x17b43d08c9d1f02 0x230c24f84db0082) (w 0x130429585291f16 0x289c40a45ed893e 0x17b425f47a190f2 0x3c743b28763093e)))) (q (q (q (w 0x2d3c43745ed80ea 0x38547cd476590ba 0x1d2413e87d1138a 0xb1416186f50de2) (w 0x14ac1df83b50482 0x13043e182e305ca 0x136c02081a1097e 0x1d8c78e849f1186)) (q (w 0xc9c179427d8bda 0x1d613e80748bdb 0x1804343837f1615 0x1a6452e86a310da) (w 0x1b4c36888a884fb 0x22ee1618bfa8ec7 0x9f24b8c3eb1575 0x14d4513c82d17de))) (q (w 0x1df445d82e29577 0x1b340018001033e 0x19d4772477d92e2 0x47c16286a905c6) (w 0x106c1e148bb875a 0x136445d8001006e 0x8bb8892 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(39,13825794191),(58,756656420283916329),(87,8412530502476195242009),(89,981896878684758151),(95,69825297104955),(98,477901076598062975933941399685),(100,7674638250120938897544),(110,108312298430598),(116,100067639189659),(129,65289853400911829846261893),(177,2089201),(182,7859141737249454235781),(185,68916815336214100289298580),(215,55617339886213690410459230),(263,140752790921397),(266,900803498021822473),(277,175375997321260),(289,7383074424523957625205679032926220),(290,1026918033095172228),(294,130303739035796),(301,756652571858640921),(312,118211795779765),(318,9445881509553250369590),(323,191321466445903),(325,292766964148019217),(343,132504104681649),(350,8855301951524280041616),(357,14351828127814722674706),(363,1108009767241474195),(371,837771247731761301),(380,8412530541507381739544),(389,105014636109975),(390,855785096552431766),(394,1148540514956067020),(422,968391031027835033),(423,1108009767241474203),(428,92369177993301),(429,10805764121),(440,11732696745459514335290),(446,140200686117036),(447,140200551833772),(449,77380661402821426062770358),(468,77378373727311667563593878),(478,46734747738117),(509,74357719601440902302261449),(515,8191327264457945718919),(519,1035941177416278183),(523,109406306467848),(530,1080994217998942356),(542,224306412503116),(544,1144037465621381325),(551,2097331),(562,572019280922140745),(564,9445818439365110988969),(565,161084493905996),(567,1153045214162182304),(580,123709689569481),(584,123709689569425),(588,77380144799411771630887057),(596,14351972260597132320786),(613,8449581680390569533588),(617,4501446958981254275122),(628,999917878962077846),(631,1013428127551529110),(645,557138912142440935867090043032),(652,53332421550148),(676,68915856083002069695529108),(692,137454054793377),(698,140203102052525),(702,213861857525859),(706,21103401209868102256751613842127110148),(725,1026926830060634265),(736,1071984270166769830),(738,1031423831812808851),(758,869294244891926676),(769,8449626711987856973988),(783,136129065544298844013302790117086199996422),(789,77380661402831873436532908),(795,77380661375804228358561998),(802,508966134675218440),(807,628949105790597866204608069729),(809,161647928790376701513041126537746420684909263003516951),(843,1819523526945357882),(870,30226466255621554296102916),(876,1148541614467588279),(882,213856219611140),(883,609126650398519927660924878935),(884,216055242866692),(885,218254266122244),(886,1153027619828392103),(887,213858904293420),(888,222652312633348),(889,3318039),(890,224851335888900),(891,959366236768223379),(894,3252489),(895,3318025),(896,1026926830060634136),(897,17531416866987303042596868),(898,3219725),(899,3318029),(900,140749636403348),(903,3252503),(904,1992356458997280194564),(905,833250047998459944),(906,3350807),(907,17181917293),(908,1026926829188096052),(909,3318043),(910,3350811),(914,74357498236005667501957255),(915,3318049),(916,55529699713069),(918,3219749),(919,3252517),(921,3350821),(922,3186983),(924,3252519),(925,3285287),(927,3350823),(928,216057927548972),(929,62129655259177),(930,217707194990636),(931,140197934006296),(932,222105241501740),(933,224854020571180),(937,3285297),(939,3350833),(940,213861052039244),(941,216060075294796),(942,220458121805900),(944,432396697558696005),(945,141304357847136),(946,9371815265544851341364),(948,3350845),(949,3187007),(951,12953329760),(953,3350847),(954,8523251547150365327510),(956,118211795820692),(957,3252549),(958,36904321425680708462009033366488882803350140526633),(959,3318085),(961,3187015),(963,3252551),(964,3285319),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14757800630218742456338),(971,15052948535398095282194),(972,218259904036963),(973,224307217989731),(974,216060880781411),(975,222108194734179),(976,68914675180595588157063192),(978,130299711725609),(981,3318109),(983,1040449725718405270),(987,3318111),(988,9445818453660507218120),(990,1837537925454864445),(991,3219821),(992,454910296507981865),(993,59380406329385),(994,1013427027636813958),(996,2213848004917117108228),(998,3285357),(1003,2213848004917117394950),(1006,8560329705973257527462),(1007,8560329705973257527465),(1008,2097363),(1009,140751985614996),(1010,9408668240540568223894),(1011,117108257235078),(1014,756683907134595081),(1050,9371635122109512581172),(1116,463922444504809545),(1117,29598508280797985403462741136998745096946077335575),(1118,101167217877125),(1119,9076653869361651949718),(1120,101167217844357),(1121,51682885672982),(1122,69825297276990),(1123,4648867771589669011500),(1124,4026982453),(1125,9445602261633181147230),(1126,9408812373322977894601),(1127,463922444504735766),(1128,2576009637333004807194080471728132),(1129,1071984270166614182),(1130,47832447057945),(1131,572024230469492798),(1132,250093509938992619872183500836),(1133,572017629976780822),(1134,51682885394454),(1135,1153051261476184212),(1136,34088551882774),(1137,9408695262138332397718),(1138,6174728277),(1139,7969952822025367224453),(1140,968391031363379333),(1141,75866884406893704238850142),(1142,8855126288044705611828),(1143,60480052568134),(1144,2089153),(1145,1013427028241064089),(1146,140754603090149),(1147,192970331111500),(1148,106113677860960),(1149,2097407),(1150,83571339952152),(1151,2089185),(1152,977365238222061640),(1153,977365238222078024),(1154,123705863905344),(1155,454910297179234340),(1156,8597047484457519939624),(1157,833250047998476328),(1158,833201119059836952),(1159,74357498236005668642955430),(1160,8523364151435908554902),(1161,3691421732),(1162,572017632124526614),(1163,968384434159108228),(1164,833265441161150488),(1165,972894631594926281),(1166,432395047955742798),(1167,119307280056392),(1168,8449622213886123122823),(1169,572024229194113079),(1170,10805780544),(1171,135802035544212),(1172,106115355779241),(1173,106115288473640),(1174,101715093749800),(1175,30240126607365),(1176,30239925592079),(1177,972894631259349140),(1178,9445818439364506886304),(1179,16778895501),(1180,9445818456958035034265),(1181,2048109),(1182,17181843685),(1183,138001528119390),(1184,3320765255823988736044),(1185,7932928714643804070023),(1186,12349513875),(1187,123709488275604),(1188,9408695262688423854230),(1189,7010591510957722353799),(1190,5839167556),(1191,55529901023268),(1192,17181319342),(1193,84122639433780),(1194,8560262140434176327816),(1195,105015844151461),(1196,17181843661),(1197,972894631259349139),(1198,571992890495336480),(1199,100617327526020),(1200,7010591510958125162646),(1201,74356059178275094828253334),(1202,56631627382820),(1203,88520954478656),(1204,10805780576),(1205,2097261),(1206,8302007694811517321352),(1207,1085473625417785504),(1208,20937369397428294509511229830179889205),(1209,950360688727212182),(1210,123709756727450),(1211,9076626847212990808115),(1212,5704810547),(1213,572019281996005438),(1214,137453853434003),(1215,572019281996062790),(1216,572008835561537558),(1217,118207768879236),(1218,84122774044758),(1219,7932928714643804045462),(1220,101167352160404),(1221,100615582834820),(1222,72845197092194933510815880),(1223,1153027619828400281),(1224,1040445326731427912),(1225,571992890495352870),(1226,7969822190145161461893),(1227,8560320698775009566884),(1228,5570527285),(1229,201766424133708),(1230,33854018585810625662386222),(1231,572008834085085206),(1232,38387195238940657437827113),(1233,1153061708850118878),(1234,1153053461304311956),(1235,1825632291587963895034968969199622),(1236,2140029502323630850052),(1237,32989040255012),(1238,1130533264211607716),(1239,572010484829143110),(1240,1044961022799618244),(1241,1044961022799618212),(1242,1108009767241474226),(1243,34088551882790),(1244,7674768860557446594696),(1245,62126501003309),(1246,59380406575172),(1247,486444291267928132),(1248,9224412492627606724791),(1249,101167352160403),(1250,454892702644117542),(1251,77076031591943567811354774),(1252,101167352160389),(1253,51682885673030),(1254,571992890495377446),(1255,1108009767845642418),(1256,247617025508246575589978841092),(1257,33853944681723146380099628),(1258,8412616123095850721344),(1259,140204578291884),(1260,508942494772543496),(1261,454914145604223049),(1262,9076653868811559428119),(1263,50583239565348),(1264,68009198652319889425170582),(1265,328801260268757017),(1266,8412616116498780954676),(1267,201764276387884),(1268,10133700633),(1269,8412616117598292582454),(1270,8486403092793753395252),(1271,101167352160420),(1272,571996610207115187458072174742),(1273,1040433780048076967),(1274,40136872370201),(1275,7121298997547499782289),(1276,8254881845),(1277,495452588020785190),(1278,10804731912),(1279,55531042054214),(1280,138000857333908),(1281,4169419059958408093734),(1282,46733808017444),(1283,87970863521925),(1284,1044961022799356068),(1285,69825297104947),(1286,436895898602676292),(1287,247715573369208839),(1288,3763586205431351590988),(1289,314473646348514927369418973228),(1290,30240126844950),(1291,8560320698775009263749),(1292,3726571094801937383449),(1293,125908578640005),(1294,9371909852130196578344),(1295,4868332964281059952611038222991496),(1296,8191327264458348617881),(1297,4649007398023202455628),(1298,292766963879641105),(1299,1148539958287171638),(1300,118761551200325),(1301,130299712094256),(1302,14647138180724011745284),(1303,8855473082259450224692),(1304,328789163828887577),(1305,60480052420678),(1306,495452589698629654),(1307,572024230469492830),(1308,9372026958920956649640),(1309,139650863194285),(1310,106115691372716),(1311,117657945956485),(1312,77077544414117043620905126),(1313,74357239914028594649227462),(1314,8523409192380991725769),(1315,972895730301067411),(1316,55531042054180),(1317,463922444504735782),(1318,15053092659383337893938),(1319,1062975421307985957),(1320,8412616123095850827840),(1321,60480052568102),(1322,1026923531727184040),(1323,9076694401758298259591),(1324,1144046262788087982),(1325,38387490413869084560539692),(1326,140754267545829),(1327,8781695141208258961583),(1328,7969822193993922060423),(1329,67627347927110),(1330,9445746394416463552672),(1331,8412616116498915303476),(1332,77380144799408473029337248),(1333,9445746396066469306528),(1334,7969898764533436194949),(1335,9076870067985174544455),(1336,9076838540034976899143),(1337,9076626847213796245527),(1338,105011884277854),(1339,7969822190145161576581),(1340,101167217803417),(1341,40136738152465),(1342,138001058799764),(1343,463926292795432998),(1344,463918594066268167),(1345,131400163344478),(1346,609133602644441497256705409062),(1347,16779059393),(1348,1013416031379972241),(1349,9408708773487305965734),(1350,9076811516241478590614),(1351,101167217582213),(1352,8855473099851636269140),(1353,8855401035659521876039),(1354,9076843046387410083975),(1355,9445602261634590703764),(1356,508942496181723153),(1357,124806919266468),(1358,9408884439714182512806),(1359,13221044232),(1360,77380661420849018577494191),(1361,1153045214162165920),(1362,8302021240249378193558),(1363,9408852906269715513494),(1364,8892371100950437871782),(1365,8523224525002509566087),(1366,9372026932528314458153),(1367,8449433044008532385925),(1368,9076874545743393079471),(1369,9076626847213997645974),(1370,9261094287951093137558),(1371,8523251547150365401238),(1372,70126220906302428157116551),(1373,1148479484342296630),(1374,572019282331623472),(1375,1080943079768596521),(1376,9076626847213796245567),(1377,125357748953229),(1378,90720447922309),(1379,56631627399206),(1380,1933435),(1381,69826371231838),(1382,17181286565),(1383,8855121781692070961176),(1384,68009936571616385723310228),(1385,72846304040972138493051015),(1386,6494006103054195196039),(1387,8855337954475728314409),(1388,8855464055267173736489),(1389,74355948497810652570771591),(1390,8892375604550803497161),(1391,9076870068535266418886),(1392,20937369414761268522063484314014097414),(1393,125355601207437),(1394,64684283618913795192324247),(1395,824258248953725061),(1396,9445818456959444779215),(1397,117112149426308),(1398,454896551270432809),(1399,7858979559828005396550),(1400,27203708975708466122588185),(1401,9261305965378909757502),(1402,53332488495129),(1403,7047444454062500708488),(1404,101167217918085),(1405,972895727079120967),(1406,54168616924539339162553746534389137414),(1407,3136320334185749331972),(1408,1080994217999302821),(1409,2097399),(1410,9076766467046702309459),(1411,46733808074805),(1412,14905518706793661481010),(1413,1153061708849987774),(1414,1153046861281927336),(1415,106115288703030),(1416,106115355779217),(1417,1787959290313760772),(1418,4685981958111746252841),(1419,123617351082568498106777646),(1420,69825498669118),(1421,15053052130835049431118),(1422,4685972948162437439538),(1423,17114808545),(1424,12147925126),(1425,1933491),(1426,72543961851541599745736849),(1427,62129789771853),(1428,123614952699581494068396036),(1429,9261373529272213880982),(1430,9076667383459068944534),(1431,495452590638030889),(1432,3173083187703512612868),(1433,16778141744),(1434,4648863265240792809516),(1435,69825297129531),(1436,2097275),(1437,141295700803648),(1438,328785314934104086),(1439,17248559230),(1440,508942496047636512),(1441,3394583758416937795588),(1442,9076798001593969074199),(1443,572010485097603104),(1444,4021840617514677665836),(1445,441397847553171506),(1446,30238717452307),(1447,106115154485396),(1448,67103352950434537419497510),(1449,40134926139417),(1450,17180794928),(1451,34088551628819),(1452,34088551653395),(1453,4501460462632102674469),(1454,106115690905654),(1455,106115154485412),(1456,391851654649405465),(1457,105559626096665),(1458,65289669037080275546341511),(1459,2097339),(1460,288263915149049900),(1461,274751466596843564),(1462,53332018831392),(1463,117110136283270),(1464,15053047628335000698926),(1465,69825498570784),(1466,122604070322238),(1467,463924642386993193),(1468,118761551708341),(1469,508962287860973605),(1470,69826572566622),(1471,69822679752751),(1472,454910296507883545),(1473,247725470047715335),(1474,7674750854956036792453),(1475,22542136057873),(1476,1148553159809441982),(1477,12953329680),(1478,15905726574),(1479,8412674679794329624736),(1480,1581182),(1481,118211795820725),(1482,53330676228104),(1483,179776191578188),(1484,7932969250889076744342),(1485,441397847553171511),(1486,9408965508355497582782),(1487,69827176046639),(1488,17248559216),(1489,69825296998447),(1490,7084364968207005712532),(1491,140199947141174),(1492,1040453574143418569),(1493,900775456515891225),(1494,454917444139106381),(1495,8412728713642935492776),(1496,4132561614353581309996),(1497,1783478784591757344),(1498,4132561614353581310001),(1499,167679415926828),(1500,1032256),(1501,108312969494662),(1502,981902929958609095),(1503,9076798001594171465878),(1504,1148553161084879070),(1505,9445881518900375249118),(1506,972895723387936791),(1507,22542136057861),(1508,30830781591473526803578884),(1509,1148550411030552766),(1510,19042574141505591390339090),(1511,9076870067985376272585),(1512,4685936903971114770473),(1513,118209782145156),(1514,4501496501875354517541),(1515,56631425687559),(1516,56631627227183),(1517,59380540940324),(1518,3726656680789526233092),(1519,436901396496424985),(1520,463924644199129120),(1521,18610672678221916912980718385530798089),(1522,105007051849766),(1523,59380540940356),(1524,9445881489759491514544),(1525,1157525167309062198),(1526,55531578957860),(1527,17249067120),(1528,454911396824932377),(1529,56631627014151),(1530,118211795779732),(1531,140750374289472),(1532,72846340826363998915141768),(1533,1819489987478298665),(1534,2089196),(1535,247720521641435143),(1536,14610325770565971460142),(1537,572024229395554366),(1538,2029367050631890780169),(1539,69826370846779),(1540,124801348304932),(1541,140754603090093),(1542,7859177766045802070168),(1543,571992890025566240),(1544,74357830281905344559374511),(1545,9445602261634725052591),(1546,515045322516465967765447049350),(1547,7969961829224622252167),(1548,140203907596471),(1549,9076798001594171441302),(1550,15839117484),(1551,74357719596934553157623974),(1552,454903699236519941),(1553,117110941868213),(1554,463901000940683272),(1555,116004651442244),(1556,70126220906306276918108296),(1557,118761551470739),(1558,140753663467707),(1559,1824027674583752780),(1560,1783495277937418316),(1561,70126220825214540153864254),(1562,62129789771821),(1563,609136625549340423124380074134),(1564,9445818439364708139153),(1565,574473094970082794893887996036),(1566,8560262142083443769477),(1567,574473094970082798742581878982),(1568,7969952822025031950483),(1569,8523395679932774531204),(1570,112710680477841),(1571,140754603090125),(1572,8412665656650008526989),(1573,123705863905296),(1574,1144046262788169902),(1575,40136738021393),(1576,436892599463739424),(1577,8412548563055132721192),(1578,3800484178484821090336),(1579,549493036985049138),(1580,1067478469435760772),(1581,12027664488512367419431),(1582,8560081976655523119113),(1583,463906499438460975),(1584,463901001544548359),(1585,2089231806845254059076751080964100),(1586,14462814868921438027822),(1587,1148538315999994054),(1588,88255311515560969450618884),(1589,119859250946199),(1590,53332622385169),(1591,727939573918184966781059522583),(1592,571992890830938144),(1593,77379554490087314904653984),(1594,905307647540011140),(1595,65289410679069454651039877),(1596,8301904129064598503572),(1597,137455128641761),(1598,633897842784563548950944284816),(1599,1148524020201087136),(1600,55531511914569),(1601,65289927228437014676447380),(1602,454910296508121096),(1603,1035941177416278153),(1604,4990042282926429514369593045598345),(1605,130298906689604),(1606,74357129233564152391721113),(1607,83019436843090),(1608,1085473625417900192),(1609,65289927250955564112724121),(1610,1035950523265114246),(1611,508963389319012425),(1612,7969822190145161560199),(1613,83019436843093),(1615,1032288),(1616,16779092141),(1617,8892375604550803300525),(1618,10268876934),(1619,1062977070912282788),(1620,6789122479188201316485),(1621,9076770979996407218326),(1622,423386199232012313),(1623,572019281391935567),(1624,1842020078028251140),(1625,232759931426677612220204130308),(1626,9445881489759894175917),(1627,118761551708229),(1628,125908511531209),(1629,454917444139032612),(1630,1031448024021876937),(1631,77380144848956865694474416),(1632,1031425481885761669),(1633,59380406591556),(1634,6376087637),(1635,391858252256043033),(1636,118761551708293),(1637,7969822195093433688197),(1638,7859258832489234464902),(1639,53330676228118),(1640,549493036112338997),(1641,9445818456959444771017),(1642,118761551634565),(1643,1085491220153893009),(1644,9408884439714182586569),(1645,1031423831812808852),(1646,9445881521099398504670),(1647,1013428127551529120),(1648,8781695141208057897161),(1649,8523368657784919343254),(1650,70126147164355531113824388),(1651,9445818439364708212889),(1652,1031430429688012948),(1653,1153047412983898260),(1654,4888635187575354709876354617753776),(1655,1031441426146336915),(1656,972865490711134341),(1657,9076770979996205965462),(1658,628947897160002727845331353750),(1659,436884902143926289),(1660,9076798002144061571207),(1661,1080994217999245484),(1662,1085495068914892964),(1663,1085497815747567748),(1664,328780366661992465),(1665,118211795853513),(1666,91813382119446),(1667,118761551708313),(1668,14430150809),(1669,72846340893922941463986312),(1670,1049438230926401684),(1671,1013431976446140569),(1672,8302034751047589240992),(1673,1040449724912705683),(1674,1031443076219478164),(1675,968373436022988947),(1676,118761551200403),(1677,8302007728900203028615),(1678,1044962122512498852),(1679,7969714099905612644361),(1680,571992890830938160),(1681,74357129233564152391417988),(1682,1153051261476184260),(1683,1153040266158547149),(1684,8781695141207319584934),(1685,571992890495352854),(1686,571992890495377430),(1687,62129789476881),(1688,9076798003793396162695),(1689,62129789476905),(1690,16174915777),(1691,77380144848956864486310063),(1692,534855084371945943980223701127),(1693,65289410570967669760229511),(1694,4990042282019735149658621567631494),(1695,9076622340864584368191),(1696,9076798003793396162710),(1697,508960088569397265),(1698,1062977070777917636),(1699,70126147096801536703266948),(1700,65289410679057909309161607),(1701,65289410679070554162667655),(1702,8302007711854148894868),(1703,118478493701241618152095750),(1704,16175112417),(1705,7932955736241568268438),(1706,1085473625350602905),(1707,17114734821),(1708,8523224525002509721750),(1709,65289927187904617560219783),(1710,828762948898160788),(1711,55529028624425),(1712,68009493773195773224362134),(1713,62129655373895),(1714,30829748465705265861550086),(1715,100617462030484),(1716,1031424932129874068),(1717,586853704731496090487578239174),(1718,423386197419933718),(1719,1144046262788145329),(1720,1031427131354554537),(1721,8523251547150365376678),(1722,463926292795531271),(1723,9408911461862038323398),(1724,1837528577726980174),(1725,38386715538020300621275180),(1726,71335183677961894102401192),(1727,88859848212345678522023942),(1728,1040457421293019305),(1729,1801475039414403116),(1730,1416234809803246058619917554695154723790725143),(1731,3800466180030908145689),(1732,79171347292193),(1733,83569393803297),(1734,16175169729),(1735,423386197889835033),(1736,2545920927288229289990),(1737,8302034750497363517593),(1738,391858251249369095),(1739,4685909891719199383574),(1740,171519096419486385898835765384168339456004),(1741,3006791),(1742,53332622712857),(1743,572010484829003801),(1744,534855083523314630902685024391),(1745,1044961022799421613),(1746,1031442526463664276),(1747,2619680866042317520900),(1748,137446537306129),(1749,1067469673342738564),(1750,9076798001593970114583),(1751,38085295888482371839295534),(1752,40878466961410820634091620507504132230),(1753,6752269527285920596103),(1754,9076653871010986516646),(1755,9445602264933259804825),(1756,55528894382085),(1757,4543789653634645920312620712378516),(1758,64987179156600257604927636),(1759,572011034853392434),(1760,9445818456958840676512),(1761,14966071328),(1762,954875284611965093),(1763,9445818460807936712880),(1764,869295345544569001),(1765,1837521980522930254),(1766,463926291520200745),(1767,140752858030261),(1768,463893304023654407),(1769,1148553160883445982),(1770,463901001544704022),(1771,2097371),(1772,17181548741),(1773,9445746394416194781329),(1774,463918595274121235),(1775,2576145827059595889961264136372228),(1776,33539064520742),(1777,463901001477644326),(1778,761192459464155268),(1779,495452590436966473),(1780,495452590638293065),(1781,47832447000584),(1782,1148542163887775922),(1783,17181843629),(1784,6644531285),(1785,10846928735012546469897),(1786,423386199231766547),(1787,17115717215089039464917264092310323204),(1788,4649011904371877331020),(1789,508962289807368260),(1790,508962288800735305),(1791,9408839397120100843670),(1792,47832447107091),(1793,13503584176538181550119),(1794,4543789653634535239848178455068820),(1795,88255274414892394825711620),(1796,65289927187903518518485139),(1797,117110270763161),(1798,139644487065687),(1799,139652338819167),(1800,16778895557),(1801,6510305363),(1802,7583686695),(1803,123709488275652),(1804,4169459611598991245388),(1805,14757823148216879308818),(1806,84023517582450822507331602),(1807,999917878961578119),(1808,279804977871408416812245041188),(1809,69826371084375),(1810,30830486416546749686530052),(1811,38386900045993434027507756),(1812,4027015221),(1813,117107988676740),(1814,70124486763723117422649479),(1815,1080990362929848399),(1816,30829305680793252013326340),(1817,191870819483724),(1818,9076870067985376010409),(1819,8412534982434108022821),(1820,9224371956382669381779),(1821,1783487578738401321),(1822,8707691965739202584726),(1823,30226281806193013062418436),(1824,21762140573662811898560516),(1825,17531416839961858464342022),(1826,572017631654699070),(1827,572017632325853246),(1828,14905261978522136944672),(1829,47834058006596),(1830,1153027620231053457),(1831,495452587550908438),(1832,999917878961954963),(1833,55528894382121),(1834,905316443633033350),(1835,8560118009301034123397),(1836,9076622342514455814294),(1837,67103352950413652806238343),(1838,9445800424966601416864),(1839,55531042127945),(1840,572004986935435337),(1841,454899300049502253),(1842,100617462030500),(1843,1783478785128718412),(1844,13503521126143398363185),(1845,77078245480485829779841196),(1846,222854899623056136557652131844),(1847,117111478493317),(1848,7859137233649826865285),(1849,9076870067985173766183),(1850,391847256133115929),(1851,9076870067985174806567),(1852,1071983720276615337),(1853,454892702644117512),(1854,9076870068535266394247),(1855,391853303446970393),(1856,30830929165428868883472390),(1857,3800484190580187258921),(1858,74356870835014338048475289),(1859,463904850171043881),(1860,463901001410486280),(1861,7969822190145161552008),(1862,222855504085979446974875844612),(1863,53332488167441),(1864,1071984270166507591),(1865,108306794618905),(1866,4827785482278566801817606686490711),(1867,391843405828792327),(1868,391851654179504153),(1869,14647264289761727758386),(1870,4685914399718014181426),(1871,423386199232012307),(1872,328789163828887569),(1873,959350843269759108),(1874,65289927187904618030112904),(1875,4685909891719199383577),(1876,84122639843460),(1877,215426352397745645625091866628),(1878,109408185655369),(1879,572008833883758630),(1880,118761685950597),(1881,1328595429071634469),(1882,16782821947026167265237107175562993670),(1883,4685936913316963606569),(1884,31133566525269388095316006),(1885,55531914371117),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1888,70125630574459423940616337),(1889,31131795439656287464644612),(1890,3800484189480675614761),(1892,436884902143983641),(1893,161082346160172),(1894,135802035544228),(1895,1004372540053184550),(1896,328789163828871193),(1897,279808000370424894123485380652),(1898,486445391383273513),(1899,69825498636320),(1900,140213118581642789757407029574218696302598),(1901,162179173105668),(1902,11073454133),(1903,34156176249234388490338350),(1904,14160724053),(1905,14647043587536429703177),(1907,17531453733450004876681220),(1908,27204004159657834113449988),(1909,34088820334630),(1910,572024229798355023),(1911,25993897608793307228454916),(1912,454899299512557576),(1913,22541666271239),(1914,454917444138770437),(1915,463926292795170823),(1916,436891499951816712),(1917,3726683708984293662752),(1918,69826370871355),(1919,40134926082070),(1920,549493036112338963),(1921,40136738152473),(1922,8302034751047320469649),(1923,4685896367724969664520),(1924,143617668984422448746939432964),(1925,508942496182009897),(1926,423386199433338905),(1927,14610393325660497461292),(1928,508942496182009901),(1929,62129789345837),(1930,7584202797),(1931,55530505183302),(1932,2292135137996567806707508437196844),(1933,155037179830299),(1934,92364815900697),(1935,30829748429675369062522886),(1936,52232104517700),(1937,1819524072808636460),(1938,572019281995808830),(1939,432395048089985102),(1940,15839535297),(1941,554661822953434477520529596566),(1942,67627347927078),(1943,572019281996005414),(1944,37222724842574112684836277900165177429),(1945,56630687752199),(1946,56631426015279),(1947,2398355985748178935849),(1948,4706083583113257583045430704406660),(1949,11073413173),(1950,7121258445354744332312),(1951,549957119701187065921674457201578011402284),(1952,47831507476487),(1953,98531217785703672605704233),(1954,1148553160011006142),(1955,62128782958640),(1956,35737685041193),(1957,1639370194458222636),(1958,72846304040972138493558980),(1959,1843326),(1960,441403896880578610),(1961,131945757810729),(1962,432396697558696012),(1963,4888635183343634662821144357437576),(1964,9445881516150925017271),(1965,30240126869509),(1966,106115288473652),(1967,180358804171428681610708460058622305251621790409760772),(1968,549493036112404539),(1969,29319661241965287080910852),(1970,2089311044680208033113542966165508),(1971,58336574443642661029085236),(1972,105561572884544),(1973,137997233012830),(1974,4549524899728990187664782655207882526489198596),(1975,88859811120683203371794438),(1977,319778115947659271),(1978,129750895804510),(1979,15053115172981817532478),(1980,2089056),(1981,572019281391763503),(1982,7121267470701310509152),(1983,8412584591855373287478),(1984,30225949715258441121996806),(1985,450407797197316118),(1986,4685936904520669257750),(1987,62129655259153),(1988,3615931166055800913958),(1990,1085491218744606873),(1991,1153054010859135129),(1992,38386936971016125895204926),(1993,3880773413854235105074205731903232508879585286),(1994,10883822211064196644870),(1996,9445818459157528387760),(1997,13429734144349256982569),(1998,12282405017),(2000,69825297080375),(2001,1013416031379914912),(2002,1013416031178588313),(2003,16175112385),(2004,2089311044680134223620899460161575),(2006,7121127840962731999256),(2009,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696955,get4 s2696955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec45d877d09bd 0x14ec733878f0e1e 0x22dc2fa8d511156 0x33142248abb1162) (w 0x1df624f84bf0982 0x22ee1d783eb134d 0x1df678e877d00e9 0xa1a4d3c69b0889)) (q (w 0x2ec43e7853b0f56 0x33147a48bed0be2 0x68424f84bf0f86 0x2aee01d8f728f9f) (w 0x1b444108f59105d 0xfc01b8206993b 0x1df255dcabb09be 0x24723bec0750f9e))) (q (q (w 0x1d429e85410a86 0x21e23bec49f0efa 0x20543d088a5032a 0x9f445b47a1927a) (w 0x289c458427d915e 0x2cec29a827d127a 0x1b6c36e887684fb 0x14f441887a10f9f)) (q (w 0x1bac3e5427d84fa 0x2fb41df82c51f36 0x68425f84c105c6 0x1df413e81a11576) (w 0x9f603a8f1d093e 0x3d242248b490c91 0x3d1c25f84c1198a 0x112c324477d8522)))) (q (q (q (w 0x3d5422686488f43 0x10f23e5cf470a26 0xd541c847a18f42 0x1d424f877c9d8f) (w 0xdec5c4477d84fa 0x1b7c4554ee58d0e 0x36da7acc8230daa 0x23ec40d886f032a)) (q (w 0x3d64411882b16ba 0x383c36a88229b6f 0x2e2434388209ee3 0x14d4707882316ba) (w 0x1d478e84d11b6e 0x18420d4db78efa 0xb1437a88bb1ee7 0x1abc30587990cd6))) (q (q (w 0x343c48f83b71c32 0x10f429a849f1056 0x14f42a185410f26 0x130422488231006) (w 0x1df478e849f097e 0x9f613e8db700ea 0xefc6bc82c50de9 0x12fc26087c305c6)) (q (w 0x1184755477d8342 0xb8c3be83bf058a 0x2aec0d0849f0982 0x3c7424f827d0342) (w 0x46c372427d80ea 0x14bc4e887a309be 0x46c06c477d8892 0x36de08d84de923f))))) (q (q (q (q (w 0x399c36686eb12e2 0x11243be853b0a7a 0x3d6c25f84c1198a 0x1df624f82c11b2a) (w 0xc040e886b31499 0x1df403a49718606 0x9f613e8d5f04fa 0x1df6343837b0d95)) (q (w 0x29361f580610831 0x2152755c1d10b69 0x3e2e433887716be 0x2c227cbc6db1061) (w 0x1cc2584c6af0c16 0x381c7cfc3c30efe 0x137c01b803f0836 0x137a7d5c00108c2))) (q (q (w 0xfac0308e07007e 0x3eac3c786cd0e62 0x1a643be46cd8002 0x1df642e884b109a) (w 0x21b27d5c6750b35 0x200a7d7c8670db6 0x3c7440f88211f3a 0x1b543be4fb184fa)) (q (w 0x23ea3bec85d109a 0x17242cd47638ec6 0x3ede2bf85f51f6b 0x1d8c45888b5116e) (w 0x1d8c1488f468ec7 0x37e423084671d56 0x2d5e08d8b568ec7 0xa141488f3f17f5)))) (q (q (q (w 0x1bd400e80170416 0x1b343c7843d0fb2 0xd9475b8b570a86 0x21da3b1c3ad0ec6) (w 0x3cfe7a788ab11e2 0x3a761648e9d16ad 0x81c1fa82fb09bd 0x1bd400e83b7002e)) (q (w 0x127c3cf8e9d0cd6 0x5c10342fb8a86 0x3ee670086f5003a 0x20644548fa510f9) (w 0x9e414486a70f9e 0x389c00e80170416 0x3a7434886950dea 0x72c0e8879f05f6))) (q (q (w 0x1d6c21e87851f72 0x150c24f86cd0f1e 0x331440f87631e7e 0x127c25f84c10892) (w 0x3c7403a827d1f62 0x2d5c5948f6c85f7 0x15fc7da476386ca 0xbee0fd82fa9653)) (q (w 0x22da74ec2c71f11 0x20b44788b3b127a 0x7447018f691c32 0x1b346e587d91f72) (w 0x12fc260852b0f1e 0x14ec7d8827d093e 0x1d417d85370a7a 0xbdc3354f3f83f6)))))) (q (q (q (q (q (w 0x2e6c5fd8697072a 0x1b343cf8e491f72 0x15742958dcb0f1e 0x9f424f84bf0982) (w 0x14dc29e853b1f62 0xbec79f81fb00ea 0x14ac7dc843c85ef 0x74454084bf0982)) (q (w 0xbec29d853705ee 0x7ec03a849f1f62 0xbee1fa84de85ef 0x1a5e18c83271011) (w 0x1904310827f0c91 0x1e7e47c88028d9b 0x812540c2790741 0x3a6c3a24f3f85fa))) (q (q (w 0x3db61b187489d37 0x204c42a85ab10ed 0x46c7b282fa8b57 0x9543a442fb800a) (w 0xb1c182819d1e86 0x73c55d8ef709be 0xbec375811d1b2a 0x14dc733878f0f0e)) (q (w 0xdc475c42fb8a76 0x15ec59781d11d3a 0x14f417c877c86e3 0xb412242f98a6a) (w 0x2ebc4338f8b1efa 0x207c3cf86971e7a 0x9f412d82f91046 0xbdc2c181fb00ea)))) (q (q (q (w 0x186c13f8b32848b 0x21fc7b486990c42 0x1f641b8881f0e02 0x14ac6e5878f0ee6) (w 0x9f424f853b0a7a 0x2394289858304b6 0xbdc12281fb00ea 0x96c13e85aa848b)) (q (w 0x7ec12282f70b06 0x1a6c22a850a85f3 0xc9c2b985710d56 0xbe45d786df150e) (w 0x160c29a84d10972 0x91403a879f05ee 0x299a17cc1fb04b6 0x21544038d0f0a0a))) (q (q (w 0x14d412d827d05f2 0x1d412282f70b06 0x181a122c82303f6 0x936354845b049a) (w 0x3ec212dc17502c6 0xeec17d427d83f6 0x127c4ed84bd077e 0x9f40fd82f700ea)) (q (w 0xefc1da82fa85f3 0xbdc0fd8075093e 0x130417c852b04fa 0x5d217cc82b093e) (w 0x1a6412d424d849a 0xbe67a782f884b7 0xefc1dd8e8d0ec5 0x1d42a1854105ee))))) (q (q (q (q (w 0x91417c836516ae 0x127c260827d03f6 0x9160c7893480eb 0x365213ec0751039) (w 0xa9c1be42f78582 0x18aa17cc3a50756 0x207a17dc68706fe 0x1b5417c4371864a)) (q (w 0x142e195818705f3 0x3e8c2d5c29d12a1 0xe941ba89288c37 0x16a45cd462b8756) (w 0x19cc16783828d2f 0xd44572830e8707 0x1a1c4e3823305a6 0x1d8e5eb8d7e8e03))) (q (q (w 0x27ac04885db17f1 0xca3bec3ad0fe2 0xc6c1ac47f18142 0x173468e4935863a) (w 0xd4c1aa874894cf 0x175c2fa85a29577 0x2cbe2ff844495cb 0x1aa405280a70c0d)) (q (w 0x32744184bf982ea 0x343e0c287ea993b 0x20c26cac8f11045 0x6140b187eb1b52) (w 0x336c40e4e8d8d32 0x2f7c4054e9d84b6 0xe4c34b82fe9d73 0x1904163835f0c42)))) (q (q (q (w 0xa0c14685e50e96 0x20243a38b330d52 0x1a644788eb917be 0x1f646e5855d093e) (w 0x14ac289853b0f1e 0x3a3474e469791ca 0x1d434b8d9501fa 0x3c0f4830e8d2f)) (q (w 0x272473281b106fe 0xd6434382cd1386 0x1a5e34b8f9d126a 0x299a3a3ce051081) (w 0x1a5c41549c38372 0x25c282815c8d2f 0x207c47f869694cf 0x252e095894a8d2f))) (q (q (w 0x381615082ab0465 0x1bac5ab8f1b123d 0xb0417184c1003a 0x247e38e849f05ee) (w 0x3e0a5efcbdf1005 0x20aa5f8cbf10232 0x31fc4114bdf97be 0x327263fc90b124a)) (q (w 0x19026baca271aea 0x1a1c36786091276 0x8d478c4e9d8d32 0xd741bf83950726) (w 0xd4c6cc4e9d9d3a 0x15ec37582c505c2 0x20826ccc4c1077e 0x372c2958793123e))))))) (q (q (q (q (q (q (w 0x1a5c47285130a76 0x289c6cc8c9c9d73 0x247c63f849f1d3a 0x144c34b852b0f26) (w 0x23942ae853b1b96 0x14d45ef8eb900ea 0x289c74e8d74944f 0x247c75c8c7f0aba)) (q (w 0x14ec6e5852b0f26 0x2f7c47285130d2e 0x1a5e41580750a6a 0x21ea48fcee51045) (w 0x23fc34b4a279b02 0x2f7e17c885e8d2f 0x20ca63fc1b91cc9 0x63c31546978d2e))) (q (q (w 0x6e45fc4c9d863e 0x2fe617682f30cf2 0x35d649a832510bd 0x35d4425831f1099) (w 0x271c15383a09aeb 0xa7415387009ccb 0x158a380c37b0746 0x2d747324e9d82ee)) (q (w 0x43c74e8bdf1046 0x2f7e34b83591186 0x174c1df8df710f5 0x2426438849f1212) (w 0x2540a2817b0fe5 0x21c4484843100b2 0xeb445d83e111e2 0x45c08984c109b6)))) (q (q (q (w 0x14ac5ef890d1186 0x1d424f88e50a52 0x134428483590d2e 0x2b82486c55b0972) (w 0x362c2b14ae1876a 0x243634b890d17bf 0x2434732cf0d1005 0xdfc4e3490d8d2e)) (q (w 0x16243de866a938f 0x130400e8e3f0dea 0x13023dec9131192 0x142c13e4ae195c2) (w 0x127c5704eb9921a 0x1ef616087bc95c3 0x302a75cceb91045 0x3a347954c0b8da2))) (q (q (w 0x2074268881f0ab6 0x1a5c461810f0972 0x3a3603a890d1d72 0x1df477bc17f0ac5) (w 0x1df643686d111ea 0xc8c4e38c0b1061 0xf8408784c10efa 0x1ef23bec49f09b6)) (q (w 0x2b843be87bd8236 0x127c26d88c30082 0x1a5c75c88e51d1a 0x187a3bec27d121a) (w 0x118c74087931b32 0x1046c8838f0c8e 0x158c260852b0a52 0x136c461804115c2))))) (q (q (q (q (w 0x4ec4728e8d093e 0x1a5c75c877d121a 0x230c0208ae10f7a 0x2394746849f09b6) (w 0x35a4452461f8d2e 0x27b426d469790aa 0x192413c82188efb 0x187e30f8f788f7b)) (q (w 0x23d64538d811149 0x3562486cca51b75 0xc8c41049c785aa 0x187e30f883295c3) (w 0x3562605c60f0c8d 0xa0c1ca4d99859a 0x19f43ef4e8d86c6 0x3c362e98eb99ab2))) (q (q (w 0x202a78cc25903b9 0x27cc2e14f1b9f5a 0x21ac33e82cf0ba6 0xefc6fb8b4f05da) (w 0xbcc4938f7f0362 0x217a493c49f19d2 0x26244304ce99312 0x249e78d8ce9124e)) (q (w 0x17644358ed910d1 0x3c04184310ba6 0x127c40488c101ea 0x17942c74ce9875a) (w 0x372471e857b0332 0x366440b881516be 0x85c2164e3d98fe 0x1b7430384551ad6)))) (q (q (q (w 0x2d7c6e486a70d52 0x33a41668c7f11d6 0x230c087861f0972 0x20c0074217875a) (w 0x24244e480f50862 0x1d410b880b10be 0x14244938825075a 0xf8425c84d10ab6)) (q (w 0x14f446189af0082 0x12fc29484c10892 0x9f46ba861f093e 0x202c71e8808842f) (w 0x85c73083b71966 0x112429e88c3021e 0x127c25f85290982 0x207c13e8d750c3e))) (q (q (w 0x2ac33c8936842f 0x5d41768bf90362 0x85a460c8c105e6 0x85e30f853d1cca) (w 0x3a493c0e3001d 0x2354410493781b6 0x186e36f861a97f3 0x85c3b78c7f9056)) (q (w 0x208a10bc82304fa 0x2fc44034ce9864a 0x9f410b8d7519d2 0x2fc653e86a6842f) (w 0x3272674c3510465 0x1b841224c9d8dbe 0x9f447c8c7e848b 0x14f403a82170e26)))))) (q (q (q (q (q (w 0x85a47cc8230c3e 0x156c7984c7f830e 0x1d1a6bac4d10972 0x1d426884b91936) (w 0x23e463f8d750c36 0x9f410b80750e26 0x207c411821701fa 0x8842eb81c6842f)) (q (w 0x14146a547478432 0x31fe2828d3a91f3 0x1ba264dc3b71cd9 0x1cdc3ad83bd877a) (w 0x118c2d6825d03ba 0x46c35e8eaf0d26 0x10403a83651246 0x187c461849f09b6))) (q (q (w 0x352e11b83969a77 0x3c9a6bacd691059 0x187c2a185410a7a 0x205c6c088149c7b) (w 0x112429e8f549cdb 0x3c6e30986b89db3 0x2082793cd99105d 0x299a6bac3b51aea)) (q (w 0x2b9c41588251316 0x197c46b4ae78652 0x221c53388a49e57 0x1a5e34b88669e63) (w 0x9f424f8d750981 0x299c4304d7581fa 0xca479886971ad2 0x219c53389ea8d2f)))) (q (q (q (w 0x43c34b858315ce 0x3a746dd46978652 0x12e426086970ab6 0x230c24f810f09a2) (w 0x35d413e83291c7a 0x24d46cc469781fa 0x36fa533c809102e 0x22ec65887030f36)) (q (w 0x253408983b7076a 0x2cdc13e83e914ce 0x127c26d8041021e 0x187c10b8e3d1186) (w 0x15ec5d64a678d2e 0x2eb60dc8d1c95cf 0x3d7c2318c3510d9 0x21a41df85851c4a))) (q (q (w 0x12e443585d3175a 0x230c24f84db0082 0x187c4728449075a 0x1f1c1214bad90c2) (w 0x169c33582cb179a 0xe343498e23146e 0x3e447aa83670716 0x3c9c1f78803028a)) (q (w 0x5c1df801d0036 0x6e2248b37093e 0x1c0c3c687ad1f25 0x136c0208b370dea) (w 0x2a6c2cf4243893e 0x21a443081b90bb2 0x127c26d827d0036 0xefc1d68697021e))))) (q (q (q (q (w 0x299c47284490486 0x187c10b8e3d1186 0x1a4c7aa401b929a 0x21b4165c3ef146e) (w 0x6e44048ae5175a 0xefc00d8c53126a 0x230c13e80750486 0xeb434b849f09b6)) (q (w 0x23942248e3d14ce 0x6e4a6861f042e 0x230c00d81131005 0x1c4200dce3d0d2e) (w 0x2e5432942439ec6 0x9f61c38017077e 0xb34327893511d5 0xe1c3568809101a))) (q (q (w 0x136c1f088c3021e 0x13442ad8509093e 0x9f4121464f8972 0x156c284864f0226) (w 0x25341d688e50036 0x134425c869714ce 0x230c24f84db0082 0x34ec30f82171c7a)) (q (w 0x6e40f82171c7a 0x1a2c6c08a591c69 0x1b6c2428572842f 0x9f61ae894a8487) (w 0x190a284cd81105d 0x150476c464f8c26 0x194e4a6861f0a86 0x18aa34bc5d11d71)))) (q (q (q (w 0xb1474d4935832a 0x1a4c6c8871106aa 0x127c7c889d106ce 0xedc59b80410892) (w 0x2bf2533c3e9076a 0x1e2c3c7811f058a 0x222479183ef0de6 0x36440f58d6106aa)) (q (w 0x299c1ae830d12d2 0x4ec2ad84491f22 0x136c020810f0646 0x1b7c49a411f893e) (w 0x230c08f83231046 0x253471e801b0c3e 0x175c2fa8faa823f 0x2dc4711493594ba))) (q (q (w 0x299c4e883671962 0xed41db84491f22 0x8fc32449d187d2 0x16141c5838d05ca) (w 0x299c4e88113028a 0xedc73084131f22 0x136c02084490c3e 0x6c71e88c3093e)) (q (w 0x741c582e48b0b 0x44c7c08e3f028a 0x104224849f1b0a 0x11247c8880313a3) (w 0xa1c1fa4a678ab6 0x187c2c28a6695cb 0x127c26d855b0036 0x2942533ce3d1186)))))))) (q (q (q (q (q (q (q (w 0x32744114a27944e 0x377c6b18e2494a3 0x21ec6c08879077e 0x6c30f880b0226) (w 0x127c26d804107c2 0x96458b4afd9186 0xfbc7978a37087a 0x112430f8afd12f6)) (q (w 0x38f424f84db129a 0x1d043b6836c95fb 0x25345338a50962f 0x71c10d411f823e) (w 0x6b41714a519cae 0x1ccc1aa8a67858a 0x16146e58d910e22 0x230c020801b00ea))) (q (q (w 0x187c73083b5076e 0x161671e849f09b6 0x5dc5cac563114d 0x57a5d6cc910d2e) (w 0x61c0688a771bca 0x43c191813b0e22 0xfa42838585144e 0x134425c8411076e)) (q (w 0xf8409d811f129a 0x230c24f84db0082 0x296c35e47119c7a 0xd546c84a279e46) (w 0x289e224878f144e 0xd744b4894b1219 0x134425c85291f22 0xfbc513490d8646)))) (q (q (q (w 0x7ac5ca494b8082 0xd74170830d0716 0x118c35b86bd0cc6 0x2cdc486894b1d02) (w 0x43c191813b0892 0x1a5c444490d8082 0x61c64846979116 0x1a5c786887b1166)) (q (w 0x1b7467346978646 0x2e56438888b144f 0x5dc6dd802d1d51 0x176c1118e2d0ac6) (w 0x20c404b83230566 0x32444544bcd9eaa 0x208c5e68529030e 0x12e434b83ef172a))) (q (q (w 0xf84191844909a2 0xb546f24697821e 0x61c6ac8cf102be 0xc8c28388711112) (w 0x1af413e800e8a0f 0x36ec23180fb01de 0x229c29481871d02 0x12e42838f0d10f6)) (q (w 0x1a5c0d783e10646 0x136c0208711121a 0x127c26888c3021e 0x112471e801b0c3e) (w 0x9f6191811f129a 0x23d42948cb31cd9 0x136c73083e107d2 0x11241db83b5093e))))) (q (q (q (q (w 0x204c4e88f908a0f 0xe2c6c846978892 0x3a0423185630d7a 0x14a46ce87119296) (w 0x1042248b370d2e 0x1a5e461849f09b6 0xf8443d8bad1165 0x5ec04a87f2921b)) (q (w 0x21f448485631eae 0xeb426884b91016 0x127c26d804107c2 0x3a7464849099186) (w 0x3cd41b6494b9032 0xb8c33382c31416 0x1dcc4a58df7003a 0x3c3448683ef1b96))) (q (q (w 0x20944848041021e 0x136c1f0882b0a52 0x141c34b88c3093e 0x112413e811f0c3e) (w 0x1d400d8e3d129a 0x1d44128909063e 0x1a5c41585290892 0x9f400d894d0a0e)) (q (w 0x242630f8e3d023e 0x5dc486c35d1501 0x118c2b186bd0c8e 0x2bf418f81af1d02) (w 0x1a5c41585291212 0x136c020810f0892 0x6c28388c3093e 0x38f44a6811f04fa)))) (q (q (q (w 0x1c4208fc8210c3e 0x1042948449166e 0x47e08f88e484fb 0x127c78e85850981) (w 0xea463e4507823e 0x65454486df1922 0xd6428388391216 0x47c461810f106e)) (q (w 0x2b921d4ce3d00ea 0x3c8c165878b0f56 0x36447c68355108e 0x13042248f910312) (w 0xd6478e801b0c3e 0x230c24f84db0082 0xea441d855b1c7a 0x3aa2165c11f00ea))) (q (q (w 0x65447c815b14ee 0x141416588391216 0x20dc1ac83a91076 0x1d408f88c3021e) (w 0xb2e24f84bf1c7a 0xb841d4c23d0359 0x372c162873305c6 0x39841db83b51176)) (q (w 0x191a282c529093e 0x118c35e8507921a 0x324442381af1d02 0x9f441c890b030e) (w 0x14ac294894d0a0a 0x20dc1ac8f1d0c3e 0x230c26d8041021e 0x127c16588411c7a)))))) (q (q (q (q (q (w 0x12fc03a811f0036 0xdac7bb4075893e 0x8f437a86eb0e8a 0x36441718fb3003a) (w 0x230c08d84c10892 0xb0409d86531396 0x6c30f849f05ee 0x194c732401b80ea)) (q (w 0x127c25f80750036 0x1d652c85be8037 0x250208fc1170de1 0x6d4504427d846a) (w 0xbde31385be8597 0x8821acc17f0ac9 0x297224fc2a103ca 0x182c53145058db6))) (q (q (w 0x187e30082328b0b 0x35c454d8a090465 0x194e10f822304ca 0x1a5e0dc80970bb2) (w 0x3792388c18b0741 0x6e432948418116 0x22ee0b280d88ca7 0x167c2ce802f1b55)) (q (w 0x239612882329187 0x23e630781d70b61 0x24265368e8b001d 0x194a486ce151c61) (w 0x17162e285d71082 0x194e31786831ba5 0x502327c2830c9d 0x18242e0484180be)))) (q (q (q (w 0x25361f4897e9297 0x3a4e5c01d160d 0x9940fc49d194ae 0x282613c864683f3) (w 0x231a52bc5890981 0x36d2463c30304b2 0x15da1cdc9290736 0x35ac65f4a6d891e)) (q (w 0x2bf6093831295cb 0xe925cac7391ccd 0x252a5d6c35d02ee 0xd540d6494b87c2) (w 0x6b25e6c2e105c6 0x1cb437d4c359d96 0x31f63788f2298a7 0x1112659c35f1ed9))) (q (q (w 0x8f45b44cbf891e 0x1c0268ec33919cf 0x28d2380c31f0d32 0x390a69dc11707e2) (w 0x3acc0ee4d61851a 0x23460cf88d09ad7 0x6ba6b8c26712a1 0xdf26bac4dd021e)) (q (w 0x1b2e36585758aea 0x1a6436484791615 0x2c2e0bd8b868d93 0x3dbc10587391c75) (w 0x36464d386a69b0b 0x28026cec96b0f85 0x2b045054a0195c6 0x189432d4ac1857e))))) (q (q (q (q (w 0xf440e0859e95c7 0x1114240865c9b57 0x166c34d82af0792 0x17d452e8c2d0cea) (w 0x36ee31885be9b6b 0x170a6dfc26914bd 0x28f46b9407580ea 0xc9416681eb1b92)) (q (w 0x36d62ea8db49bbf 0x28da6f2cdc91479 0x124c7cc4df78cbe 0x26602380989c5b) (w 0x20822d5c5ab074d 0xea44644e358232 0x78c5284e3d9226 0x30b41574a51863e))) (q (q (w 0x8cc4f98dba985b 0xf244d84dbb8d06 0x2b8e2408ae29363 0x20e440589190d2d) (w 0x39962fe82328d2f 0x19d434e8c110d56 0x18941fd4e6d8d4e 0x3a0634d86a887f7)) (q (w 0x8ca4a5c1c91295 0x3a2e33a869d1822 0x1a9a653c5c9194d 0x5e40a24e9b9ed6) (w 0x1bc455d4eb380d6 0x187e34e861e9d73 0x35f635186751af9 0x50a765c8d105bd)))) (q (q (q (w 0xb0c4a04ed980ba 0x1a9c30f86aa9e1b 0x3c7630086aa8c3f 0x2aea793c6b50c8d) (w 0x18c452f4f318506 0x3b4e3068ed29e7b 0xf2424680a708b9 0x3ec503445d8bfe)) (q (w 0x3d5629081689e87 0x3ae0758523096d 0x12de16989c106a2 0x2912291c0610411) (w 0x15546ff4a4589f2 0x39c61668e709bff 0x28825e7c689179d 0xb345574a2189ee))) (q (q (w 0x3ac62798eb0955f 0x371a6ccc31b1b31 0x1b6c7c74dc78db6 0x38b636d8e2c9eaf) (w 0xfea608c68b1821 0x8ec4e943fb8b9e 0x39ae3438e6a93a7 0x186a61bc689186d)) (q (w 0xc7c315461b864a 0x171619485c48c57 0xe6a1c1c2cd0705 0x38b4676439b873a) (w 0x33b60eb8de2873b 0x1c02475c67911d5 0x3a744b347018daa 0x109c24f860692cf))))))) (q (q (q (q (q (q (w 0x132422b83dd0852 0x92c0e282cf0466 0x13342cc8ccd0012 0xbb433c86a90cfe) (w 0x83a213c10b05e6 0x644062420f9b9e 0x10a623685bc818b 0x1a9c355869d1cc9)) (q (w 0x33361b28e74893f 0x5e46e7c06d0289 0x19b433c83169bc7 0x399604084329c5b) (w 0x3d7e308860b1c49 0x18727b1c2410c85 0xcf40b24d9b9b36 0x279e4f386209ecb))) (q (q (w 0x5ca7b4c19f05c5 0x1aac384869d0496 0x1aa20b9c6a71bae 0x280621281751402) (w 0x27e20b9c1730db6 0x252c35e4f6b8716 0x252e29e89af1d5e 0x107e20f845307b5)) (q (w 0xc427b6c3651295 0x3a337c66f0cfa 0xd7435e4f6f8806 0x170433e8609062e) (w 0x13741f0810f0b86 0x3de629e868b135e 0x3db44d78da709b9 0x355c4194da78a7a)))) (q (q (q (w 0x2d9e5b382329efb 0x85a7bfc6750d4d 0xd4c1704f8184e6 0x3e260878d2c9f07) (w 0xb8a4e9c2c313a5 0x3c8c1ca4f8b858a 0x1f227c7c3551f1b 0x3e4639482e50352)) (q (w 0x3d7a7c7cf311f1d 0xe40f04f93894e 0x3e8e34d86a29f33 0x13fc672802d099d) (w 0x15fc2e583cd132e 0x346607b8d189f4b 0x3b9629a8ee51439 0x2b127d5c6270cb5))) (q (q (w 0xf344cb8ce5005a 0x2542672c57f0b96 0x3e32151c3a70546 0x6c4134f8d97f6) (w 0xe5c10182e49f5b 0x1a2c2e78e6c9f63 0x3ee629e88ea9f6b 0x3ee44468fb5116d)) (q (w 0x1c408786a70d32 0xc427dac145027e 0x4fc1ae810f089e 0x1a2c7da82911d92) (w 0xd9c47d886e889f 0xd4c5fd8abb072a 0x1947d881130de2 0x212c7a08145027e))))) (q (q (q (q (w 0xe1c19a881d089e 0x208c76b8b90889f 0xa941d3444f889e 0x24fc3534fb5893e) (w 0x2e443f5853d0546 0x113c0bd817716c6 0x216c3e188ae889f 0x1aa45158830927f)) (q (w 0xc4441986790da2 0xe541ae8f2304c2 0x1bc47d88abb04f6 0x44c411881f1e92) (w 0x51409f8065021e 0xcd4345844f1e82 0x3b5c44c4a2b903a 0x21743e188b09f73))) (q (q (w 0x3ee476b888d19ca 0x1bac5d94ce58036 0x15945c58ce5089a 0x51409f80650226) (w 0x1b545a98b0b1e82 0x2e2c77285629717 0x208422784d11456 0xb947d98d849457)) (q (w 0x361416182e29717 0x38ec7d987d69767 0x157c7a586490c8a 0x14f437286eb0f8e) (w 0x2e2c0cd819f0342 0x191629e8113027a 0x245403880651f25 0x19140a084dd09c2)))) (q (q (q (w 0x207c41888331c1e 0x2d8c36e86d51e82 0x28ac22785a509a2 0x7bc119444f903a) (w 0x1d7c13086ee8c8b 0x3ecc1ab8a0b1eea 0xb9417185e50bd2 0x200a515c1a10f86)) (q (w 0x9ec607444f889e 0x1804148893e84f7 0xd744f883950bfa 0x19e42f283110626) (w 0x3dfc35386ab0cee 0x43c19a88230d16 0x1b444554b8b903a 0xd4c7c64c0f8db6))) (q (q (w 0x1f3c7a48fb10de2 0x20c43788f8e99cb 0x327c67288231f62 0x51408b811300ca) (w 0x3cc41ca4b8b9716 0x33967918c9f8726 0x207c2278b8b1039 0x187a5c5c13f1042)) (q (w 0x1d0c49f4d8583de 0xc4c4f885fd0c02 0x1a9c2f286770cf2 0x208c34586ab1efe) (w 0x23940f049f1866a 0xc4c39b8a3b05a6 0x67c0e486e9061a 0x20c4148820b0412)))))) (q (q (q (q (q (w 0x169441586d30db6 0x27c4411868b066a 0x4f40898f41089e 0x239640f810f1716) (w 0x5d24f8c4ff1bb5 0x38926edc0a10212 0xb1446e84df08c2 0x3e944164e258cd2)) (q (w 0x389417181a1104a 0x3d042278fad1056 0x23940a0806500e2 0x239640e881f0b4a) (w 0x38947d28e3705c5 0x4f4038806510c2 0x218c42588370b4a 0x67c3784e378036))) (q (q (w 0x9445d987d71576 0x21a46a8861f10da 0x212c7a485a51b3a 0x38540f0461f906e) (w 0x8240cf86e90e6e 0x187c7d782911766 0x3d0471b81410226 0x20dc425886710be)) (q (w 0x16942278b8b11ca 0x15fc2e589968c3f 0x25440f78e2c9097 0x20aa472c3a70d4e) (w 0x1f0c4164951889e 0x8cc35585e50c02 0x43c472837906ea 0x1b7c15143798dbe)))) (q (q (q (w 0x8547d287fa91cb 0x221c3008a3c9717 0x1aac5c589f111ca 0x19471282e30342) (w 0xde40a0807100d6 0x207c7a086df0b4a 0x8fc11b864886f3 0xde61bc881c93e3)) (q (w 0x51440e806b0fd5 0x25441bc8177032e 0xeaa1bcc61f1f5a 0x2fe21d2c3a51ae2) (w 0x1b7c1d2895182ee 0x187c1bc833110ce 0x71a1bcc803089e 0x113e10d8e570496))) (q (q (w 0x3e4230fcd6f0439 0x1a2c6d84b8b8506 0x31342df4bb383d6 0x1a94125821a97f3) (w 0xc3433c8399147a 0x18ac0f5831f1ab2 0x31363458e6c8733 0xe5c0a2827918b9)) (q (w 0x31740be882a98bb 0x22aa6b8c2e50332 0x4fc0be838b0d72 0x29641398e2d021e) (w 0x1a442df87df0c12 0x7ac34586a71efe 0x35c60f58d7111f6 0x207a6d8c28d1e45))))) (q (q (q (q (w 0x31364118c4d1ae2 0x35c60be8ed71065 0x20aa62ecedd18b9 0x1aa26b8c6d11ae2) (w 0x36ec0cc821d048e 0xafc33e82d305c6 0x8726ddc69903d6 0xdfc354824b048e)) (q (w 0x7ac3458dbb062e 0x51408780590d32 0x36ee415817d027e 0x38962bf81bb142d) (w 0x35c43718dbb103d 0x1b9a626c379189a 0xd7430485c111a6 0x3de433088c50d6e))) (q (q (w 0x208a373c68b0a7a 0x9cc1c24c4d989a 0x3dfc34e8e2d0b7e 0x35c60f5868b0d4e) (w 0x1f7c0cc84770c3d 0xafc33e88d305c6 0x14b4228461f83d6 0x150400b80130c7e)) (q (w 0x1eac37886b91c4e 0x339414186631416 0x664418883305c6 0xd741ca8279043a) (w 0x35c436d861f062e 0x16462e835506a6 0x5140878113022e 0x7ac2ad801b027e)))) (q (q (q (w 0x10842b940138d16 0x13845d985350ae2 0x43c3ef83e100aa 0x1f7e2688d711efe) (w 0x16442c7844b1c4d 0x199c16e8a0b1e36 0x388c58d458f8cc6 0x1d14309864f1c8a)) (q (w 0x163c6dc8cb10dd6 0x45c089872906a6 0x2c6c5c583909637 0x19d45fc4b1b822e) (w 0x92c12486a9019e 0xaa40f5868b043a 0x2a5472a8bb28493 0x1a2c33e82d50c3e))) (q (q (w 0x2e2e7c08e788c3f 0xd24303845b02e1 0x8741338385183a 0x16451d8ddb038e) (w 0x2e2c4168b1b0282 0x7ac00d882706ba 0x31a133c8311066 0x5ac22a8137009a)) (q (w 0xd44212860701c6 0x9241198c1d0d3a 0x38e34581eb062e 0x38c116829f1e71) (w 0x1a2c0f58317147e 0x125406487c481c7 0x15420682751b7e 0x360473c821708ee))))))))) (q (q (q (q (q (q (q (q (w 0x43c0a0805901c6 0x209c3f58267062e 0x5e43ef86db0c3e 0x7ac268801302ee) (w 0x207c47f801b0d16 0xb8c161858e8027 0x4c41140c985ca 0x399a009cc4d06f2)) (q (w 0x19c37584150762 0x514089811709b2 0x20944168563027e 0x3e42071c82b1b16) (w 0x184c13141379576 0x77c05681370506 0x1bc4375873d0e16 0xe3c5798b32815b))) (q (q (w 0xb1426f82e107c2 0x5402f80ad094e 0x2c6c064813f0282 0xd9c1c58f90815b) (w 0x378c2d280ac82d7 0x47a056c4650e52 0x36e41c5813f0226 0x17c0b5411f85c2)) (q (w 0xc5c087813f0282 0xd74791811f057e 0x1ca447f8833015a 0x7ec4188825105a) (w 0x174c2e881eb0d16 0xe5a056c3790b9a 0x207a08fc3931b62 0x17342e980e3015a)))) (q (q (q (w 0x253a009c01306f2 0x2b60d48db90772 0x28b42528dfd0f25 0x4c41140e389ba) (w 0x209403687ea8027 0x2a243158177028a 0x3d620efc31f0dbe 0x8d447a88a90192)) (q (w 0xd7451e83e11c1e 0x19a446e83a109be 0xe6c10c819905c6 0x5dc02c862b05f2) (w 0xe1c268813f0282 0x3ecc6c140c9863e 0x383c1708235000e 0xafc1bd8a3d015a))) (q (q (w 0x20944168b5d1056 0x44c08b8d59061a 0x169426880c9021e 0xc7c1c381eb0d16) (w 0x174c2e8881f03be 0x43c1cc40c98b9a 0x77e3158177027e 0x29cc0a042178dbe)) (q (w 0xe6c11080590c3e 0x1a2c0ef86dd0daa 0x21720efc31f03d6 0x13440ef88550dce) (w 0x324380821703d6 0x4e1bc84d10026 0x2aea064c0170b21 0x47e672811f044a))))) (q (q (q (q (w 0x20820efc2811d91 0x2cca009c8030026 0x3a445b04217871e 0x341408c88db0c12) (w 0xce478f42498232 0x232412c8e97047a 0x244c73a83031bd6 0x32f2133c1190582)) (q (w 0x301413342758fc2 0x207c08c82c11226 0x4e00985a51bd6 0x99e1aa8d4b05c9) (w 0x200a1bcc8f11091 0x385413140138026 0xdac4988b7f0c26 0x3ecc1ab875f0dde))) (q (q (w 0x23144a543858a7a 0x31bc4e643998a7a 0x3c746be439b9a5a 0x16fc23b844489bf) (w 0x13344f983d30b86 0x19b433b869d0d36 0x34522c7c5cd0afe 0x2a0c74a461f89fe)) (q (w 0x29d433a86790d22 0x63466b462b8d22 0x1c2e1e984448e03 0x1b9a3efc1ef093d) (w 0x5f41c947e183d6 0x1f862e887e090ab 0x245451684631801 0x63c1d248f589c2)))) (q (q (q (w 0x253e3748d4e9297 0x1c420e850d1451 0x45c76c4a298822 0x252e36f894a822f) (w 0xe5c1c9836117f5 0x1d1439c839a94e7 0x191c2f58f0e8737 0x2a0e3c98e3b0c92)) (q (w 0x26da58dc4a71d3d 0x1a8a599c36b0396 0x3fc00946a38f4a 0x332c6d9800e8f4b) (w 0x10725c5c1890646 0xeb4095815900b2 0x5d25d9c501099e 0x2ecc5754bf98056))) (q (q (w 0x133c264818917f2 0x49c4e34aeb8a02 0x2bac41549c78646 0x2e2a575c7a50026) (w 0x6c48084c9095e 0x2ece2ca86a89717 0x1a2c63f8a950bc6 0x6240ac800f0312)) (q (w 0x12bc33d8677099e 0x944b64bf98992 0x20924b6c4cf17f2 0x25b4095800f1cde) (w 0x240426484af1716 0x1e94009801b15d6 0xa4c75049019056 0xaf651d82bc92db)))))) (q (q (q (q (q (w 0x22c575c96902b1 0x1fc5754b8b8a02 0x13242578b8b001e 0xcb43d280130a02) (w 0x3532575c3871202 0x4c2808aeb01fe 0x564012800e95d7 0x140426484af099e)) (q (w 0x56c36f832c9717 0x2a542f1859511be 0x5645c5807f0102 0x132433d8671099e) (w 0x2bac3d289050a02 0x4e22cac9010026 0x3fc26484af09a2 0x111209cc0130a02))) (q (q (w 0x15ba3d2c45308e2 0x1e9426e853512d2 0x4e402a80530b8e 0x19c424e867b095a) (w 0x240407f84c9099e 0x165408780130a02 0x25c412c874a8273 0x46c7008b571636)) (q (w 0xb046af88d1094e 0x46e48988c9047a 0x46c2cac11d1705 0x1bc4584411b8582) (w 0xc045ab81cf09aa 0xda46f08c071f66 0x244c6af819f0236 0x4e4415411b8582)))) (q (q (q (w 0x11bc3dc8cbe8273 0x1b6c28089390aee 0x4e446fc1890f73 0x68417241398026) (w 0x24e63a58b709203 0x131a4b8ca3d0ee9 0x11bc2224aeb87ba 0x3fc4d24b719546)) (q (w 0x1a9c6c2862a9707 0x3514265462b8a7a 0x2e2e2fa83cd0baa 0x37525fcc4ad098d) (w 0x357c4164c018582 0xacc19283a2980b 0xc940d882ea989b 0xc9c0828a9698bb))) (q (q (w 0x31be2568680952f 0xb64266800b18b1 0x19d452e42e785ce 0x24d434d870a98ff) (w 0x6543dc493594ba 0x32fe33b84c68f73 0x4fa2a6c54d19b9 0xee42c84ccb82ee)) (q (w 0x34dc11943b98346 0x19d434e82cb1c0a 0x196266bc5d70bea 0x375c22285fb091e) (w 0x1f14173448f8566 0xb64227800d01be 0x12b463d86810c96 0x256422242e78d36))))) (q (q (q (q (w 0x160434782e7089f 0x1344247862704de 0x1ab424f82310566 0x28fc04c874685cf) (w 0x29440f189610bb6 0xacc18f8a89147a 0x127c1738099845a 0x1f52173c4d10f72)) (q (w 0x5b41ee448f8e72 0x41419484cf0cfe 0x2baa0b6c50111e6 0x335c49a43dd9992) (w 0x1a3e281891a8c97 0x1d1e4028ed51029 0x3a623dcc4ad1a0d 0x11123e2c1d107d2))) (q (q (w 0x6542bb8dd71a4e 0x367445749358a02 0x14040ca846e92c3 0x5dc08789e0947f) (w 0x3a624f0c1450282 0x294626881d11526 0x18cc0f884090b8d 0xcc45d6814283e3)) (q (w 0x2a4e17a81191cea 0x2a4c4378a3d13c1 0x1aac300867910ba 0x19dc65e888d00e2) (w 0x2786424881b0d4e 0x2174549cccb0c35 0x2c0c56d800e95d7 0x37247388ab501f2)))) (q (q (q (w 0xc9435382cd1bca 0x1d9642e886f0eca 0x1a9c0dc867905d5 0x63c2d54325864a) (w 0x11fe23f856c8b57 0x24d2581c1c91389 0x181c3554935947e 0x2eb6353867918ba)) (q (w 0x131a62ec319175d 0x1a9c33b83dd1bb2 0x2afc10a820a87bb 0x1c2c5978d2498f7) (w 0x2fa618f8be8965f 0x2f6c1d88ebb1761 0x15ec0d08dcd15da 0x154e2a986529997))) (q (q (w 0x207a329c2b317d1 0xbf44624be9841e 0x335e52588cf1172 0x332a672c1911aa9) (w 0x37a433484a50c2a 0x19a475a4ccb9172 0x12bc63a4d0597e6 0x140c73784c902b2)) (q (w 0x20746ce8be89a2b 0x140c7324d25905a 0x2f6c0fe8a529a6f 0x118c6cd83f49a8b) (w 0xbfc4d785ad04ba 0x47446286bd1416 0x352e29e8d9706ca 0x3b2a571c5cf15c5))))))) (q (q (q (q (q (q (w 0xb042ca8b1b06d2 0x165405f88d09a9b 0xb0458d8d4d05be 0xb7e49e8d24817f) (w 0x16561058f990409 0x349655e860b1a89 0x22c46ce820f10b9 0x208c40e88f11a8b)) (q (w 0x24fc51b88ac9a9b 0x54c0098a2f1b3a 0x181c6ec84cd098e 0x3b5c0bb88cb1cba) (w 0x14f435d86b706ba 0x1a4433b86ab0bca 0x353440e820f0d4e 0x3974303415385be))) (q (q (w 0x54e0a988229197 0x20b23a3c747102d 0x351249fcbe91202 0x351640e86a70d32) (w 0x35125c1cb831035 0xe2c49f4d4d9dae 0x14f435386910d76 0x54c40e8d451a9a)) (q (w 0x24fe16f883082a7 0x351645b8aad0c91 0xdb26a6c8fb1065 0xd164bd8a37068a) (w 0x35d238bc6910e2d 0x323a6a7ca370cc2 0x198445c4c8f893a 0x3b5c6a64d59946e)))) (q (q (q (w 0x14f408d80be9ae3 0x46e0f98d72817f 0x35d60bb83210749 0x208265fccbf0d4d) (w 0x2fe40e80bf1aea 0x2fc0bb8a97103d 0x5ec15187fc817f 0x28dc35d881706ba)) (q (w 0x4c0bb86a70d22 0x7c422242a38a7a 0x74479741f1801e 0x2fc10782a2952f) (w 0x35c46a682df1062 0x182c32340bf9046 0x2084315882e8547 0x3a6c348860b1246))) (q (q (w 0x24fc6a6853d0d4e 0x2fe4158153017e 0x54e51b87171579 0x15ec0e68e231c41) (w 0x182c72742df8c16 0x13342818ac28c57 0x5d435486771a0e 0x1c5e07f8187084a)) (q (w 0xd140ed873b0ee1 0x24541f882590232 0x182c4bf8a5312f6 0x42c1cf8a00927f) (w 0xa34659439f884e 0x96a500c3970726 0x1b74411425b8216 0x341e2ad80bf1587))))) (q (q (q (q (w 0x2e3e5c78c4902e9 0x2fb4624ce330a61 0x13246478d149ae3 0x41440f4c8f8a06) (w 0x35f61618aec9aeb 0x208a6c0c4d11ee1 0x4fa6c1cd070e2e 0xfbc4774cb19962)) (q (w 0x2fa6cbc60d1b0b 0x157a59fc55b167e 0x38bc6c24d9b9892 0x1ffc59280131166) (w 0x20642b1817702f6 0x37342258bda9b63 0x4c42d88b30342 0x5dc0bd87ff164a))) (q (q (w 0x360c40c881d0ac6 0x274c4e24b259a0e 0x15ec5ed85ad0cd6 0x4c42d88b30342) (w 0x98408c886d1846 0x2c6471189af09ba 0x2c946cd84a50d26 0x360c00d88191b62)) (q (w 0x274e6838b3f103a 0x205c3058acb1a49 0x366a565c39f0026 0x1bbc3d14b258036) (w 0x14c413f82890d2a 0x18442af86470d6e 0x2cfc40e801b164a 0x28ac5174d9b93a6)))) (q (q (q (w 0x274c1cf8e230026 0x20746838d83167e 0x3d7a515c55b017e 0x26bc26e80410226) (w 0x68c781858d0cca 0x157c3208d710892 0x28ac6cd84370bce 0x6c59f89d31596)) (q (w 0x156c05f881d1b06 0x2df24d7c8231a0e 0x4c45689d38c16 0x21e436a839f1162) (w 0x341c6c189af115e 0x21ea1cfc55b017e 0x36041cf49af8026 0x20ca1cfc55b017e))) (q (q (w 0x1cfc7cc4a2b8da2 0x67477887db040a 0x2b2e4918a130c3a 0x81406a81a30e05) (w 0x2b2c2bd85ad0cd6 0x1041c6838b1202 0xd9c49184dd09b6 0x1c0e6478b8e8347)) (q (w 0x2c6471181a30ac5 0x12945158b370d26 0xe7c2ad80bf164a 0x284a0d1c63d103a) (w 0x16340ce865f0af6 0x157c2268bed0892 0xe7c0d18a2b033b 0x156c05f863d103a)))))) (q (q (q (q (q (w 0x254c381881e9457 0x14c43d487cd1f36 0x18f440e801b0abe 0x158c0bb843b086e) (w 0x3fc12647039456 0x158c0bb86991457 0x156c05f83870dc6 0x383a381c39f0e06)) (q (w 0x35f2565c4d10da2 0x280c70a8edf1576 0x96c40f4b258e86 0x15940bb8831164a) (w 0x14ec00d8c490f1e 0x2b2c1c386e30a6e 0xe7c2ad80bf0e06 0x179c3a14b8f903a))) (q (q (w 0x2b2c5c788311a0f 0x2fc1cf881d0e06 0x32c421e47038ab6 0x15260858548971f) (w 0x4c40b86151b09 0x5dc0be881b0a92 0xe7c1c381a30ac6 0x156c05f86d10e06)) (q (w 0x5f40ce881a8347 0xe7c0d184370ac6 0x1b4431e8703103a 0x2e3a0cec55b017e) (w 0x303442e41a3978e 0x15922a4c1990342 0x206c0be85491ae2 0x67429e853b0a6e)))) (q (q (q (w 0x156c05f801b0da2 0x1c0c40e839f070e 0xe7c3818bde833b 0x20640be81a2971f) (w 0x14ec62485648347 0x2f7e00d8b8f0a6e 0x5f4592825b100d 0x68c3c78bdf02ee)) (q (w 0x674371881d0e06 0x156c05f839f070e 0x68e5c785370a76 0x6640d08c0d10b5) (w 0x96c5f6856484b7 0x341c1c3881902fa 0x2074381819d0346 0x2d4a0cec82d073e))) (q (q (w 0x61412641a382fa 0x9641a2425b81fe 0x18721a2cf2f12f6 0x23141cfc6b704c2) (w 0x1a41e247038cc2 0x2d22403c41b082a 0xfa43668621044a 0x1d6c3bb87d3100e)) (q (w 0x109a3bbce190eb2 0x3fc2674327864e 0xf34592c503100f 0x4646118860971f) (w 0x2f7e444880d0026 0x156c05f8d810ac5 0x1a451687d4981b 0xeb4226841d0d9a))))) (q (q (q (q (w 0x129426b84cd0eee 0x2bbc1f483e3093a 0x1e7439046cd8abe 0x1f5616081810cd6) (w 0x1f54437832112e1 0x22d409d80bb014a 0x293c10547d5821e 0x35140378a7b0bca)) (q (w 0xb8a516caad1002 0x1124324841d0406 0x145c35487770bca 0x28b43ea86630d22) (w 0x22d42bf86cd09ba 0x2bbc42e83e307d2 0x6c07f832702ea 0xc9e2af81770b06))) (q (q (w 0x1a437587230301 0x1124526841d14f6 0x145e25284a71892 0x1d0403482890411) (w 0x25b40c046cd8dd2 0xbf41b486cd0e42 0x3d841b646cd9636 0x1c8438f879d0ed6)) (q (w 0x1782391c13b0302 0x6642d085a30afe 0x192410583ad0bca 0x1044149806f14f6) (w 0xb944a98f668527 0x60439087411f66 0x184c144820300b2 0x11243208649083a)))) (q (q (q (w 0x43c0bb8c49089a 0x157c232851709ba 0x1c8a390c01b0276 0x2c6471182610d9a) (w 0xfac14987210d26 0x356428b84db09ba 0x2e842af832708ca 0x30340ce85830036)) (q (w 0x1b7436a881d0276 0x1b54707855b017e 0xc9e2ad80bf09a2 0x1a41f484d711e9) (w 0x1adc130841d15de 0x13341d688c50cc2 0xc9c41143eb893a 0x127465b8418864f))) (q (q (w 0x32b226bc8b907d2 0x2de443686cd893a 0x135c45980131846 0x2cec40c853d00e2) (w 0x1344193850d108e 0x156c05f86dd0822 0x2de4366883689af 0x361c42280131846)) (q (w 0x1b362688805143a 0x22d4390c10b0025 0x134440d8d871452 0x3a4c26347238ab6) (w 0x16f228bc49d0a2e 0x19c433b84cf1766 0x2df45bc810b0c12 0x1dae40b857f0026)))))))) (q (q (q (q (q (q (w 0x178450d810b1a8d 0x28a41d684c70e42 0x136c1f0876b1e06 0x1c8c2328d590a2e) (w 0x1b3436e801b0abe 0x134428680bf0daa 0x50228bc4110ab6 0x206c03889f509b2)) (q (w 0x135c36685170a7a 0x30340ce80bf0daa 0x156c26883270a1a 0x42c4d744d78822) (w 0x202c4fa8a2907d2 0x134419384d71072 0x3fc64743278ab6 0x1234241844489af))) (q (q (w 0x1b365c788248a2f 0x274a390c19d064e 0x12745bc47238a7a 0x2f7c44484dd0026) (w 0x222c286853d0e46 0x1b7436a84d1111a 0x2fa286c55b017e 0x20ba3b5c55b1742)) (q (w 0x38d426e47778026 0x42c61184cd093a 0xf3439188030eee 0xc9c286876b167e) (w 0x1b547078721033a 0x208c2ad80bf09a2 0x19943b184e0864f 0x2fa286c8b907d2)))) (q (q (q (w 0x158a390c55b17de 0x1c8626887211c1e 0x312422687431039 0x14ec29b801b0aca) (w 0x1c8619387210ac6 0x1b92391c6750d51 0x106c00b84a700c2 0xf8c72587a309b6)) (q (w 0x20ca3b1cc490a62 0xfae07f86d107d6 0x20845dd81f30dcd 0x369c7b6859b01a2) (w 0x20bc2e4857f194e 0xfa403483eb1066 0x1d8c2248415083a 0x1c840be801b0abe))) (q (q (w 0x6742fa881d064e 0xfae2ad80bf0da2 0x329c4358f9d13d9 0x1cfc0f082050332) (w 0xe3430e8f490fb6 0x1adc4918a1306ce 0x22e421d85f50d76 0x129426d84dd0082)) (q (w 0x6741f588330d26 0x1b4440e83270e42 0xfae412855b017e 0xfac28180ff1715) (w 0xdca1f5c831033a 0x3d2c113823f1e7e 0x1f4c3ed87bf0ee6 0x98426e88b90c42))))) (q (q (q (q (w 0x1d8c1c8843b094a 0x157c3a1844d042e 0x1b34148801b0c8e 0x18f437186ad0d32) (w 0xfac2ad80bf070e 0x160c1938721103a 0xc9c3908d8b033a 0x20c449d8742833b)) (q (w 0x2b2c3718699103a 0x2fc1938387033a 0x2b6c55a40bf8ab6 0x289a0cec2cd0cda) (w 0x1c5c193c0bf0656 0x23240d383848657 0x20ba0d3c2c11226 0x20ca1b9c8210fc2))) (q (q (w 0x9741cd43eb82c6 0x27341b283550d7a 0x18721cdcb371192 0x22e473081dd091e) (w 0x1af4462811d04ba 0x208c1b2899f1d5e 0x18f419580bf03f6 0x352c411411d87d6)) (q (w 0x18f419583eb023a 0xfc2538f94823b 0x292c45c850d119e 0x14363688d4c8877) (w 0x7ec1f5843b06e5 0x47608e813b017e 0x20921b9c427103d 0x158c0bb843b89ae)))) (q (q (q (w 0x57208ec11d09af 0xb8230ec0ff1316 0x4407146cd9e1a 0x21fc34c824c81c7) (w 0x21320d3c879034e 0x3fc0d387131182 0x158c418817703f6 0x69e05f832b023a)) (q (w 0x85c34c86e31705 0x7ec2ad88c90736 0x2302373c177017e 0x1b9c389c81f0652) (w 0x5dc09d8aef07d2 0x2fc195811d1062 0x69e07f8563034e 0x38a373cae1017d))) (q (q (w 0x271c0ab800f021e 0x20b441780911b66 0x1b9c0bb8d891042 0x2fc57783e907c6) (w 0x69c418882301fe 0x10ec2b1811d0656 0x208a071c56302ee 0x335c1cd411d864e)) (q (w 0xe64462877c834f 0x4747be8365034e 0x2fc0fd85d70b8a 0x20ca08ec41101c6) (w 0x2324489823d070a 0x2fc08e850b1062 0x207a0d3c8230582 0x6c0d3895319b6)))))) (q (q (q (q (q (w 0x1aaa0d3c0bf01c6 0x192434c85e50dc6 0x20c4464838f042e 0x69c1c3811d0ab6) (w 0x254c38941a78ac6 0x158c0bb811d034e 0x208208ec0bf0036 0x2bbc1f083e90a12)) (q (w 0x38c05f811d01fe 0x25c2ec843481c7 0x135a08ec3cd0a06 0x35a443040e381c6) (w 0x75c77d8dae834f 0xc9e53f8de90af6 0x208c071853d1721 0x3374193882e8657))) (q (q (w 0x383c41686990da2 0x14ec29e853509a2 0xc9e071863d0a6e 0xe166d48d0f1455) (w 0x134470788310d32 0xc9e193832b01c6 0x29fc3ad825d18c9 0xca4213432b9bd2)) (q (w 0x355c707439b903e 0xf8e19380e309a2 0xf1221dc50b1045 0xf1620d8415002e) (w 0x13641f48e030605 0x1dec3e98e19078a 0x14ec29e8e670eb6 0x173454e44d78a6e)))) (q (q (q (w 0x383a285c1c90afe 0x20ba21dc4d10876 0x13641f483030a16 0x1594224841507c2) (w 0x142e2c1883109ae 0x23843e9835f0e81 0xa3426c83e90c42 0x190432484150506)) (q (w 0x14f426b844d0892 0x142a26bc2c10a76 0xc9c16083e30036 0x1592285c0bf01c6) (w 0x10ec28588b709ae 0x14f405f801b07c6 0xe6c193858301c6 0x247c4104327817e))) (q (q (w 0x38c29a84d11c1e 0x3bec5ca8df287c7 0x29fc2bd860f0836 0x1ef221dc3e91bd2) (w 0x31245f685e70332 0x24421d882f03d6 0xc8c6d485650fd6 0x6c410882d1062)) (q (w 0xfac29b853b03f6 0xf8c071853d017e 0x13447078699064e 0x1dec73343eb81c6) (w 0xf1620a8449078a 0xf141f083e90a11 0x2fc00d88210aca 0xfac2c1832701c6))))) (q (q (q (q (w 0xf161e28564864f 0x20bc1f48f170655 0x1a6431e86d119ba 0x208c49682f88657) (w 0x85c46442f983f6 0xcac41882f907d7 0x14f429a80bf105a 0xc9c0bb85370a76)) (q (w 0x2fc1cd869901c6 0x14262538db689af 0xbe46ab83eb1061 0x1a641938177017e) (w 0x142437442f989ae 0x106c00b80730df6 0xfae1f48f33082a 0x383405f82f90735))) (q (q (w 0xe6e1f182f981c6 0x20b4195825b1b11 0x14ec29e85350d32 0x6ec3f8425b8a6e) (w 0x55c093800f07b2 0x36241918db30122 0x96c07f81771042 0xc9c07180bf0736)) (q (w 0x38c2688e0f05f2 0xbe633d89b084b7 0x1a640b183851061 0x96c4128b8f1b2a) (w 0x1e3c55d8a0084b7 0x134412d8e0e864f 0x113462440e381c6 0x19c6f5425b8c82)))) (w 0xcae02183e91c62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,127005673848919),(13,712789),(39,13825794191),(58,628947897750361596845895303334),(76,40047618319547925583121824181178933400),(86,55530236583941),(87,8412530502476195242009),(89,981896878684758151),(95,117109263442007),(98,58337533764408135539343493),(100,454917440850173957),(110,108312298430598),(113,117108256809047),(116,100067639189659),(117,117661972979867),(129,65289853400911829846261893),(139,391835709717291015),(141,8523251547150365376647),(142,8449568166842304110745),(143,14905541230836763238432),(155,14905424110857367175174),(156,8523409189080039948375),(169,9445304985021286432816),(177,2089201),(181,38387121307835979578744838),(182,564568667850718547932641304729),(185,8412728707044791812244),(206,75867105772328939240652935),(209,436889300391763993),(211,69218382685811455291883574),(215,55617339886213690410459230),(239,3578961118363446878225),(248,609136323133400058282623778948),(252,1035927981732978822),(263,17181614261),(266,900803498021822473),(267,1125962033612169249),(277,175375997321260),(289,1085491220154278048),(290,1085491218207908009),(292,70126220505415531538866201),(294,1126031863540088980),(301,4169459607750700597326),(307,35737685041184),(312,118211795779765),(314,1153047413789466825),(317,571992889958408224),(318,6382978816356022435886),(323,191321466445903),(325,292766964148019217),(329,72543998542330374161506321),(337,69826572509232),(343,132504104681649),(350,9372026958920956649616),(357,1044961022799356073),(363,1108009767241474195),(367,21103786600416928800924230622212579364),(371,348489191345360534210326925312566852837463),(379,74357830281905344559308966),(380,1044961021792985289),(381,9445881516150320717996),(389,105014636109975),(390,855785096552431766),(394,1148540514956067020),(402,1153047411641721001),(403,2292135137996567806704209902288928),(405,1764750396223893639598897744781330),(418,96114288641321130665705526),(422,968391031027835033),(423,1108009767241474203),(428,53332488495121),(429,10805764121),(440,106115288604724),(441,14295695412),(444,106114147401768),(446,140200686117036),(447,140200551833772),(449,9445881505702946971827),(460,70126220505421030774784055),(462,596757224935094164644416766128),(463,906210496653181138927253831743),(466,140750441873568),(468,10773348932546904498180),(476,454917443333464069),(478,14499523692989178331142),(482,247617327813474943094095396896),(494,1153046863429673160),(501,31133049917338538763026448),(509,9076883578784056991945),(515,8191327264457945718919),(519,1035941177416278183),(523,109406306467848),(527,954878033323925636),(530,1080994217998942356),(531,14295695541),(532,74357719601440902302277839),(541,18777434778744320718865638888646705184),(542,224306412503116),(544,1144037465621381325),(551,140753663377614),(558,125907840344209),(562,572019280922140745),(564,9445818439365110988969),(565,161084493905996),(567,1153045214162182304),(575,9445746397715736682697),(580,123709689569481),(583,3006759),(584,123709689569425),(588,77380144799411771630887057),(591,17181843630),(596,14351972260597132320786),(603,619039843447665090482360770743),(613,8449581680390569533588),(617,4501446958981254275122),(623,9445795942810068091048),(628,999917878962077846),(631,1013428127551529110),(642,137455128584417),(643,7121271962751837519935),(646,17114734718),(651,119860794826897),(652,53332421550148),(657,328789163828887559),(676,5152259459818897991807095020003365),(678,77380661420846272550281435),(681,140203236532431),(692,137454054793377),(698,140203102052543),(702,213861857525859),(706,572024780225306694),(711,75868618608021458725970068),(714,88859811120687052333850660),(725,1153045212618539177),(736,1071984270166769830),(758,869294244891926676),(769,8449626711987856973988),(781,1013416031178530976),(782,65289853400928322722005124),(783,1031448024021803156),(789,4685981958108659130390),(795,77380661375804228358561998),(802,1040433780786299047),(805,9445863501752281243817),(807,572019282331312175),(809,9445881516148374560937),(823,1022421581367271574),(839,959382183109795993),(843,69218419628845790044422168),(849,1153058951144153129),(868,1153061708849864894),(869,77380661420849021195108545),(870,27203708975711215707078700),(876,1148541614467588279),(882,213856219611140),(884,216055242866692),(885,218254266122244),(886,1153027619828392103),(887,213858904293420),(888,222652312633348),(889,3318039),(890,224851335888900),(891,959366236768223379),(894,3252489),(895,3318025),(896,132506252460177),(897,110621398472192531379150926),(898,3219725),(899,3318029),(900,140749636403348),(901,1031444175731146949),(903,3252503),(904,869299194036617361),(906,3350807),(908,1026926829188096052),(909,3318043),(910,3350811),(913,1933539),(914,74357498236005667501957255),(915,3318049),(916,55529699713069),(918,3219749),(919,3252517),(921,3350821),(922,3186983),(924,3252519),(925,3285287),(927,3350823),(928,216057927548972),(929,62129655259177),(930,217707194990636),(931,69521647099827096631287832),(932,222105241501740),(933,224854020571180),(937,3285297),(939,3350833),(940,213861052039244),(941,216060075294796),(942,220458121805900),(944,432396697558696005),(946,633902074762842492746485645364),(948,3350845),(951,12953329760),(953,3350847),(954,8523251547150365327510),(956,118211795820692),(957,3252549),(959,3318085),(961,3187015),(963,3252551),(964,3285319),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14757800630218742456338),(971,15052948535398095282194),(972,218259904036963),(973,224307217989731),(974,216060880781411),(975,106113677393944),(976,15053052120388145291312),(978,131406270963909),(981,3318109),(983,1040449725718405270),(987,3318111),(988,120411020501145),(991,3219821),(992,454910296507981865),(993,59380406329385),(994,3800421132487614603289),(996,2213848004917117108228),(997,508959540827103280),(998,3285357),(999,141303418191936),(1003,2213848004917117394950),(1006,8560329705973257527462),(1007,1153054011261640871),(1009,140751985614996),(1010,9408668240540568223894),(1011,117108257235078),(1014,756683907134595081),(1016,7231862348606625349765),(1027,118761551593625),(1050,9371635122109512581172),(1056,40133852315655),(1061,1040457422299799716),(1066,436884902144081945),(1116,463922444504809545),(1117,85232591066091683173285907),(1118,101167217877125),(1119,9076653869361651949718),(1120,8855265917229165969556),(1121,70126147164364328548991125),(1122,69825297276990),(1123,311980235037594166445973274646),(1124,4026982453),(1125,633897844408075202315341512864),(1126,9408812373322977894601),(1127,463922444504735766),(1128,314454301432251563378183651334),(1129,1071984270166614182),(1130,47832447057945),(1131,572024230469492798),(1132,250093509938992619872183500836),(1133,572017629976780822),(1134,51682885394454),(1135,132506252386457),(1136,34088551882774),(1137,9408695262138332397718),(1138,1013416031782437009),(1139,7969952822025367224453),(1140,968391031363379333),(1141,9261094287949012394078),(1142,8855126288044705611828),(1143,60480052568134),(1144,2089153),(1145,1013427028241064089),(1147,192970331111500),(1148,508963389318815791),(1149,2097407),(1150,83571339952152),(1151,2089185),(1152,55529364168745),(1153,977365238222078024),(1154,123705863905344),(1155,454910297179234340),(1156,65289410679057909309046918),(1157,833250047998476328),(1158,34155917720069737713549316),(1159,74357498236005668642955430),(1160,8523364151435908554902),(1161,3691421732),(1162,572017632124526614),(1163,968384434159108228),(1164,833265441161150488),(1165,972894631594926281),(1166,432395047955742798),(1168,8449622213886123122823),(1169,572024229194113079),(1170,10805780544),(1171,85222285688964),(1172,106115355779241),(1173,106115288473640),(1175,30240126607365),(1176,30239925592079),(1177,972894631259349140),(1178,1153045213960741017),(1179,83023128215684),(1180,33854018585804027250196524),(1181,2048109),(1182,17181843685),(1183,2576145825246207160549216717439001),(1184,3320765255823988736044),(1185,7932928714643804070023),(1186,12349513875),(1187,123709488275604),(1188,9408695262688423854230),(1189,15101075640),(1190,4685981958111746515017),(1191,252556090025577527100190015492),(1192,100066363367449),(1193,84122639433780),(1194,8560262140434176327816),(1195,105015844151461),(1196,17181843661),(1197,972894631259349139),(1198,571992890495336480),(1199,100617327526020),(1200,9445813955001701539881),(1201,74356059178275094828253334),(1202,56631627382820),(1203,88520954462272),(1204,10805780576),(1205,2097261),(1207,1085473625417785504),(1208,8523265057949247438998),(1209,950360688727212182),(1210,123709756727450),(1211,9076626847212990808115),(1212,5704810547),(1213,572019281996005438),(1214,137453853434003),(1215,572019281996062790),(1216,572008835561537558),(1217,118207768879236),(1218,84122774044758),(1219,7932928714643804045462),(1220,101167352160404),(1221,100615582834820),(1222,72845197092194933510815880),(1223,1153027619828400281),(1224,1040445326731427912),(1225,571992890495352870),(1226,7969822190145161461893),(1227,8560320698775009566884),(1228,5570527285),(1229,201766424133708),(1230,33854018585810625662386222),(1232,38387195238940657437827113),(1233,1153061708850118878),(1234,1153053461304311956),(1235,16846012620),(1236,2140029502323630850052),(1237,32989040255012),(1238,1130533264211607716),(1240,1044961022799618249),(1241,1044961022799618212),(1242,1108009767241474226),(1243,34088551882790),(1244,7674768860557446594696),(1245,62126501003309),(1246,59380406575172),(1247,486444291267928132),(1248,9224412492627606724791),(1249,1040457421158785193),(1250,454892702644117542),(1252,101167352160389),(1253,382838957232398341),(1254,571992890495377446),(1255,1108009767845642418),(1256,74356280539203979342659716),(1258,8412616123095850721344),(1259,140204578291884),(1260,508942494772543496),(1261,454914145604223049),(1262,9076653868811559428119),(1263,50583239565348),(1264,348491351361136094301792390523677244899415),(1265,328801260268757017),(1266,8412616116498780954676),(1267,38085258954455229361668140),(1268,10133700633),(1269,8412616117598292582454),(1271,101167352160420),(1272,7583670309),(1273,1040433780048076967),(1274,40136872370201),(1275,7121298997547499782289),(1276,8254881845),(1277,495452588020785190),(1278,10804731912),(1279,55531042054214),(1281,4169419059958408093734),(1282,46733808017444),(1283,87970863521925),(1284,11879194734),(1285,69825297104947),(1286,436895898602676292),(1287,247715573369208839),(1288,3763586205431351590988),(1290,30240126844950),(1291,8560320698775009263749),(1292,3726571094801937383449),(1293,125908578640005),(1295,4868332964281059952611038222991496),(1296,999917329071923353),(1297,4649007398023202455628),(1298,292766963879641105),(1303,8855473082259450224692),(1304,328789163828887577),(1305,60480052420678),(1306,495452589698629654),(1307,572024230469492830),(1308,9372026958920956649640),(1309,139650863194285),(1310,106115691372716),(1311,9445746392767330263193),(1312,77077544414117043620905126),(1313,74357239914028594649227462),(1314,1040455223679312073),(1315,972895730301067411),(1316,55531042054180),(1320,594271669280497854515320791065),(1321,60480052568102),(1322,1026923531727184040),(1323,454917993894920229),(1324,1144046262788087982),(1325,38387490413869084560539692),(1326,140754267545829),(1327,8781695141208258961583),(1328,7969822193993922060423),(1329,67627347927110),(1330,9445746394416463552672),(1331,88255274419397643854831620),(1332,77380144799408473029337248),(1333,9445746396066469306528),(1334,9445818456959042035872),(1335,9076870067985174544455),(1336,9076838540034976899143),(1337,14905541204448148529184),(1338,105011884277854),(1339,7969822190145161576581),(1340,101167217803417),(1341,40136738152465),(1342,138001058799764),(1344,869299194036486193),(1345,119688342123799251673104425),(1346,609133602644441497256705409062),(1347,16779059393),(1348,1013416031379972241),(1349,9408708773487305965734),(1350,9076811516241478590614),(1351,101167217582213),(1352,8855473099851636269140),(1353,8301904127414524649494),(1354,9076843046387410083975),(1355,4685981958111276490793),(1356,508942496181723153),(1357,124806919266468),(1359,13221044232),(1360,77380661420849018577494191),(1361,1153045214162165920),(1362,8302021240249378193558),(1363,9408852906269715513494),(1364,8892371100950437871782),(1365,8523224525002509566087),(1367,1031424932129742981),(1368,9076874545743393079471),(1369,9076626847213997645974),(1371,8523251547150365401238),(1372,70126220906302428157116551),(1373,1819489987679658030),(1374,572019282331623472),(1375,1080943079768596521),(1376,74355727132368819156926515),(1377,17248952384),(1378,90720447922309),(1379,56631627399206),(1380,1933435),(1382,17181286565),(1383,8855121781692070961176),(1384,68009936571616385723310228),(1385,72846304040972138493051015),(1386,6494006103054195196039),(1387,8855337954475728314409),(1388,8855464055267173736489),(1390,8892375604550803497161),(1391,9076870068535266418886),(1393,9445818460256972906672),(1394,348489191426497603892315798599155198771376),(1395,463926292661289037),(1396,9445818456959444779215),(1397,628941549155530892601467281430),(1398,454896551270432809),(1400,27203708975708466122588185),(1401,9261305965378909757502),(1402,53332488495129),(1403,7047444454062500708488),(1404,101167217918085),(1405,972895727079120967),(1406,74355727132375418844422291),(1407,3136320334185749331972),(1408,1080994217999302821),(1409,752156666665238569),(1410,9076766467046702309459),(1411,46733808074805),(1412,1000293939306824141793743487026),(1413,53329065615377),(1414,1153046861281927336),(1415,106115288703030),(1416,106115355779217),(1417,1787959290313760772),(1418,4685981958111746252841),(1419,2361467000100808409132),(1420,69825498669118),(1421,51682885427219),(1422,4685972948162437439538),(1423,17114808545),(1424,12147925126),(1425,1933491),(1426,117111478845593),(1427,62129789771853),(1428,1085497268072390852),(1429,9261373529272213880982),(1430,9076667383459068944534),(1431,9445764409915222958286),(1432,3173083187703512612868),(1433,571987392802971689),(1434,4648863265240792809516),(1435,69825297129531),(1436,2097275),(1437,141295700803648),(1438,328785314934104086),(1440,508942496047636512),(1441,3394583758416937795588),(1442,9076798001593969074199),(1443,572010485097603104),(1444,4021840617514677665836),(1445,441397847553171506),(1446,30238717452307),(1447,106115154485396),(1448,67103352950434537419497510),(1449,40134926139417),(1450,17180794928),(1451,47832917008403),(1452,34088551653395),(1453,4501460462632102674469),(1454,106115690905654),(1455,106115154485412),(1456,391851654649405465),(1457,105559626096665),(1458,65289669037080275546341511),(1459,17181294764),(1460,288263915149049900),(1461,274751466596843564),(1462,53332018831392),(1463,117110136283270),(1464,1153045214296473760),(1465,69825498570784),(1466,122604070322238),(1467,463924642386993193),(1469,508962287860973605),(1470,69826572566622),(1471,69822679752751),(1472,454910296507883545),(1474,7674750854956036792453),(1475,22542136057873),(1476,1148553159809441982),(1478,15905726574),(1479,125908377215129),(1480,1581182),(1481,118211795820725),(1483,179776191578188),(1484,7932969250889076744342),(1485,441397847553171511),(1486,9408965508355497582782),(1487,69827176046639),(1489,69825296998447),(1490,7084364968207005712532),(1491,140199947141174),(1492,1040453574143418569),(1493,900775456515891225),(1494,77380107919424525945970857),(1495,8412728713642935492776),(1496,4132561614353581309996),(1498,4132561614353581310001),(1499,167679415926828),(1500,1032256),(1501,108312969494662),(1502,981902929958609095),(1503,9076798001594171465878),(1504,1148553161084879070),(1505,9445881518900375249118),(1506,972895723387936791),(1507,22542136057861),(1508,30830781591473526803578884),(1509,1148550411030552766),(1510,88255274473445787856863236),(1511,1071983720276877513),(1512,4685936903971114770473),(1513,118209782145156),(1514,4501496501875354517541),(1515,56631425687559),(1516,56631627227183),(1517,59380540940324),(1518,3726656680789526233092),(1520,463924644199129120),(1521,18610672678221916912980718385530798089),(1522,105007051849766),(1523,59380540940356),(1524,17181614132),(1525,1157525167309062198),(1528,140749837869204),(1529,56631627014151),(1530,118211795779732),(1531,140750374289472),(1532,120411020501188),(1533,1819489987478298665),(1534,2089196),(1535,247720521641435143),(1536,463901001746030614),(1537,572024229395554366),(1538,125348016988201),(1539,69826370846779),(1540,124801348304932),(1541,62129319575599),(1543,141303418437728),(1544,8892375605650314944687),(1545,9445602261634725052591),(1546,515045322516465967765447049350),(1547,7969961829224622252167),(1548,140203907596471),(1549,9076798001594171441302),(1550,15839117484),(1551,74357719596934553157623974),(1552,454903699236519941),(1554,463901000940683272),(1555,116004651442244),(1556,70126220906306276918108296),(1557,118761551470739),(1558,1153054011127505073),(1559,1824027674583752780),(1560,1783495277937418316),(1561,70126220825214540153864254),(1562,30225285519868054475153412),(1563,70126220933327874010955926),(1564,9445818439364708139153),(1565,574473094970082794893887996036),(1566,8560262142083443769477),(1567,574473094970082798742581878982),(1568,7969952822025031950483),(1569,8523395679932774531204),(1570,112710680477841),(1571,140754603090125),(1572,418884249006489676),(1573,123705863905296),(1574,9445818439365110964393),(1575,40136738021393),(1576,436892599463739424),(1577,2400521),(1578,3800484178484821090336),(1579,549493036985049138),(1580,1067478469435760772),(1581,12027664488512367419431),(1582,8412728713642868383912),(1583,463906499438460975),(1584,463901001544548359),(1585,2089231806845254059076751080964100),(1587,1148538315999994054),(1588,88255311515560969450618884),(1589,119859250946199),(1590,53332622385169),(1591,9224480046622621474994),(1592,571992890830938144),(1593,77379554490087314904653984),(1594,905307647540011140),(1595,65289410679069454651039877),(1596,8301904129064598503572),(1597,72542928559133546862944292),(1598,38385793133245025526792196),(1599,140753663467747),(1600,55531511914569),(1601,65289927228437014676447380),(1602,454910296508121096),(1603,1035941177416278153),(1604,4990042282926429514369593045598345),(1605,130298906689604),(1606,74357129233564152391721113),(1608,1085473625417900192),(1609,65289927250955564112724121),(1610,1035950523265114246),(1611,508963389319012425),(1612,7969822190145161560199),(1613,27203967239142594794635270),(1614,123708011634857),(1615,14905478154053499658272),(1616,16779092141),(1617,8892375604550803300525),(1618,10268876934),(1619,1085497268072390820),(1620,6789122479188201316485),(1621,9076770979996407218326),(1623,572019281391935567),(1625,1819489987813892140),(1626,9445881489759894175917),(1628,125908511531209),(1629,454917444139032612),(1630,1031448024021876937),(1631,140751985615044),(1632,1031425481885761669),(1633,59380406591556),(1634,6376087637),(1635,391858252256043033),(1636,118761551708293),(1637,2576143349366128589788667523276841),(1638,4685864843627626668057),(1639,53330676228118),(1640,549493036112338997),(1641,9445818456959444771017),(1642,118761551634565),(1644,9408884439714182586569),(1647,1013428127551529120),(1648,8781695141208057897161),(1649,8523368657784919343254),(1650,1085473625350545553),(1651,288263915149049893),(1652,9224227818652189425818),(1653,1153047412983898260),(1654,56628540219439),(1655,1031441426146336915),(1656,972865490711134341),(1657,9076770979996205965462),(1658,628947897160002727845331353750),(1659,436884902143926289),(1660,9076798002144061571207),(1661,1080994217999245484),(1662,1085495068914892964),(1663,1085497815747567748),(1664,328780366661992465),(1665,118211795853513),(1666,140213118358474378349418364937538652921879),(1668,14430150809),(1669,72846340893922941463986312),(1670,1049438230926401684),(1671,10805780496),(1672,8302034751047589240992),(1673,1040449724912705683),(1674,7859218286896569565332),(1675,968373436022988947),(1676,14497259667),(1677,8302007728900203028615),(1678,288265014862004261),(1679,7969714099905612644361),(1680,571992890830938160),(1681,74357129233564152391417988),(1682,4685981960860659916841),(1683,1153040266158547149),(1684,8781695141207319584934),(1685,571992890495352854),(1686,571992890495377430),(1687,62129789476881),(1688,9076798003793396162695),(1689,62129789476905),(1690,16174915777),(1691,70125556787483129102409863),(1692,534855084371945943980223701127),(1693,495452589698260999),(1694,4990042282019735149658621567631494),(1695,9076622340864584368191),(1696,9076798003793396162710),(1697,508960088569397265),(1699,70126147096801536703266948),(1700,65289410679057909309161607),(1703,55617339782623201728381015),(1704,16175112417),(1705,7932955736241568268438),(1706,1085473625350602905),(1707,17114734821),(1709,65289927187904617560219783),(1710,828762948898160788),(1711,55529028624425),(1712,2292073234949162710815533139550214),(1713,62129655373895),(1714,30829748465705265861550086),(1715,100617462030484),(1717,252558206272996199300352745478),(1718,423386197419933718),(1719,1144046262788145329),(1721,8523251547150365376678),(1722,117108257234996),(1723,9408911461862038323398),(1724,1837528577726980174),(1725,38386715538020300621275180),(1727,88859848212345678522023942),(1732,79171347292193),(1733,83569393803297),(1734,16175169729),(1735,423386197889835033),(1736,17181556940),(1737,8302034750497363517593),(1738,2089024),(1739,508963389520404559),(1740,1040432131384615062),(1742,140744266784809),(1743,572010484829003801),(1744,534855083523314630902685024391),(1745,1044961022799421613),(1746,1031442526463664276),(1748,137446537306129),(1749,8560320698774204096645),(1750,9076798001593970114583),(1754,1153054011127570625),(1756,55528894382085),(1758,64987179156600257604927636),(1760,9445818456958840676512),(1761,14966071328),(1762,954875284611965093),(1763,1085495068646285488),(1764,869295345544569001),(1765,1837521980522930254),(1766,463926291520200745),(1767,40134322102289),(1768,463893304023654407),(1769,1148553160883445982),(1771,2097371),(1772,17181548741),(1773,117108726964357),(1774,463918595274121235),(1775,1040437629077069993),(1776,33539064520742),(1777,40136536694801),(1778,869299743725363369),(1779,495452590436966473),(1780,495452590638293065),(1782,1148542163887775922),(1783,17181843629),(1784,6644531285),(1786,423386199231766547),(1787,572019281996046430),(1788,4649011904371877331020),(1789,508962289807368260),(1790,508962288800735305),(1791,1148538315932745878),(1795,88255274414892394825711620),(1796,65289927187903518518485139),(1797,117110270763161),(1798,139644487065687),(1799,139652338819167),(1800,16778895557),(1801,6510305363),(1802,7583686695),(1803,123709488275652),(1804,4169459611598991245388),(1805,14757823148216879308818),(1806,84023517582450822507331602),(1807,999917878961578119),(1809,69826371084375),(1810,8560329707623531487365),(1812,4027015221),(1813,117107988676740),(1815,1080990362929848399),(1816,30829305680793252013326340),(1820,9224371956382669381779),(1822,10773348929249242054660),(1823,30226281806193013062418436),(1824,21762140573662811898560516),(1825,17531416839961858464342022),(1827,572017632325853246),(1828,14905261978522136944672),(1830,1153027620231053457),(1832,999917878961954963),(1833,55528894382121),(1836,9076622342514455814294),(1837,67103352950413652806238343),(1839,55531042127945),(1841,454899300049502253),(1844,13503521126143398363185),(1845,9408965508355497320620),(1847,117111478493317),(1848,959367338091946117),(1849,9076870067985173766183),(1850,391847256133115929),(1851,9076870067985174806567),(1853,454892702644117512),(1854,9076870068535266394247),(1855,391853303446970393),(1856,1933531),(1857,3800484190580187258921),(1858,74356870835014338048475289),(1859,463904850171043881),(1860,463901001410486280),(1861,75869172064397314860966060),(1862,508942495712141344),(1863,53332488167441),(1870,10805321822),(1873,959350843269759108),(1874,65289927187904618030112904),(1875,4685909891719199383577),(1876,84122639843460),(1877,495452588557656105),(1878,109408185655369),(1879,572008833883758630),(1880,123709488275589),(1881,35736879570961),(1882,16782821947026167265237107175562993670),(1883,4685936913316963606569),(1884,19647295310230786880356356),(1885,55531914371117),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1888,70125630574459423940616337),(1889,31131795439656287464644612),(1890,3800484189480675614761),(1891,292768064196706349),(1892,436884902143983641),(1894,135802035544228),(1895,1004372540053184550),(1896,328789163828871193),(1897,34156250045217882449068076),(1901,162179173105668),(1903,34156176249234388490338350),(1904,14160724053),(1905,14647043587536429703177),(1907,17531453733450004876681220),(1908,27204004159657834113449988),(1909,34088820334630),(1910,572024229798355023),(1911,25993897608793307228454916),(1913,22541666271239),(1914,454917444138770437),(1915,53332622712849),(1916,436891499951816712),(1917,3726683708984293662752),(1918,69826370871355),(1919,40134926082070),(1920,549493036112338963),(1921,40136738152473),(1922,8302034751047320469649),(1923,4685896367724969664520),(1924,143617668984422448746939432964),(1925,508942496182009897),(1928,508942496182009901),(1929,62129789345837),(1930,7584202797),(1931,55530505183302),(1932,10847144917140509089798),(1933,572024230469156911),(1935,30829748429675369062522886),(1936,52232104517700),(1937,1819524072808636460),(1938,572019281995808830),(1939,572019281458880560),(1940,15839535297),(1941,572019281996046398),(1942,67627347927078),(1943,572019281996005414),(1945,56630687752199),(1946,56631426015279),(1947,2398355985748178935849),(1949,11073413173),(1950,9408884439714383716527),(1953,87971199066245),(1954,1148553160011006142),(1955,62128782958640),(1956,35737685041193),(1957,1639370194458222636),(1958,72846304040972138493558980),(1959,1843326),(1960,441403896880578610),(1961,131945757810729),(1962,122608030015634),(1963,132506252288153),(1964,141295700672576),(1965,30240126869509),(1966,106115288473652),(1969,508967235126427693),(1970,155037179813915),(1972,29140413915141),(1973,553978492522766369),(1975,1040442028197036164),(1977,40136872370183),(1978,129750895804510),(1979,15053115172981817532478),(1981,572019281391763503),(1983,2097379),(1985,35738087759922),(1986,4685936904520669257750),(1987,62129655259153),(1988,680113367083835445),(1989,3557064723),(1995,17248821360),(1996,10847144912193109417993),(1998,12282405017),(1999,10810242428942808555524),(2000,69825297080375),(2001,17181802715),(2003,16175112385),(2004,2089311044680134223620899460161575),(2005,77380144830941916288123055),(2006,1736791),(2007,1157525167309324342),(2009,69825297096763),(2010,1153054008711561376),(2011,132506655170756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333a1c2c0e31005 0xe6e6ca83850232 0x7721f1c25b0ac9 0x118c2d68703091e) (w 0x2fc0fd8833122a 0x464270804309ba 0xfd43c5873c891f 0x20cc6578a3703ba)) (q (w 0x10c330832b091e 0x2c6c27084dd04b2 0x2fc0fd8d8f1ada 0x383c1c281190736) (w 0x10ba195c39b09a2 0xf121cdc5d9079a 0x109a1e2c3e90876 0x388c3ad43f58636))) (q (q (w 0x10ee1a2860b0eda 0x322247c32b1041 0x3122064c1450352 0xf8a26bc5370a76) (w 0x20c21f1c5370a76 0x383c2b1853d0a1a 0x168a284c56309a2 0x17641e681b50c02)) (q (w 0x2084412882d1cd6 0x11242268be70d32 0xf1429a856509ae 0x158c28483e30c12) (w 0x6c05f81fb0656 0x4c41785631c1a 0x1b7462643c581c6 0x17644cb43e39bca)))) (q (q (q (w 0xf141fa848e89af 0x5f46ca43c5817e 0x20c2284c385078a 0x208c0bb831f12de) (w 0xe141e2817d017e 0x2d744fb450b891e 0xc7c6a7850d9002 0xfc39d81da8a6f)) (q (w 0x3cbc48a8ba30ee2 0x1b8c3058153068a 0x142c31e853710fe 0x2fc0fd855b0a12) (w 0x5ec0be81770656 0x14262478385078a 0x365443f831f0a19 0x20ba285c1770a7a))) (q (q (w 0x2fc009850b0a12 0x5ec0be832b01c6 0xfd42478385078a 0x10c205fc0bf091e) (w 0x25c67783cd1ede 0x166a071ce250a06 0x1a3a195c45508a6 0x10c4236844505f2)) (q (w 0x140c04b811d17f2 0xa847d5411d879a 0x6e400942f9893e 0x2052071c84b01c6) (w 0x201440488171d06 0x1b6c1074385901a 0x1b6c6ce882c878b 0x278a229c81d103e))))) (q (q (q (q (w 0x2fc415448f87d2 0x140c6a884530a07 0x83e28186db041e 0x210c478894d1091) (w 0x2e3426f4453908e 0x21e44a68bf689bf 0x258442d450990fa 0x21746ce88b08a17)) (q (w 0x14de4a6882c8a1b 0x1424478850b0a1a 0x213c6ce88868a13 0x367445645098a12) (w 0x2074107850910b2 0xeb424e84c68a13 0x15c429a84151172 0x14361f481950a02))) (q (q (w 0x20644f0860b09bd 0x3e8a26fc8f10a1a 0x349c32084450bca 0x65451f85010aee) (w 0x2234445880d0c16 0x27d226fc8f109be 0xa24115450d87d2 0x54c1a281cd0d2a)) (q (w 0x20920a9cf2f146e 0x20bc41184df0a1a 0x140c10785e10a12 0x1b7c4114345903a) (w 0xd16281834509bf 0x21a2229c4531075 0x1426437886d1a4a 0x1f1408c862b1119)))) (q (q (q (w 0xe14229850914a2 0x17944788b0d0632 0x2a1c33b88f30d56 0xe9a1c2c20f0a06) (w 0x9e4567835d032e 0x23f43058abd0d72 0x167c17483a488a7 0x123c5a983ad02ee)) (q (w 0x65c47243a59efe 0x2af435c8ad706ba 0x114c1d2888d0c16 0xe146758831103a) (w 0x179434888f10bc2 0x2a1c33b88f30d56 0xe161078503068a 0x2c3418c8e7f10d5))) (q (q (w 0x23cc40b8889108a 0xe962818a870cee 0x21ac0878a3d1659 0xe943008e7f0282) (w 0x2114444881700e2 0x19b433b88f3070a 0xd142818a870d56 0xba426643859046)) (q (w 0x202c24783ad0b3e 0xc3418b831d0ce2 0x15e40e486b906ba 0x16d408788790cbe) (w 0xb3451a894d1bce 0x182c1f48eab10be 0x20e443d887d10e2 0xd141c286df1eb2)))))) (q (q (q (q (q (w 0x140c10785e1017e 0x41428087e2868b 0x1a8c69389a6870b 0x14040c4846f0aee) (w 0xe9640e88031062 0xe941f489f51039 0x20941078503068a 0x210c4bf8848874b)) (q (w 0x3b1c5d84453908e 0x38bc2a086b5176a 0x37a46658bdb0762 0x22bc45b81a11b9a) (w 0x3b0c72943b190b6 0xee45ed85e9091f 0x2174501857b0342 0x114c1d885371162))) (q (q (w 0xe94369834507d2 0x3bf21d8c503041e 0x6846cb82df0c16 0x221c4468291138a) (w 0xec441d888b109e 0xe943698345041e 0x152410542df8a06 0x21bc705881b00e2)) (q (w 0xa441c388b11d06 0x114c1a282df1062 0x140c1d286d307d2 0x182c69942df841e) (w 0x114c41882df0763 0x1b4c1a2820f07d2 0x3ea216fc503074a 0x16c471183b99dfa)))) (q (q (q (w 0x34942f485e712fe 0x221c446857b0c16 0x83c16f883b1116 0x140c1d286d3068a) (w 0x390c146864685bf 0x235c1b0836706ca 0x28d42da865f007e 0x211c424860b1bce)) (q (w 0x19ec263445387d2 0x10542f283ad0b36 0x206c1f485010e86 0x20c2284c8b70a1a) (w 0x1b4c22985090762 0x222c1d8888c88a7 0x1b4c16f84531076 0x140c10785e1074a))) (q (q (w 0x134a16fc82f068a 0x10ec34a8c070682 0x388c2f485e71f52 0x34944bf8b1514a6) (w 0x365c2bd8f590c16 0xd1636f89348683 0x20521d2c87d1032 0x200a21dc879126a)) (q (w 0xe144264453926a 0x10ec6ce84531016 0xce4480884c870b 0x217c7d48e0b180e) (w 0x25fc58a8a531c46 0x182c69285e90bce 0x1b7c7ac880b10f2 0xe1605f83a5070a))))) (q (q (q (q (w 0x22bc40c8d9d11d9 0x122469b43a58036 0x375c4bf800f07c2 0x6c737883501e6) (w 0x206a21dc4ff0fc6 0x367447f843b0762 0xe9627f87e3074a 0x1f8c1d280ff1029)) (q (w 0x140c1c285df09fe 0xe9610782df103a 0x216c6e683ad1649 0x22dc75b886d1c16) (w 0x10ee1c288af1032 0x1645fc84890869 0x6846e6820b075a 0x179c1dc445389fe))) (q (q (w 0x25fc5298e230bd2 0x217451783b9957a 0x24ec5f344d38522 0x133c33b83ad0a13) (w 0x143627f810511e6 0x143440d860b0771 0x83c16f845309a6 0x207414885030da6)) (q (w 0x21a44c58d148773 0x39bc75b80ff0312 0x10ec1dc88151162 0x20741c283a50da6) (w 0x83c2ef82df0a06 0x50426c8152870b 0x2c5452982a30402 0x3654419860b12fe)))) (q (q (q (w 0x83c1c28831103a 0xd0443c4153905a 0x2fc0a986df10fa 0x54e281881d041e) (w 0x23fc1a0c2a31065 0x140c10788310522 0x9d20a9c81d02a6 0x9d40a9438589be)) (q (w 0x206a1d2c2df0a06 0xa441a043b9906a 0xe141d286d31062 0x83c40e850302a6) (w 0x208a0a9c82f05be 0x32fa107c503068a 0x200a16fcbad078e 0xd742d5420f841e))) (q (q (w 0x194c41043419cea 0x15ca1a2c3411066 0x121413b847b0ede 0x127c17381c90c5a) (w 0x46473a830306ba 0xb6c15980bf0582 0x127c04c882085cf 0xb9c16d813b09a2)) (q (w 0x91440f4099868a 0x140c10781530132 0x26641180bf0f9e 0x21b2122c6df0681) (w 0x3274173c861129a 0x216a122c2451066 0x2a4c1a0c84f129a 0xd16478811915d6))))))) (q (q (q (q (q (q (w 0x3a1c2c6df0ec9 0x372454380f9033a 0xc645a78de51ce2 0xd141c282e70682) (w 0x20b428188f1048a 0x29942378d90833b 0x24fc26c897e848b 0xb9e0fd8831027e)) (q (w 0xb7e27f86df05bd 0x9140bb82e71721 0x20b40ce86df09fe 0x26410781530a06) (w 0x19dc12640999046 0x2fc4b480ff0992 0x67628188df0a02 0x3d3c281420f9006))) (q (q (w 0x3b7c1468abc848b 0x294c71183f11c86 0xd84305897f1b2e 0x3e145b0424d86ce) (w 0x3ad2173c11906ca 0x23bc35b83f10cc6 0xd061b3836114a6 0x16b42708d0509b5)) (q (w 0xfc43948e42868b 0xd8435a8a5311de 0x44c4d4438586ce 0x260430b8e6317e6) (w 0xe9635e8b371416 0x10ee240848b0889 0xe965058db90749 0x23742538e6318f9)))) (q (q (q (w 0x1bc409b445389ba 0x16cc1f884530226 0x15ec1738341068a 0x322089c36706c2) (w 0xe14089800102d6 0x1faa064c57b05ce 0x135409f41138e02 0x236434882dd0cd6)) (q (w 0xe4c5ec83530d4e 0x44a0b5c57b072a 0x150c2a0816b02f2 0x32436d83a50a6a) (w 0x44e0338c208193 0x7ec06486db17d1 0x83c04c8503048a 0x37d2064c82d02a6))) (q (q (w 0x634782416b894e 0x7ec126883085bb 0x2f646b0424d85ce 0x294c60383f10c8e) (w 0x934418860b12fe 0x91441682e703f6 0x54c04c820f0192 0x32632585048133)) (q (w 0x32208ec5d90239 0xeb440340c98db6 0x209428083e9082a 0x54c04c8503023a) (w 0x1d6c2f58abc823b 0x76c7218737051a 0x28d42da803f049b 0x182c71183e908ca))))) (q (q (q (q (w 0x200a1a0c36706c2 0x3cac6f3411d823a 0xc921a0c3410c16 0x19ec26b43258dbe) (w 0x1ad451a4345997a 0xfa408c8e75119e 0x1ba4033841a870b 0x1ae412c81db0e6e)) (q (w 0x34ec6f385b50cbe 0x2ee41c288310c16 0x3240fd83e91bba 0x9d441243858a06) (w 0x140c1c288230dbe 0x208c192881e84eb 0xd1213ac2750a06 0x9d408e43258372))) (q (q (w 0x3e0a13ac1530132 0x29412743458586 0xecc0338418814b 0xb841c482a2849f) (w 0x16c4333865f11ae 0xa8e3058345049a 0xa8c1c2c2830c8d 0xa8e3058e2307de)) (q (w 0x150c1d2c3670499 0x16bc32f8df711ae 0x388c1a282a30b6a 0x3334418860b1a76) (w 0x140c06481fb048a 0x47413a81530132 0x1ec412786e88547 0x129423385471bf2)))) (q (q (q (w 0x3ccc6638a3509c2 0x93e6ee83e90232 0x207c1fa8ba710dd 0x207a127c0bf049e) (w 0x69c42743b38372 0xc9441241a78c3e 0x93e281824f103e 0x213c3f784950735)) (q (w 0xf8402c81790216 0xc9651a8141027e 0xe147978b370499 0x182c71183ef09b2) (w 0x150c1b083a4849b 0x16bc32f8df711ae 0x69c192824d0b6a 0x182c1a08d3b1c46))) (q (q (w 0xa8c12782e71062 0x26428180c903f6 0x20bc08e827502a6 0x3261b282488133) (w 0x140c04c80bf0271 0x4e628183c5023b 0x54e3548b0105e1 0x21c20d3c0711049)) (q (w 0x1332126c8391cfe 0x92c33b86071bb2 0x1b7c3848a870d56 0x93c1998426849f) (w 0x4e4281819d023a 0x39fc446424f85ea 0x9d600d83b906f2 0x1ad42df81c91ad9)))))) (q (q (q (q (q (w 0x9e421f86431ade 0xd740bb83a71196 0x200c08c824911aa 0x3dfc33685e504ea) (w 0x23c454388310d56 0x67416d80990dbe 0x92608e85e30a06 0x93c124824d1015)) (q (w 0x2d9a124c139033a 0x2c3c5d7424d959a 0x140c08e82491046 0x93e1488ed08493) (w 0x66463d818d02e5 0x67408e881d174a 0x9241c381390a06 0x54a09cc11d0216))) (q (q (w 0x133c33b867f078e 0x1c220a9c4ff0992 0x5ce36d8def15a2 0x51402c8ad316dd) (w 0x37040bb820f02e6 0x13fc08e80990db6 0x54a0b9c5030272 0x4e408e81730216)) (q (w 0x241464c41398a06 0x30ac26783d5001e 0x140c280810502da 0x4e40fd811d1232) (w 0x202c3cf861a82db 0x47428180bf02da 0x254430d40bf8272 0x140c04c88231bbe)))) (q (q (q (w 0x2fe05f8139023a 0x174c36d849305f1 0x190434d893a82db 0x170421986090f4a) (w 0x100c0f680830862 0x21f407c810d001e 0x13fc0b682df02a6 0x140c04c80bf0ba6)) (q (w 0x343205fc139023a 0x3241b28301057e 0x47404c8119048a 0x2fe10780bf0272) (w 0x47405f8d671041 0x2fe08e810b0272 0x326354859905e1 0x137c05f8ceb0239))) (q (q (w 0x7c411941198a06 0x1a7434d85ff0c02 0x15fc54386ab0cda 0x3e408684df1046) (w 0x2fc281811d0232 0x19fc06441198132 0x41447984cf0cee 0x3d4c10541058a02)) (q (w 0x66440e880300e2 0x4740828d51174a 0x2fc2818119070e 0x416412811d0216) (w 0x2a5446982690439 0xb3c00789f30466 0x32208cc67305a2 0x6e44e181190b1e))))) (q (q (q (q (w 0x173471282cb023a 0x26405f857f020a 0x10aa064c11d0216 0x3e400784890806) (w 0x140c27f8ad117f2 0x38c300811d0382 0x212c1e685cb0b36 0x26405f857f0192)) (q (w 0x2fe5db82988133 0x139a064c12f1221 0x1702071c55109f2 0x2cc2082cc370d8a) (w 0x13cc273411981ae 0x5fc512411d8956 0x54e2598c888273 0x5b6278810f0281))) (q (q (w 0x3a0b9c62515bd 0x1274278419d987a 0x83e4cc84be83e3 0x3c22122c0150409) (w 0x15c0fa42498396 0x20a2134c5bf0b7a 0x26443a42758036 0x2d1420d42a390e6)) (q (w 0x13cc41442cb8286 0xb0477742df8132 0x514170803700ce 0x26441342e7827e) (w 0x512192c82905f3 0x330c42b4341806e 0x5e43f5437993ca 0x15e02b83168737)))) (q (q (q (w 0x20ea1d2c7ed0289 0xe961d287f5170e 0xbe21dcc6df1bad 0x19b454342f98036) (w 0x30b415d86ed061e 0x1b7c0df8a3d0746 0xc645448b5f059a 0xaee36f8319161a)) (q (w 0x3a1e2c3f909cd 0x340c60b8bbd148e 0x12ac2798eb107ba 0x22721e3c3b90dbe) (w 0xf1c429883f1b3a 0x1b7c6ce43c78dbe 0xf1c41e88511126 0x11fa15dc2f90576))) (q (q (w 0x394469143c78a9e 0x13cc7588b2f0a9e 0xee4414868d0956 0xbe415d88270dbe) (w 0xed45f342bb993a 0xfc679686b887bb 0x9d415d43f58c16 0x153c27c83c48833)) (q (w 0x109e0d089de878b 0x1aac26085e51379 0x20ec4218453876a 0x121c56c864888cb) (w 0x153c12185730a16 0x2af4456447b8dbe 0x138c13c8d6f0b7a 0x178c51e8573074e)))))))) (q (q (q (q (q (q (q (w 0x181422a8aa30a16 0x22c423d844512b2 0x3dfc0c7868d0772 0x31742328f290bca) (w 0xaec64e84190db2 0x36741bc43a78dbe 0xaec36f8465074e 0x3ca42f28c9d18ba)) (q (w 0xde61dc84448577 0x2aa1d3cf290bfe 0x31ac0b8816f004e 0x15cc243846d09e2) (w 0x19dc34e83a70a9e 0x63c35385ff0c02 0x1a341dc86df1e52 0x19142e340278832))) (q (q (w 0x85441d43a78afe 0x9c15d44658fda 0x69e0d38140804f 0x153c63942bb821e) (w 0x2994222847b89f2 0x13e41dc86df031e 0x9e20c80270773 0x1a24273867b0b8d)) (q (w 0x152c36f8b708833 0x1b7c0ca84fb0ae2 0x122e552844488ff 0x1296532847b1b21) (w 0x2caa071c68501c5 0xd6c27744a78cda 0x147c2ac435b88f6 0x1af2267c4e909da)))) (q (q (q (w 0x35da269c53f0c22 0x3d1226ac62f080a 0x1b8a26bc6850aa2 0x136635586a90d32) (w 0x19dc3488b7509d5 0xec2d944dd8cda 0x137e5f981430072 0x3b2270c10b128d)) (q (w 0x3b625982d50262 0x2194271c01b10c5 0x141600d88748a07 0x1f442f942a38546) (w 0x264448450b8e96 0x155c18a450d8036 0x14de2fa8ca68a3f 0x15122a0c4490829))) (q (q (w 0xd9446d454391ee 0x288464a84ec8a8f 0x13dc255868d025e 0x15c61f284148a93) (w 0xcb22c7c5ff0b41 0x12fa2ccc15b1b7a 0x1da41ab45a18946 0x3b8c0a245a39b96)) (q (w 0x2edc14b45ab827e 0x17ae1b48c068b8b 0x16ba307cb9707e5 0x2a3230fc5b118b6) (w 0x1eec2a246458aa2 0xe40a0464b8e96 0x19c64b5858c8ca7 0x19ce3c987870c3d))))) (q (q (q (q (w 0x171c2de81eb0bc5 0x1a3e2a78cf88bc7 0xd3a351c54b19f1 0x31ba1a7c6f7095e) (w 0x1b4c6eb46d98d3e 0x1bb633a8e108dcf 0x1c262bd8f3518a9 0x5ca389c9070979)) (q (w 0x17dc2cd4717880a 0x11dc23c84e88e43 0x1d960388c248ec7 0x1dae02f803f0285) (w 0x290a3b7c0710595 0x11123b8c689080a 0x1dde5348a6d14d6 0x1df6120823b072d))) (q (q (w 0x1f723cfc05f141d 0x12bc62047a38afe 0x100c03e842e8f7b 0x1f5646383008f8b) (w 0x35023f0c3211b41 0xffc7a647e38a96 0x1fbe1d68dcc8fdb 0x201611c823705c9)) (q (w 0xb601680df001d 0x19ca06fc0fb02b1 0x3782339cb6d17c2 0x15741ca48079c62) (w 0x62c61c48358d7a 0x15de0c68576906f 0x2f6a3bbc4f30eed 0x20e62f48abd046e)))) (q (q (q (w 0x1baa38bc6890e2d 0x139a41dc06700be 0x3232423c4ab09ee 0xd9435c48498d1a) (w 0x21365eb8c609097 0x1936354864d0d4d 0x214633d8ce10cee 0x1b22429c6dd1859)) (q (w 0x1b2a2bac6850aea 0x15d2364c6d50d0a 0x9bc2e145758daa 0x1a241ff857f0b96) (w 0x3b2231ac6350c72 0x23463a46cb8522 0xd1e163834690af 0x1102339cb470ce5))) (q (q (w 0x1a145e04441887e 0xade15b8e4c90b3 0x18a6314855710b1 0x1c5a42dc3af1419) (w 0xe7c35d47178b92 0x1adc2318414873f 0xec1fb485d8a7e 0x157a45cc415083a)) (q (w 0x102c67148c78a7e 0x233e0be8c709197 0x1a3416a81310625 0x235634484ea91a7) (w 0x149a46cc1091c55 0xe5206ec4c701ba 0x5ec68045278472 0xf661ec8bf491bb)))))) (q (q (q (q (q (w 0x33da46fc6d1188d 0xd941fa48e586ca 0x23ce139863891db 0xf3e1e78bd30f5d) (w 0x1166015845907b5 0x1a1c3678679061d 0x13b42118c8691eb 0x24bc0a2442399e6)) (q (w 0x1196232814091ef 0x17be37787c70bdd 0x14b629984390a59 0x14ce34584030e49) (w 0xc1c1bf88f30b7d 0xb3434584b705da 0x9ce139831691fb 0x240634581ef14be))) (q (q (w 0x11142068add11f9 0x342bf87dd08ee 0x12cc2578677045e 0xbb225ac4b501c2) (w 0x12da183c2cd060e 0x12cc25786770afe 0xc1c25a85be896f 0x15fc34580e1096e)) (q (w 0xb342bf868b136a 0x6fc07a82f0860f 0xc1c16681ef0466 0x16742fc88f2896b) (w 0x1a0411982e90d86 0x38448083170626 0x11dc18382cd01b6 0x15fc25a85bf0fba)))) (q (q (q (w 0x6fc17840e18d16 0x1a044d889a685d3 0x240409880e7081a 0x11dc07082e90466) (w 0xc1c25a87dd0b7e 0xb342bf868b001a 0x18e4745864c81c3 0x16fc02a84091202)) (q (w 0xb3434581f30fba 0x384007857f1b46 0x36ac46182f081cf 0x15fc07383078382) (w 0xc1c00740e7859a 0x15fc34585bf03e6 0x33a2183c0e1059a 0x1a64318837f01d6))) (q (q (w 0x15fc6d180e71bda 0x1112073c307059a 0x1a04256870b0e42 0x103402a83170696) (w 0x328c11982cd0b76 0x1a2c073857f1822 0x70400740eb8c4a 0x3a1a5c1f3060f)) (q (w 0x7cc1a58409942e 0x38407585c30697 0x3ae34580e70afe 0x102600781c10811) (w 0x3842bf834b0b7d 0x167a1a5c68b01ce 0x1a040df82e9098a 0xc5c52c86c306fe))))) (q (q (q (q (w 0x7cc3ee80551202 0x384166857f0812 0x39e1a5868b01ce 0x3ac2998dab001d) (w 0x3842bf834b01ce 0x1a2c205872481cf 0xbc5dd82f081d7 0xc1c2cf402f801e)) (q (w 0x3ac07082cd005e 0x273a017c57f01ce 0xf5c2c740e18962 0xbc2073c1c1088a) (w 0x234c00742e99642 0xc7457e89d0860f 0x20921a5c2cd155e 0x172c401881d13ea))) (q (q (w 0x16e41a583e10b9a 0x13321a5c68b005e 0x13621ebc4ab07a6 0x11e41d38601169e) (w 0x149427983d7088a 0x1bdc1a78a4709e2 0xd2c01785c90262 0x15fc16684ab0d02)) (q (w 0x1b04479434f8d16 0x13c42e38d5308f2 0xf5e345813303e6 0xd3a1ecc10d07b1) (w 0xf5c1ec800f01f2 0x15fc34584ab0d02 0xd2c01785c9059a 0xe9c0f78272869f)))) (q (q (q (w 0xd2c166868b0466 0xbc42cb84cc84e7 0x3e401784af059a 0x200c127882487af) (w 0x66440e88231062 0x2ac418e824f85e2 0xb3434583a70466 0xbc2e485cd0b96)) (q (w 0xb3412743a78696 0xbc2e685c90b96 0x20fc4ec88a0849f 0x10260df860287b3) (w 0xdfc471812b049d 0x1a2c0f985c70c72 0xd2c01785c9059a 0x10241d38231087e))) (q (q (w 0xe9e5a7857f07a6 0x93a1e9c2910c85 0x2d3c1d3800f155e 0x2d7a127c10b07ae) (w 0x23ca1d3ca3d037e 0x228a257c4450db2 0x7841ec44b58132 0x2a0c03883850e72)) (q (w 0x26441f88831142 0x12d477e86b90d26 0xa8c257845f0c5e 0x169417a835d074e) (w 0x93c2e485cd059a 0x7cc2e38609006a 0xd3c1a5857f0d16 0x20720f0c02f0b96))))))) (q (q (q (q (q (q (w 0xbc2e585cd034e 0x7cc0f08317021e 0x69e40182cd0d16 0xc740f0c12b1555) (w 0xbc20d3c2cd034e 0x69c007810d0382 0x46a0d3c3d7059a 0x46e1668319074e)) (q (w 0x93e18c83a7156d 0x93c06d8af9001d 0xb3418c8b4f0236 0x46e0998aaa81b7) (w 0x2abc18e81e1001d 0x262407881e1859a 0x704174424f863a 0xb3409982a3801e))) (q (q (w 0x203c00d881085d3 0x6c41f42bb8576 0xba415dc2bb107a 0xbc2e685cb03c2) (w 0x49c15d41e1834e 0x17342e581e10262 0x209a093c1a7005e 0x376420441e184ea)) (q (w 0x159c2a78273088a 0x1a04278850f0d3a 0x78407084b3148e 0xd2c0d38127049e) (w 0x15fc166802f0b96 0x23cc18b42738d16 0x39c00781f30b8e 0x69c09381e101c2)))) (q (q (q (w 0xb3401785c90696 0xaee139868b0afe 0xba643f83d3116d 0x247444b83d310e5) (w 0x207417486b90d26 0xc5c1ae86a90bca 0x117c16686090b6e 0x13c424e86770ab6)) (q (w 0x78415d854f0d16 0x17240d380db024e 0x36e01785cd0696 0xa8e2e381f30545) (w 0x15fc166834b01b6 0xa8a06dc2730d16 0xaec06d850f0ec6 0x69c093824f03c2))) (q (q (w 0xb3401785cb0696 0x36e139868b0afe 0x7cc2e386c5062d 0x3842ab80e7001e) (w 0xd2c0d3812703c2 0x9cc345857f059a 0x2c7c28740e781b6 0x36c34c80e709d2)) (q (w 0x69c093824f03c2 0xbe01785cb0696 0x255a06dc3b5137d 0x198c4c940e785a6) (w 0x17d42ea859c824f 0x93e270881e834f 0xc0a139c6850c89 0x29ba151c3011e32))))) (q (q (q (q (w 0x142c32042bb8af2 0x31611780c485d3 0x246a1a5c1851e85 0x13e41e3434f89fe) (w 0x5ce2e48172870b 0x1fb21e3c4b10d45 0x1b746da43d389f2 0xf6636e849e87af)) (q (w 0x1c4a095c12b0fc1 0x1b747da4409876a 0x12d634585e2895f 0x1662232c13b08c9) (w 0x7ec14944b789fa 0xca6194881e8527 0x9a2262c0d1001d 0x99632b85bf04ca))) (q (q (w 0x9a636b869f0a99 0x19aa23ec48508f9 0xbc42744859422 0xf2422244cd90c2) (w 0xf4e1e98717148a 0x1bd2270c01b1125 0x514033805f169a 0x141628288728a4b)) (q (w 0x14ce2e583d10b3d 0x153619d83390601 0x1a242bf85cb121d 0x163e08085ec8acf) (w 0x165e342855119f1 0x9922ccc6db0d55 0x16f40e081b9083e 0x2ca4653857f0d12)))) (q (q (q (w 0x26444a41b98b92 0x1a3443542658036 0x16de6628542883f 0x16ee243854f0add) (w 0x11122f1c265113d 0x1da421e45f98a96 0x8bc11882b88c07 0x5e414a895c8c73)) (q (w 0x195e0e888ec8c8b 0x32f206fc08d01bd 0x3d245a4469d895a 0x1b061ff8ec08d47) (w 0x2d42361c4891879 0x274236ccbd107c2 0x1bde166810101e2 0x12fc25084a31935))) (q (q (w 0x118c20d47138986 0x4b427e8d488e2f 0x1c9616689868e43 0x3a3eec023001d) (w 0x3ae23f0c7211c12 0x264422247ed91ee 0x1504353869b15e6 0x39a431e86e30aca)) (q (w 0x1e2c3ed844707ee 0x1cdc39e873f0eb6 0x3bf460181c903ba 0x156c5b5833f1bc2) (w 0x2c6475386ad070e 0x333c08a87ed0472 0xd945ac895d16fe 0xcfe2d2817d119e)))))) (q (q (q (q (q (w 0x113457f47ed905e 0x20461da84c31cbe 0x1c8627e87211211 0x13c241ec9831885) (w 0x12d634584b50d8a 0x2702082c3ff0209 0x3c0a41fc23313ae 0xda41a3484f875e)) (q (w 0x198442d43478d2a 0x397c1f081f090b7 0x74436c41f193fe 0x19c20e46d986ca) (w 0x210608a8840919f 0x1712476c2c90545 0x8ee32086470476 0xaba2e2caff0981))) (q (q (w 0x214e159885314aa 0x16ba479c93d1619 0x154c22748fd88c2 0x49c35c426984d2) (w 0x318a093c36503a2 0x1a3c22245538222 0x102c52043c7878e 0x138604c84e08d1f)) (q (w 0x240620a8a710c8d 0x3a482c3cf0861 0x161451b49079196 0x13247588ea28b0b) (w 0x4b446549098956 0xeae42983aa9197 0x30c2429c10911cd 0x234448948e79626)))) (q (q (q (w 0x30041b48111022a 0x1112487c1d1136e 0x33b41314385870a 0xdac498861703ae) (w 0x245647b8b129223 0x225a131cb7f04c5 0x245a48cc0990036 0x246e34f855512fa)) (q (w 0xc042a6825919cd 0x15546a042598606 0x31dc3f0491f8d0a 0xff61fe842a8fc3) (w 0x2262215c319103d 0x24be451892d8036 0x2ef249ac7e30889 0x13e40988a470fc6))) (q (q (w 0xf8c479493b8d1a 0x11a218cc6dd0632 0x6f42c743e3863e 0x11a603e800e837b) (w 0xc664188319103d 0x2d722c7cbbd09e1 0x10ec32c86090d72 0xbd435286910d36)) (q (w 0x17f41ba82af06ba 0x20c441286dd147a 0x2f6c0d0881c855f 0x19661ec883086eb) (w 0x226a352c0991051 0x36743fd450d8a1a 0x125c05b48f39616 0x9dc32d8317009a))))) (q (q (q (q (w 0x189c0f78ae30cfa 0x1362e7868b1822 0x2de1ba8d9d1089 0x2dc45288f31085) (w 0x1aac2f28747056e 0xa941d18321009a 0x9c1f183d70cb2 0x20c436e8319104a)) (q (w 0x138444e404d855e 0x9ec55d8a72816f 0x9de617811e83df 0x27ac4de89eb0981) (w 0x346400742a590d2 0x1f0443842af99aa 0x241a15bc87910e6 0xdec65a431997a6))) (q (q (w 0x2be057881e86eb 0x11a21f1c76b129d 0x1e9421940898112 0x30da234c4310b82) (w 0x34b44e6810f0392 0x196625684c889c3 0x312232dca951571 0x11a23a3c5630a26)) (q (w 0x1322029c04700a6 0x131a06ec69b01ba 0x13d44ad44698e16 0x1e9657c881e8ed7) (w 0x15ba421c5cf1a51 0x13fe34e84ff0912 0xb8a1fcc3f91a71 0x15be333866514ae)))) (q (q (q (w 0x1a763098ba30c8d 0x207a422c6ff00ed 0x3f440f410b8216 0xb46168881e81fb) (w 0xe5c12a82670d99 0x2e7c32346cd8726 0xb1445d48f38c26 0x241e79383949177)) (q (w 0x2af249fc6dd1bdd 0x4b43d7423f847e 0x6c60d8881e929b 0x207a16cc2db05b1) (w 0xbbc40f42eb85d6 0x22f645e881e85df 0x207a45fc8bf103d 0xbc440f42ed85da))) (q (q (w 0xbce179881e85e3 0x207a083c107103d 0x3c440f40f581ea 0x3e607c881e81e3) (w 0x207a080c101103d 0x6dc40f410d821a 0xc6e18d881e836f 0x207a18ec31d103d)) (q (w 0xb3c40f42cd859a 0x6fe0df881e859f 0xcd20e0c1c1103d 0xb6c198433585b6) (w 0xcbe16d832e8663 0x70a196c2db0659 0xb6c0e341c385b6 0x253e4f7881e838f))))))))) (q (q (q (q (q (q (q (q (w 0x3a24a8c9c9103d 0x2a3c40f40e985b6 0xd361a6881e92af 0x207a4b0cab3103d) (w 0x2e6440f496d9536 0x25fe5a7881e92df 0x207a4c0cb6f103d 0x2c8440f49879726)) (q (w 0x264668b881e9317 0x351a4cbccc1103d 0x23a440f499985b6 0x267e6ae881e91d3) (w 0x207a4d3ce09103d 0x396440f49a99d9a 0x26d67ce881e935f 0x207a4c4c989103d))) (q (q (w 0x366440f43838706 0x186e30d881e937b 0x207a4dfcc79103d 0x2fc440f48c19182) (w 0x270e53c881e9383 0x207a34bc697103d 0x36ac40f4945928a 0x4e16d8012938f)) (q (w 0x12da2f6c5ed103d 0x30ac40f42db85b6 0x272653e881e896f 0x207a3dec7bd103d) (w 0xbc40f43a7874e 0x6e60dc881e805f 0x207a392c725103d 0x1bdc40f427184e2)))) (q (q (q (w 0xeae1d5881e8def 0x207a3f0c7e1103d 0x25e46dc41bd837a 0x54502481f877e) (w 0x4547794979802e 0x14ce2bf8532939f 0xb924e8cb130281 0x18f414949cb9396)) (q (w 0x824739841a93a7 0x1fc607d87f093af 0xb041818b331dcd 0x23461b488d08607) (w 0x66c4db83690605 0x3af46bc4303833e 0x1a0c34c86ce93b3 0x279627c8c2893c3))) (q (q (w 0x11a24f6c2cf05e1 0x306a234c4f30956 0x14f479749ef8d0a 0x106418586ce93e7) (w 0x13a466c862f0ba6 0x1a24273867b0cee 0x13d4466430b87fe 0xc7445f48cd8956)) (q (w 0x305c66a800e93ef 0x24ea500c4f90956 0x30523b5ca010ed6 0x20ba500c22d048e) (w 0x1dc44174a03948a 0x11123b8c4ab09f2 0x12ac1a787711406 0xd3e255834e8ee3))))) (q (q (q (q (w 0x4d43f18bbd09d9 0x122a501c4f9078e 0x122e20084f909de 0x122a1e3c3c7001d) (w 0x39bc079800f025a 0x15346734a0d869e 0x232448889131a5a 0x1424434454d8582)) (q (w 0x153428488b0941f 0x122c087866d141e 0x12ac26383ad069e 0x1dac3b8824f0d0a) (w 0x335400784f91972 0x3dc50180f709f2 0xd3c3b584ab141a 0x3de25584f90992))) (q (q (w 0xd3e17f866716ed 0x1a1434f85550d8d 0x3ac467f8e168a13 0x208a2a6c0f70b32) (w 0x1a7e4108599804e 0x9c41046c79056 0x129627c84a48ed7 0x1b1e1b3836b0d8d)) (q (w 0x385c67987e30e15 0x2ba385c4ab09e6 0x2c09a4771805e 0x280e31a8bce8017) (w 0xdd21a7c1d1069d 0x17542cd43758daa 0x15921e4c3c90bee 0x17de411882b1b12)))) (q (q (q (w 0x20427e812d02b1 0xd5c3b487d0941b 0x7444e645f18be2 0x283e02e820a8fa3) (w 0x10d62ea843b0869 0x26da21dc0fd05d9 0xbb2508c25d04c2 0xb240904a1385a2)) (q (w 0xd3c4c983050082 0x1d1449c870f03a2 0x2bfc72f434f86ca 0x285e13f8c0a9273) (w 0x111250ec48316c9 0x3c1e480831a16 0x346433d84ad1332 0x17541e684c71436))) (q (q (w 0x111424083fc8793 0xff44e3800e87fb 0x24cc26586590cf6 0xf243de85d50216) (w 0x5ec3fb410b879a 0x15e02a80568793 0x42e08584f50d49 0x25ba1fec07d1439)) (q (w 0x3e400744ad97a6 0x136a265cda511d2 0x14ec30683ef1466 0x136e50886b887df) (w 0x15b20c5c18b1bb5 0x10c721453b8912 0x190c12083908adb 0xd9c7bd4391851a)))))) (q (q (q (q (q (w 0x28408381748cb3 0x1ef611b89aa8143 0xeb4474c1991409 0x55a499c59b0b3a) (w 0x11124b7c079025a 0x3c024ccc5ff080a 0x1e1445c49c78946 0x23cc70a8f2c940b)) (q (w 0x149c1c94a1b8c16 0x197c3c2861e8a4f 0x287660386b90e82 0x94e5cf82531e59) (w 0x288a512cf131e8d 0x15942948a278a56 0x28ae01a87129453 0x1a34259813109e1))) (q (q (w 0x12841d7846a945b 0x12fc261801d035a 0x7544db446b93be 0xfc47041d586d6) (w 0xebc2614a2f936e 0x19ce30586729467 0x191a502c75b1409 0x2c1c2318c51071e)) (q (w 0x105401d84151022 0x197c64586a8946b 0x197c42e46918d22 0x541fb8c8490bb) (w 0x1ccc3c28c690002 0x32ec250843d0eb6 0x1b9c29d4a3f8cca 0x14ee27c85510da6)))) (q (q (q (w 0x11ea373c2f91051 0xee40f0447b831e 0x29041dc86a49483 0x1b7c0c7846e8773) (w 0x11fc0f042df85be 0x209a237c80305be 0x19dc6d642df85be 0x1b435381410cda)) (q (w 0x15cc243846d0fd6 0x9d436f846f0a9e 0x373c3f542df85be 0x11bc16f8177032e) (w 0x38216fc3b9104a 0x1632074c97501d2 0x209441683b50ade 0x1aac6a885e508df))) (q (q (w 0x290641383b90dbe 0x290e04c854d1051 0x37642224a419482 0xb7c36f8e171bae) (w 0x293604c88291497 0x3644527c5ff1059 0x1aac2f2858d05be 0x294626086650dbe)) (q (w 0x1aaa16fc2df06f1 0xb7e36f82df149e 0x2942237c58308dd 0x244c16f846f0b16) (w 0xb7e52688270772 0x9d47ae8953137d 0x11be16f847f032a 0xf1a214c4710851))))) (q (q (q (q (w 0x3ac42798dd9096e 0x19b433b83251c2e 0xb7c36f88270d4e 0xdc40db82f2878f) (w 0xa4c1da8814896f 0x203440c87e9083a 0x63c30d4215842a 0x3c0c40a429385be)) (q (w 0xb7e26086650b1a 0x179416f83b51059 0x1a6c23784450bfe 0x207436f86ab0d4e) (w 0x119216fc3c70526 0x121c23682151b5a 0xee4237818f0ae6 0x1b7c35386770cda))) (q (q (w 0x153c149881d078e 0xe94401418f85be 0x63c1218177032e 0xee423782df0a9e) (w 0x9d41dc88250526 0xdac26d418f878e 0x2f1c37881ee832f 0x6c45e987e483df)) (q (w 0x856166894f0f4a 0x238a121c4f905b9 0x1984260429389ca 0x45437242dd9096) (w 0xe415142df8222 0x1cd416f8a150282 0x38a01cce3d0e56 0xb0401c40e387fe)))) (q (q (q (w 0xa8e6e881ee8073 0xe960c7802710c9 0xee6092800300ed 0x582111c2231039) (w 0x20ac0ca84fb12ae 0xf1e4148f5d0202 0x3d740ca89a7001d 0x20a41e3882b09f6)) (q (w 0xe9e1d384ac878f 0x115622b84550859 0x2072232c67d05d9 0x3f464c43b38766) (w 0xf1c415819509f6 0x17b20cac8291eba 0x344c00743c781fa 0x3c416882ee88db))) (q (q (w 0x121e096892688df 0x1aa40ba85ff0155 0x270c4e481c1037e 0x1c647ae80fd030e) (w 0x6fe36e83aa8157 0x3d740e0c0f11425 0xe8457b82328757 0x2c444ab81bd0052)) (q (w 0x270c4b782cf001e 0x2ac0c880fd0876 0xa61d588291eba 0x1a841a8848702ad) (w 0xe844948211059e 0xf1c25b81b106fa 0x2ae7ae80fd030e 0x20a20dec9171875))))))) (q (q (q (q (q (q (w 0x33d2055c0290156 0x51c33686770d36 0x3d744e086a7029e 0x20a47ae86dd037e) (w 0x2ae05581950ab6 0x61c7ae80fd1181 0x26ba014c0290156 0x2a841d140ab825e)) (q (w 0x209a0a7c37d0466 0xa47ae801b06e6 0x32643ee81608053 0x1fe03f881c82c3) (w 0x31406784730171 0x2140c8822d055a 0x21a45c788608173 0x64610f881c818b))) (q (q (w 0xbc20cac98d1039 0xce46034211820e 0xb8c3338eba843f 0x1112156cce716d2) (w 0x3745de435192aa 0x37620084ab1a06 0x51408881151c81 0xa143a5437d827e)) (q (w 0x3af41c9839706c2 0x1b1c78d436184f6 0xe261c486468743 0x82a1d5c60b07ea) (w 0xf1e0d089c51f32 0x2622239c31b12a1 0x362c4154487863a 0x12b225bc12f095b)))) (q (q (q (w 0x362441544db91fe 0x136e4da84da89cb 0xd7412683f51f2d 0x1c9445f89610392) (w 0x46c099868d105e 0xdcc4a7800f03c2 0x936166894512a2 0x1fe22f6c4db1066)) (q (w 0x204a30dc7e902fa 0x12b2332c17902fe 0x20322f6c9b50bda 0x26d4401466d9492) (w 0x111402789b88d43 0x125427c8cdf0fc6 0x8245188059104a 0x2f4c1ae83170392))) (q (q (w 0x1a9e34682911e16 0x1b6c2a5854f089d 0x85a372c701089f 0x2b5418b47018d36) (w 0x262c0b483490c72 0xb340ba817101ea 0x2314349891c81eb 0xfc38987cb0d76)) (q (w 0x20940388a310282 0x29c222845f19be 0x1a9c1c5870101ea 0x1b944188bd30522) (w 0x20a4346824f104e 0xe6c41982f90142 0x20746c584ad0d42 0x136c4da85ed0636))))) (q (q (q (q (w 0x136e1c382cd02ee 0x93418d8b531039 0x20cc26d8cdf104a 0x3322f6c18d11fe) (w 0x12c02b831b1472 0x15ac126800f00a2 0x12c43f1816709e2 0xb342a589751bae)) (q (w 0x23fc419868d070e 0x1460c680a117a6 0x3d44c5831b1285 0x14422280a702ea) (w 0x6340508bd30bda 0x1a3431e8387059a 0x11cc4a2800e80a3 0xb3402bc31b1286))) (q (q (w 0x8241ae89dc8143 0x207403583950286 0x1443f582950142 0x14634684db059a) (w 0x26f2050c0f7104d 0x1dc440e847317a6 0xd741fa40f589a2 0x2f4c39288bf0392)) (q (w 0x1a3410a84731066 0xd745e988be82cf 0x20741488ec90f4a 0xb3407a882f02ce) (w 0x285c59a40f58d1a 0xce4102823d0756 0x354a0b3c2911d92 0xd740b381c913d2)))) (q (q (q (w 0x1dc44178b411d92 0x3d418d881d0522 0xbd426880511056 0x14637384db059a) (w 0x163a07ac10b1049 0x2ef42174167893a 0x1304740845d075a 0x125c2ea80d7104e)) (q (w 0x209459887eb0216 0x16402e806500d6 0x17d40a2813f16a6 0x17617c8829015e) (w 0x20a43728b870fd5 0x207402e882b05f2 0x14441884db05ea 0xb3417c882900ae))) (q (q (w 0x374758888480a3 0x12ac67c84e7001e 0x17636d895880af 0x1ae43280990a05) (w 0x119c14183b505d1 0x288c1a98f4718a2 0x158c13382e704ee 0x25020c6c01b02fa)) (q (w 0x14ac20a8d63068a 0xa3432082570a52 0x26b435442058c92 0x9365178712842b) (w 0xf72146c68d1a7d 0x176c40e43ab9022 0x11ce014880287bb 0x32a22b5c6650c35)))))) (q (q (q (q (q (w 0x13f41fc458f830a 0xc2e2ab830a87f3 0x1b22042c0850fe1 0xc7437b45db8d32) (w 0x186e27e87e08bdb 0x10d2280c5011211 0x2405c443587a2 0xe7607b839c8173)) (q (w 0x94a134c6d304d1 0x9042f8425384ae 0x137e2bd84de84af 0x2072153c2a71039) (w 0xaac40e42a98552 0x6ce0d9881c8557 0x20720d8c1b11039 0xac440e429d853a))) (q (q (w 0xace159881c8563 0x20722ebc5d71039 0x176440e45cd8b9a 0x17462e8881c8bb3) (w 0x20722e9c5d31039 0xdc440e431f863e 0xad615a881c86e3 0x2072150c2a11039)) (q (w 0x24440e429f853e 0x25604a881c8123 0x207204bc0971039 0x21c40e408b8116) (w 0x1ee03d881c810f 0x2072041c0831039 0xc8c40e41b7836e 0xc6e18d881c8647)))) (q (q (q (w 0x20720f1c1e31039 0x79c40e41e583ca 0x7b60f6881c83cf 0x20720f5c1eb1039) (w 0x6ec40e41b5836a 0x23e047881c8377 0x2072109c2131039 0x7a440e420d841a)) (q (w 0xca6194881c83d3 0x207210dc21b1039 0x88440e42198432 0x87610e881c8443) (w 0x7da0fac1fb03e9 0x7ec0e241f783f6 0x70e0fd81c2838b 0xae2199c1fb0665))) (q (q (w 0x7ec2f042b983f6 0x177e0fd85de8bc3 0xcd204dc1fb0135 0x7ec198433583f6) (w 0x7ee0fd832c8663 0x70a196c3b30b3d 0x70e2cf859b0496 0x170a2f8c2b30441)) (q (w 0x25c218463983d6 0x24ac4c7466589fa 0x1a2c31c46a18566 0x45e08b81ee8c73) (w 0xb8a05fcb9f017d 0x872353c141002a 0x1b2615a81eb0ba2 0x8e0118213060d))))) (q (q (q (q (w 0x84e191808b060d 0x3a183c31f0be1 0x124c4f245f18376 0x15ae2b581448da7) (w 0x6446b981b31479 0x2fcc32946f7863e 0x1a341918e848e03 0x1cd616f82588e33)) (q (w 0xe8a3b8c1eb0431 0x14fc6e543a386e2 0x8ca3eec5650ac6 0xb82150c2ab0542) (w 0x31442318647071e 0x1ba43c182c507ee 0xec03986fb0df2 0xc0d642ab883a))) (q (q (w 0x1bcc37781210e56 0xb8c55d835306aa 0xbfc18081d905c2 0x7a464941d98582) (w 0x7ac18f8a8a85ff 0x1be618f830e8603 0xc7c20680550ee9 0x190202ac639147a)) (q (w 0x114065440d8c1a 0x2644074045819e 0x134400985e28197 0x29dc0958ea8819f) (w 0x4bc19081871906 0x7a4099830c8257 0x1dd61aa8f108df7 0x3aa23f0c09102bd)))) (q (q (q (w 0x4bc0af815b1ab6 0x11c432d819c8fd3 0x2f3c2e5857f0c6a 0x5020cec3ff0d12) (w 0x319a01dc03b0082 0x7da31accd51236 0xb5446989490702 0x25c040800f1a26)) (q (w 0xe06097815d011a 0xc2e1858c6706a1 0x18243338be51739 0xd460e88eab16ee) (w 0x100e20181ed0b81 0x2412081c08b0205 0x1bda32dc5d307fe 0xa740e3823305a6))) (q (q (w 0x7ac1108191054e 0x7ac4b946f78ba6 0x1fc6191812f0192 0x1c6411082d30541) (w 0x245c17f48118646 0x25ec57d8f2485ff 0x22fe689819c903b 0x1b660e88ecf0db1)) (q (w 0xbca207c475081d 0x32aa23ac101036e 0x84a025c0470096 0x9ac0fb48c183d6) (w 0xb5409888d30622 0x57c03f8ca483ef 0x7e40c8490582b6 0x39c11041f98446)))))))) (q (q (q (q (q (q (q (w 0x8ca073c30d0626 0xdfc169830d03c6 0xecc4cf41e38fca 0x28e05180b89213) (w 0x3baa05cc01d1225 0x246e1428bfb1966 0x249e0f585cd0f45 0x1602073c0e70321)) (q (w 0x10846ff49299aae 0x6c41114421923e 0x1260f280490466 0x3942284c5090889) (w 0x84c0078a47081e 0x55603f808b02aa 0x84e2e881e705ed 0x3a2217bc1d113f5))) (q (q (w 0x153c574440f851e 0x106413680b49287 0x11f427d8499080e 0x21aa05ac54f080a) (w 0x9c430426d804e 0x218a20cc18f080f 0x11f6439818f004e 0x126649e896b0549)) (q (w 0x6e24a4cc7f19f9 0x34f2017c5f5005e 0x6e634285510b2e 0x86a4a8c9810991) (w 0xaa405240498092 0x18045fe40a5836a 0x2084191812f03c6 0xecc4e145dd8bba)))) (q (q (q (w 0x2a124aac32912a7 0x19bc38c86bf0392 0x1a1433e867b0af2 0x167235fc12f0646) (w 0x37b20dac601036a 0x3a4abc2d50966 0x88a03fc07f0116 0x1fc35482470496)) (q (w 0x4bc0f1869912ae 0x208435f85dd0646 0x253a111c1e1105e 0x3c44c4424b8362) (w 0x1afe0db82ee8bbb 0x255e0f4807b0431 0x6324b0c6f1193d 0x2db44188563198a))) (q (q (w 0x362c4138803104a 0x636111882b1046 0x1c92111c5411891 0x25ae18d81e90266) (w 0xbb2125c31b0495 0xc3c0f487a5126e 0xb3412581e306fe 0x2084343818d0636)) (q (w 0xd4c464418d91f6 0x1034512857b0a16 0x144c1938be10c1a 0x317c5b685630aca) (w 0x20bc41881e38582 0x7642d689fe85db 0xe3c1c58647136e 0xc3e46482c118be))))) (q (q (q (q (w 0xbb44188825105e 0x15c41d542ed89a2 0x317c0ec83b5103e 0x4ec17643278582) (w 0x8e44dd42ed904e 0x63417688228757 0x244c00a841c85db 0xbb441545718172)) (q (w 0x220c18781e285db 0x4ec00d889f1142 0x27641cb41e38a0a 0xa5477b8f8706b2) (w 0xfbc62f83eb02fe 0x220444a8897111e 0x1414160813b03c6 0x6360c682ed1056))) (q (q (w 0x19040f1c5e509b1 0x144c511846705db 0xc3e5b685630aca 0x11d400743598036) (w 0x1fac07e894512de 0x36a41ac81770652 0x20a441886990d5a 0x208c0c688270036)) (q (w 0xd542a9418d9056 0x5f41a288f7027e 0x22244068c5f1192 0x2d644b043eb8582) (w 0x38f439a872a8c1b 0x12b435683588d0f 0x23ba49bc831031a 0x1134285894108c2)))) (q (q (q (w 0x1b3c30486411e2a 0x14d41ae835f06c6 0x150451148ef8a26 0x13a42f283e1081a) (w 0x134409f810f0d52 0x158c28985350d5a 0x88a4b0c69902fa 0x258444783e907de)) (q (w 0x2bd40be85630a26 0x22044078895112e 0x208c0c6850f126e 0x24a4340418d9056) (w 0x11142aa84b10706 0x1a6431486d1188e 0x58c0c642238d0a 0xfa61338552831b))) (q (q (w 0xfbe0be84db1011 0x3d422a9c3ad0985 0x23fc0c645158a2a 0x24a61918ea4831b) (w 0x2ca115c22b06dd 0x2ce02280cd014e 0x1d12066c29f0465 0xdbe1b1838b0b56)) (q (w 0x86a2d5c6d711f5 0x23c40c646d78392 0x23241608686831b 0x61c4ca46879226) (w 0x3ec17f800e91f7 0xc8c1c082ff81de 0xe06410818d09fa 0x155c222845509b1)))))) (q (q (q (q (q (w 0x3ec48f891709d2 0x13f40a3893781de 0x17dc4778562828f 0x57408788e10bef) (w 0x13f43428699028e 0x20c4390818502ee 0x24da0a3c823105e 0x17da0a4c4fd0292)) (q (w 0x281c27285f78d32 0xb6c087898511c2 0x51c17a84d10292 0x6343428381012e) (w 0x350a0a4c8231062 0x20c40bb8d0f0bee 0xf2c79d803289cb 0x2ef4259800f0152))) (q (q (w 0x14d427484eb0802 0x53448f84e512ce 0x1a140a4814b030a 0x25c1c0814709fa) (w 0x58c415882f031a 0x350c4228c9e8067 0xb842948ed30712 0xdc59882c50b42)) (q (w 0x5141338b6d12f2 0x200c4188345027e 0x134420884ad105e 0x20ac019818d1046) (w 0x15542fe82fa8153 0x1b4431484450d56 0x2f320a3c82111be 0x51c05441499f3e)))) (q (q (q (w 0x14ac00e81488153 0x2f720a4c4bf0982 0x15ec4268be11b96 0x22ca0a5c2c1179a) (w 0x99c3a2814b1d1a 0x444589872b0dea 0x51409f82df006e 0x200c0be88f7068a)) (q (w 0x4fa0a5c82302c6 0x52c415414d922a 0x63429d80330152 0x292019c275104e) (w 0xcc41340a58c02 0x9bc28f8b9c8067 0x1174052823304d6 0x1a642ec83b3043a))) (q (q (w 0xfcc6bf40a9812a 0x2f4a0a5c57b09be 0xc6c12587e50f4a 0x92e0198821059a) (w 0x186a070c38301c1 0x1a646d483291a1e 0xdf2135c033031a 0xdf2137c965077e)) (q (w 0x2a217dc145002a 0x59a052c0a5019a 0x37fc26084450aae 0xdf4200810f002e) (w 0x27b44c58145027e 0x20b41d9845d014a 0x10443f584ad1006 0x5e34c8da90d0a))))) (q (q (q (q (w 0x12b440182fb04dd 0x9ac0c68411002e 0x92c01986991b52 0x88c4184017905e) (w 0x37ea00bc033002e 0x5c41140338776 0x5e41388ff04ea 0x61c47d89831209)) (q (w 0x29627e892b012e 0x5a054c2b10e21 0x81406d401791e2 0x27ac40f841d146a) (w 0x217c436886710d2 0x146451140cd90c2 0x20b42b183b51e42 0x27fa06dcb6d104a))) (q (q (w 0x15c40b3c3b50556 0x208c0bf8825105a 0x1ab40c6c83101b6 0x20ac2e684d10b4a) (w 0x872066c5cd019a 0x24450f8199009e 0xd6410b8d891356 0x13e41186ad0d32)) (q (w 0x36242f2829f1839 0x9e40da83590c92 0x1354356804f1046 0x5c06688210afe) (w 0x1ab40c688311006 0x5c41084d10b4a 0x12b406d404f9056 0x208a066c13b1046)))) (q (q (q (w 0x36e09d88f7095a 0x160c26886ad0199 0x5c2d280db0072 0x9d402788211056) (w 0xc8c46080e6809f 0x15fc07581eb025e 0x1a0c40180cd8b9a 0x209440f816681b7)) (q (w 0xd744188d43105a 0x13440978323061a 0x7ac2d280db1006 0x12d206dc82b002e) (w 0x25cc33e88791d5a 0x4bc38c80cd061a 0x36c438880b1216 0x13c0f582f50d06))) (q (q (w 0x19fc14940db802e 0x15fc0da837f107e 0x7ac2e687a31e7a 0x20b20b3c01701cf) (w 0x2cc425188251cbe 0xdc4bc82f509a2 0x59c0be8145027e 0x1e9c41d841c831b)) (q (w 0x130c25184a10a5e 0x15bc1da8e5f0066 0x63444288a9114a 0x13c06d882302ce) (w 0x11b2027c8ff04ea 0xffc2e9866507a2 0x14ca06dc56703da 0x12c416b800f0376))))))) (q (q (q (q (q (q (w 0x26c40da84450466 0x79c0f6857f0ba6 0x13f418541678ace 0x6361ff85d3012e) (w 0x2542b541b59006 0x5343a241bb80b2 0x26dc1b1838b03cf 0x6640dd81910392)) (q (w 0x20844648913047a 0xcbc0da85d3068a 0x41418b4191831a 0x12b440189e90d06) (w 0x6440f586390cfa 0x208c0c683ff0ba6 0x41613a8017009e 0x1b0c2598053001d))) (q (q (w 0x29141ff80e3154e 0x13c2e9882909f2 0x13e082801b002e 0x13a029cc470a11) (w 0xdd40a7404f82c6 0x19e416986830daa 0x2432071c31f0602 0x23c402741058ae2)) (q (w 0x834347800e809f 0x11d423282cf0362 0x3f421d89451386 0x18c473e414f8652) (w 0xb3c0d8800f0466 0x25144e1847508ca 0xca434180fd0876 0x15fc66c8166831b)))) (q (q (q (w 0xbb20b3c5d30d06 0x174c67081918c12 0x3c45e837e836b 0x7ac469896b1ae6) (w 0x5c41082cd0636 0x1b4402941bb809e 0x314c03940538c52 0x118c2f48d2f0356)) (q (w 0x544ff8d6307ce 0x53a00ac3b5083a 0x5c0c68017009e 0x5f41ac4073809e) (w 0x18820a7c8af102a 0x19046b182831336 0x14ac26c85e50c92 0x37f400a8a3e831b))) (q (q (w 0xed457a89db0812 0xed44ff8519031a 0x13442d28015904a 0x63635685cd029e) (w 0x31442928b6d0879 0x20641da817d0a32 0x53c0c681ab9116 0x20ac41185cd0d5a)) (q (w 0x34c40058d40831b 0x26cc22283db0aaa 0x15fc1d9859f09aa 0x1ab400a400b8d06) (w 0x53c0d584d10b4a 0x2c41588230d5a 0x1cc287818d05ea 0x2e00b804f0376))))) (q (q (q (q (w 0x4d40d881ed0439 0x10844be8607048e 0x123422284d90aaa 0x25434c85d30906) (w 0xf7c0cc8210802b 0x10bc1d686ed0b22 0x6d433e8579002a 0x1cc0dd82f5012a)) (q (w 0x2c0b383ff0ba6 0x3a00ac04f002e 0x1faa027c083011e 0x1a646d4882d002a) (w 0x20c4005801702ce 0x1fcc0bd830e8107 0x21f44018879002a 0x1cc26886ad0106))) (q (q (w 0x20ac00b800b02ce 0x5631180528017 0x23c413a80170016 0xaea005c82711fe) (w 0x2c9c2a08efb0c12 0x1ce0e98522802f 0x190a041c3ed1ee5 0x1824323408f83c6)) (q (w 0x59e3e0882c829f 0x1d0a0c6cee109e1 0x61462241ab83c6 0x2c1c381aa830b) (w 0x12b42b141ab9b2a 0x9220ddc535036b 0x78e5188eff0222 0x6ae47f81ab1061)))) (q (q (q (w 0x8162bf85cb1361 0xe541ae814f1739 0xa4411414f8522 0x41c56282f0841b) (w 0x8464e9882c820f 0x34ca10bc96d1185 0x88e038841b08c6 0x20a2122c2450411)) (q (w 0x51e00d81ab028e 0x27da123cd57015d 0x311c18a4249825e 0x92e3688bcb0c52) (w 0x20ba135c35d09ad 0x92c0d5426f9d0e 0xa7e1bf88208527 0x2a155c0611935))) (q (q (w 0x2cec3428bc304de 0x9be0d5863d0d5a 0x21ec42c860905ed 0x6ac005824708e6) (w 0x6c0d5826f002a 0x91c3628052848f 0x6c41482930356 0x111436280e0848f)) (q (w 0x18a41258c4700a6 0x355c0d540538da2 0x1bc40888cce81c3 0x14c602800a84df) (w 0x6ac34280e10b02 0x2e0a38275070e 0x51c123835d0495 0x6c0d5800b1052)))))) (w 0xb9056 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,1148544363850793045),(9,127003794268213),(10,140203907670231),(11,40878446518034855551489566645005393952),(13,712789),(17,64986515060305552884154408),(19,15101075639),(20,12953264180),(22,98417364869254),(23,72846562322417915956723764),(25,508962289807433805),(28,30831297996714905113403396),(29,4764934151),(34,7674638256168252833927),(36,574460400068223070638363279400),(37,9076770979996406718599),(38,106115153920072),(39,110510717607976),(40,100609676443673),(42,38552297673994586739378987887391768616),(43,609133602681357538039763304520),(46,16175079629),(53,14362787894),(57,463910897015136263),(58,628947897750361596845895303334),(61,79723788034088),(63,84122438541352),(65,56629748113415),(66,882795697186939013),(67,79723788017704),(68,110510717673609),(69,84121834528808),(71,8855446067257816236080),(72,84122371432488),(74,110510650499112),(75,110511187370024),(76,1744983),(77,7379346223155702169641),(80,123709488177236),(81,869289846107152517),(82,968384433756512296),(84,869299194036363304),(85,9076766458802043297844),(86,55530236583941),(87,8412152194057900466201),(89,65894131807253458274287751),(90,633898146676437116465285030041),(91,15302574180),(92,37936842579973),(95,314473646348316744244521140240),(98,7859132714651801419830),(100,8523364151435908800665),(101,83568722870296),(102,74357461333504272507281448),(103,83569729527861),(109,8523427204579470811176),(110,8191327264458348765383),(111,7969898751338826875013),(113,1148544911525994536),(115,9408879935014305194024),(116,74357276848051338073260085),(117,8560329705974398378119),(118,968374535534575763),(120,84122639949876),(122,132506520821832),(123,123709488275657),(124,117107988783156),(126,10268876852),(128,84122639835188),(129,65289853400911829846237224),(130,2292164847045578564009982406311942),(131,97867273379892),(133,132506520821961),(134,117107988668468),(137,454903699236659205),(139,314463066513378650913555816466),(140,3173213809135472132100),(141,8523364137141049639047),(142,9076811516241478590662),(143,14905541230836763238432),(147,4685968447310448222249),(149,972895729965523097),(155,14905424110857367175174),(156,436884902009708561),(164,16617317551517594937769367498180067365),(165,443777057683087131073410541561476171431961),(166,1787959292192882713),(167,631424986090592559295667445792),(169,4990042282926429514364092131991689),(170,569517405213601089508321861672),(176,65288783404191010264350866),(177,2089201),(179,1026867449184034857),(181,51682885181459),(182,74357129229057803178680328),(185,9076883578784258318534),(194,112710210715793),(197,117110941556869),(198,74357129229051202888237141),(199,15101075511),(200,1080995317242396785),(202,72845197092194933309243432),(203,572024226576769071),(206,628946084029577262529404018834),(209,436889300391763993),(211,1085493419445919908),(213,17114726612),(215,55617339886213690410459230),(216,95118829191208),(217,95118829854760),(218,1008889885925032001),(219,90718635196456),(220,631418941572179510276503748808),(221,1008928922278830145),(222,4706083593995028985776418560475268),(223,1085473625417711668),(224,101165338615860),(225,70126147164355527891656745),(226,1026915284114505769),(227,1026915284114505781),(234,571987392802971655),(236,17115838899636491119977047892611629080),(239,3578961118363446878225),(240,1753300),(241,180756777189407977340477317124),(242,96218475716648),(243,17531453764976303055044633),(244,100616522227752),(245,127005875298344),(246,127004801294376),(247,314456416978594864540265103366),(248,74357129229024811320778825),(250,819750800901324841),(251,609136020495963651069638131753),(252,574473698252265853157117050920),(253,864792845494951977),(258,127008962617545),(262,10268180532),(263,50583239622709),(264,508961738373537809),(265,9076883578784056729640),(266,129757741613220),(267,574473397053909693417846382644),(268,6789194543930004275240),(269,8560118009300832780328),(270,8560081975006121230376),(271,69826370838587),(272,8560118009300832550952),(273,4169319985165457760281),(277,38083524784860919811653676),(285,34156212976071755363057680),(287,4685981958108189401125),(289,1013431976379097233),(290,26391030841349),(292,9076766462650870865972),(294,27808430148949908912529461),(295,123709488275508),(297,69825900978223),(299,4132561606656060268602),(300,2361457991252017717270),(301,4169459607750700597326),(305,38387453335714109019439118),(306,15435874391),(307,35737685041184),(308,140203907670241),(309,140202833797183),(310,1035951622306185270),(311,122407318197095717618630660),(312,118211795779636),(313,1148541614467752086),(314,1753173),(315,314470925711986937148620578848),(317,571992889958408224),(318,6382978816356022435886),(323,191321466445903),(325,292766964148019217),(326,7932924208294592167999),(334,106114751782952),(335,140200551743542),(336,132503634845736),(337,2576121054958855040454845513539602),(338,8412616117599836217398),(339,106114751766568),(340,97318390079528),(341,222854899623056136559195734025),(342,3726530566804478533678),(343,118761551634566),(345,132504104607784),(346,132503030603816),(347,68916594038346598693904425),(348,8855301943827497320489),(350,9372026958920956649616),(357,609133602644441454920742412296),(358,12282388532),(359,12550823988),(360,12013690932),(364,837769598262722613),(365,4361215774716056541024262223462453),(366,4685968437415044980791),(367,1751930493294796804),(371,3173168776439746789401),(372,34156213138211238358401068),(373,101167016476724),(375,828760198978109492),(376,97867541938228),(377,101166076821556),(380,87),(383,534855084150508445652820860968),(384,9408879915220948369448),(385,38385424153325907137044505),(387,72846340790326953545629736),(390,855785096552431766),(396,69823436044574058253271172),(397,101717106917416),(398,101717107744820),(399,106115288719400),(401,101717107744808),(402,1753172),(403,140210626096566909996003918473421469712390),(404,101715093651496),(405,1044961022799651021),(406,8560320698773867495464),(407,864792845495762997),(408,833265996822650921),(409,864792845495762985),(410,864792843481686057),(415,69820151992624458739548185),(416,17593863954439),(418,4362559541),(419,571990141984759834),(421,10268844165),(422,968391031027605556),(423,1416249785051858071799064795492179242675150872),(424,631424986090592553798444965929),(429,9445746393866841956377),(432,15090008645184774283296),(439,180758893104798762613562769433),(440,106115287646248),(441,14295695412),(444,123708884222145),(447,140200551833772),(450,9445746395516646293705),(456,508967235394977837),(460,70126220505421030774784055),(461,79169199546393),(462,72846340934459736156848304),(463,110621398517234025747955790),(464,572024230469435439),(465,9445602264932789157928),(466,123709421002838),(467,8449577165794013380660),(468,10773348932546904498180),(469,7583801389),(472,572019281995767849),(473,125905154768936),(476,46196027622608640038666204618059489286),(478,14499523692989178331142),(482,9076811512392852299977),(483,727939574434689301094127222825),(484,7895855035226115022873),(487,8523364153085176357047),(489,8892371100951109099721),(491,132506520723649),(492,16174817454),(494,132506789158952),(497,138847336004556071919163742092154506379268),(500,140207136325408345824607949597817002188804),(501,569512869970502745070672207925),(503,5608247083309310836769),(504,572017632728301606),(506,572019281995743270),(508,7933032307332046069895),(509,9076883578784056991945),(510,7969925795479465107591),(513,8781695141206379520040),(515,1013419880273739830),(518,62129655570511),(519,3800322043399268081672),(523,109406306467848),(524,123708481478728),(527,1112515566226948150),(529,609136927743874817037295599753),(530,1080994217998942356),(531,454914145603985449),(532,9076843046387410673871),(533,106115288719412),(538,72846230222470646263251077),(541,101167016386612),(542,224306412503116),(544,139653010940109),(551,132506252468439),(553,140744267046985),(554,8744729581171271843976),(556,116561655931021),(564,8449622215536330580174),(565,247615816287225004888133304360),(566,8523364146484884848772),(567,828752501658509364),(569,12952436760),(570,828746453001601064),(573,9445746393866841956545),(574,123709285892160),(575,123709488111769),(578,302088200883787143912926838834),(579,100615582810164),(580,123709689569481),(581,8302003219252859027591),(583,31133566336094562836340740),(584,123709689569425),(588,9445818443212864004150),(591,17181843630),(594,1153045214095024288),(595,1130522268155822230),(596,14351972260597132320786),(598,123155503390753),(599,132504104714400),(603,8265109719557211693089),(610,8993669139),(613,8449577176790337634356),(614,8523427196324475748404),(615,628947897159993720095716720790),(617,572019281593229374),(620,131957234860224),(621,100609676443681),(622,9261238420729274294334),(623,463926289104052231),(624,4706091023448653364388929567383605),(625,116560447070262),(628,999917878962077846),(631,1013428127551529110),(639,8449622217735219519648),(640,1013428127953789062),(641,117661972742198),(642,117661972824128),(643,7121271962751837519935),(645,4021840609816753848364),(646,15034138720),(650,53882311630898),(651,119860794826897),(655,140202699579596),(657,328789163828887559),(658,1842012383460196377),(659,35738289020960),(662,191321466445908),(667,132506655170724),(672,51132458672198),(673,3542202753600629358668),(675,572017630178107414),(676,69521167687169556727668870),(678,132506252402901),(681,13221199957),(691,1040457422434017446),(692,137454054793377),(694,21460573363691889757585447),(695,55531981676597),(696,40135865835525),(698,1148543813490958529),(699,1153045214162190481),(702,213861857525859),(706,572019281996005446),(711,828746454143213701),(714,88859811120687052333850660),(715,9408852906269715611783),(716,15100993600),(720,6174711827),(721,240188478282967621948766896172),(725,17114734817),(731,3542202751401538994252),(733,8302007728900203085969),(736,1071984270166769830),(738,3136297815087563980804),(742,128108608659496),(744,132506789404712),(745,128108608430120),(747,132506789388328),(748,128108474212392),(749,1148543813960786113),(750,828762947018973236),(751,1080992019110461481),(752,1080992019110232105),(753,15436791910),(757,69826370822199),(758,9076694401206528942132),(759,4132561619849797025836),(760,1031415034176127016),(764,1013432526134952140),(769,174278633439308),(774,2292073236158125441925010654543876),(775,27204004132632391682940934),(782,65289853400928322722005124),(783,98531513046213137300832328),(789,4685981958108659130390),(794,9408825884671951413449),(795,77380661375804228358561998),(796,8560329705973257527336),(802,4685981937217938071569),(805,237713202851810145944050450476),(806,16779190511),(807,572019282331312175),(809,21442154643463),(811,4685981958109330333737),(812,572019281391788079),(813,571993588077164205907767263272),(822,7379382232158222712856),(823,1022421581367271574),(824,140744267153476),(825,2576145825246096493595024995975200),(835,30225506921334283438333956),(840,8255217732),(843,69218419628781467808890904),(846,69826572435503),(847,15100018742),(848,1153054008711258152),(849,269901155030468521481835290665),(850,1753301),(851,238718269719232517),(863,6789203541231573303336),(864,70126220901798828529885329),(867,69825431330863),(868,72846303851792363083071528),(869,4169401045560502591513),(870,27203708975713964955967520),(873,72846340961486832418758792),(875,8560118009300697546791),(876,534855081420025466296696496169),(882,132506252402833),(883,214),(884,216055242866692),(885,218254266122244),(887,213858904293420),(888,222652312633348),(889,3318039),(890,224851335888900),(891,4685801179857093708947682840977448),(892,74356059205296692592427048),(893,7932955736791659372584),(894,3252489),(895,3318025),(896,463926289573814279),(897,110621398472192531379150926),(898,3219725),(899,3318029),(900,463926291318824992),(901,9076829532289255514262),(903,3252503),(905,414377900197355526),(906,3350807),(907,61028197539848),(908,7932924208294592192552),(909,3318043),(910,3350811),(913,1933539),(914,7932928714642998607924),(915,3318049),(916,55529699713069),(918,3219749),(919,3252517),(921,3350821),(922,963136695627890190400658546692),(924,3252519),(925,3285287),(927,3350823),(928,216057927548972),(929,62129655259177),(930,217707194990636),(931,3579087231249721950240),(932,222105241501740),(933,224854020571180),(937,3285297),(939,3350833),(940,213861052039244),(941,216060075294796),(942,220458121805900),(944,432396697558696005),(945,1076479072627450006),(946,3800358072196287201305),(948,3350845),(949,15101075510),(951,609133602644441454921346449433),(952,69822255308819459793289256),(953,3350847),(954,508942496181952557),(955,9445818456958974992544),(956,118211795820692),(957,3252549),(958,59927746158624),(959,3318085),(961,3187015),(963,3252551),(964,3285319),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14757800630218742456338),(971,15052948535398095282194),(972,218259904036963),(973,224307217989731),(974,216060880781411),(975,328793011515498503),(976,15053052120388145291312),(978,101167016222772),(981,3318109),(983,1040449725718405270),(987,3318111),(988,120411020501145),(990,270246217769164845),(991,3219821),(992,454910296507981865),(993,59380406329385),(994,70126220870269782511984775),(996,2213848004917117108228),(997,508959540827103280),(998,3285357),(999,141303418191936),(1000,4685936901221664596009),(1002,38083524775852071021019158),(1003,2213848004917117394950),(1006,1837538473465782304),(1007,1153054011261640871),(1008,65288783381669163635449896),(1009,9076811514592278274198),(1011,117108257235078),(1012,65289927187904618030112900),(1014,38387158345440414719606809),(1015,887265758219247657),(1016,8523364146486898270248),(1026,3557171245),(1027,2068956826090948387987620001529860),(1032,596757224566015142690160705576),(1038,65289927034751441219412030),(1039,55531041890309),(1050,38387453493360987906490416),(1051,1153054008711512209),(1052,572019281996062765),(1053,1787969185918369801),(1054,8523395679932774555780),(1055,77077544414123640489361580),(1056,40135865606151),(1057,8892402627247341117606),(1059,9076798001594171441305),(1060,8191327264458147291289),(1061,572024230267854903),(1062,463924641380319239),(1063,382848304423444505),(1064,8892375605649576976585),(1065,972894631594893445),(1066,436884902144081945),(1067,110511187443849),(1069,553996086185402441),(1070,4685918904416951935044),(1116,12027736550504854528068),(1117,85232591066091683374612499),(1119,628946084029577262529404018841),(1120,69823399006939383589814312),(1121,70126147164364328548991125),(1122,69825297276990),(1123,69825498677327),(1124,4026982453),(1125,8523368657784918974599),(1126,1148536116775346377),(1127,40136738021381),(1128,314455812589526081664652034054),(1129,968375087236694163),(1130,8523395679932775022742),(1131,572024230469492798),(1132,14295408774),(1133,572017629976780822),(1134,436889297707253777),(1136,34088551882774),(1137,9408695262138332397718),(1138,4685909879623900274705),(1139,314466089934835922396606816260),(1140,90715414102069),(1141,9261094287949012394078),(1142,88859811125186252303917062),(1143,42374213577145761649683217664233168951),(1144,2089153),(1145,69827176570927),(1146,77077802650515278864507046),(1147,247727118711201797),(1148,508963389318815791),(1149,7969862735735947329669),(1150,495452590437032015),(1151,2089185),(1152,609136323133165821067375706160),(1153,977365238222078024),(1154,7969822190145161576488),(1155,4685981953711283765280),(1156,8449437548705657290792),(1159,4685936895723972141081),(1160,572013781216280623),(1161,3691421732),(1163,968384434159108228),(1164,16107044951),(1165,14905261975772955222054),(1166,432395047955742798),(1168,8449622213886123122823),(1169,572024229194113079),(1170,10805780544),(1171,1040457421293019176),(1172,65289927183388373549121576),(1173,106115288473640),(1174,139652204838999),(1175,139652339761278),(1176,30239925592079),(1177,8707908163813706997813),(1178,74357239914028594380767382),(1180,30528513243084474560856068),(1181,8302003219252859297939),(1182,17181843685),(1183,16174817453),(1184,3320765255823988736044),(1185,9445818456959042117839),(1186,12349235252),(1187,123709488275604),(1188,1153054011329126564),(1189,15101075640),(1190,8523364153085175996551),(1191,101167352021044),(1192,972894631594344500),(1193,1031425480005681192),(1194,125904349462568),(1195,55617340003327623834951720),(1196,17181843661),(1197,972894631259349139),(1198,571992890495336480),(1199,100617327526020),(1201,74356059178275094828253334),(1204,10805780576),(1205,968374534258720808),(1208,8523265057949247438998),(1211,9076626847212990808115),(1212,46732801024005),(1213,572019281996005438),(1214,137453853434003),(1215,106115154214964),(1216,117107988676660),(1218,84122774044758),(1219,118211795820596),(1220,101167351889972),(1221,10000318516),(1224,968358592548855860),(1225,571992890495352870),(1227,1031425481684066356),(1228,8744797148360962924743),(1230,33854018585810625662386222),(1232,38387195238940657437827113),(1233,1153061708850118878),(1234,1153053461304311956),(1236,135802035404852),(1237,32989040255012),(1241,1044961022799618212),(1242,12282175540),(1243,34088551882790),(1249,101166076862516),(1251,549493036313665555),(1253,46733271146501),(1254,571992890495377446),(1255,30239321432071),(1256,1787959290313637892),(1257,1031386441974095889),(1258,8412616123095850721344),(1259,609138438938087781391258689544),(1263,50583239565348),(1264,1148548762367148222),(1265,328801260268757017),(1266,70126220946838673564442760),(1267,38085258954455229361668140),(1268,10133700633),(1271,9408839394920943370390),(1272,7583670309),(1273,4685981958111478079526),(1274,40136872370201),(1276,8254881845),(1278,10804731912),(1280,586846450364727971847129333894),(1281,76775645023141755612676297),(1282,30830929201458765682516036),(1284,11879194734),(1285,69825297104947),(1286,7933005263191407755399),(1287,216195324518277127),(1288,61026586763311),(1290,30240126844950),(1291,62129319567401),(1292,3726571094801937383449),(1293,69826572509231),(1294,2576138397605417973879515526840364),(1296,999917329071923353),(1297,4649007398023202455628),(1299,311990209856341742286021501006),(1300,38084742414100367961341984),(1301,608036532934787145),(1302,999917328065290387),(1303,34088551882759),(1304,328789163828887577),(1305,50583239761993),(1307,572024230469492830),(1309,139650863194285),(1310,106115691372716),(1312,132506252222517),(1313,16175079637),(1314,1040455223679312073),(1315,972895730301067411),(1317,123709488275649),(1321,60480052568102),(1324,1144046262788087982),(1325,38387490413869084560539692),(1326,140754267545829),(1328,7969822193993922060423),(1329,67627347927110),(1331,88255274419397643854831620),(1338,105011884277854),(1341,40136738152465),(1344,869299194036486193),(1352,8855473099851636269140),(1355,4685981958111276490793),(1356,508942496181723153),(1359,13221044232),(1361,1153045214162165920),(1364,8892371100950437871782),(1373,1819489987679658030),(1375,1080943079768596521),(1376,74355727132368819156926515),(1377,17248952384),(1379,56631627399206),(1380,1933435),(1393,9445818460256972906672),(1394,348489191426497603892315798599155198771376),(1395,463926292661289037),(1398,454896551270432809),(1400,27203708975708466122588185),(1402,53332488495129),(1407,3136320334185749331972),(1409,752156666665238569),(1410,9076766467046702309459),(1411,46733808074805),(1412,1000293939306824141793743487026),(1413,53329065615377),(1417,1787959290313760772),(1419,2361467000100808409132),(1420,69825498669118),(1422,4685972948162437439538),(1425,1933491),(1427,62129789771853),(1428,1085497268072390852),(1432,3173083187703512612868),(1433,571987392802971689),(1434,4648863265240792809516),(1435,69825297129531),(1436,2097275),(1438,328785314934104086),(1440,508942496047636512),(1441,3394583758416937795588),(1442,9076798001593969074199),(1443,572010485097603104),(1444,4021840617514677665836),(1445,441397847553171506),(1446,30238717452307),(1449,40134926139417),(1450,17180794928),(1451,47832917008403),(1452,34088551653395),(1453,4501460462632102674469),(1457,105559626096665),(1460,288263915149049900),(1461,274751466596843564),(1462,53332018831392),(1464,1153045214296473760),(1465,69825498570784),(1469,508962287860973605),(1470,69826572566622),(1471,69822679752751),(1472,454910296507883545),(1474,7674750854956036792453),(1476,1148553159809441982),(1478,15905726574),(1485,441397847553171511),(1486,9408965508355497582782),(1487,69827176046639),(1492,1040453574143418569),(1493,900775456515891225),(1502,981902929958609095),(1503,9076798001594171465878),(1506,972895723387936791),(1507,22542136057861),(1508,30830781591473526803578884),(1510,88255274473445787856863236),(1511,1071983720276877513),(1512,4685936903971114770473),(1513,118209782145156),(1514,4501496501875354517541),(1515,56631425687559),(1518,3726656680789526233092),(1520,463924644199129120),(1521,18610672678221916912980718385530798089),(1524,17181614132),(1525,1157525167309062198),(1530,118211795779732),(1532,120411020501188),(1533,1819489987478298665),(1535,247720521641435143),(1536,463901001746030614),(1537,572024229395554366),(1538,125348016988201),(1539,69826370846779),(1540,124801348304932),(1543,141303418437728),(1545,9445602261634725052591),(1546,515045322516465967765447049350),(1547,7969961829224622252167),(1548,140203907596471),(1550,15839117484),(1551,74357719596934553157623974),(1555,116004651442244),(1559,1824027674583752780),(1560,1783495277937418316),(1561,70126220825214540153864254),(1562,30225285519868054475153412),(1565,574473094970082794893887996036),(1567,574473094970082798742581878982),(1569,8523395679932774531204),(1572,418884249006489676),(1573,123705863905296),(1575,40136738021393),(1576,436892599463739424),(1579,549493036985049138),(1580,1067478469435760772),(1583,463906499438460975),(1585,2089231806845254059076751080964100),(1590,53332622385169),(1600,55531511914569),(1608,1085473625417900192),(1609,65289927250955564112724121),(1611,508963389319012425),(1613,27203967239142594794635270),(1616,16779092141),(1618,10268876934),(1621,9076770979996407218326),(1625,1819489987813892140),(1628,125908511531209),(1629,454917444139032612),(1634,6376087637),(1636,118761551708293),(1639,53330676228118),(1640,549493036112338997),(1641,9445818456959444771017),(1642,118761551634565),(1648,8781695141208057897161),(1650,1085473625350545553),(1651,288263915149049893),(1654,56628540219439),(1656,972865490711134341),(1657,9076770979996205965462),(1659,436884902143926289),(1660,9076798002144061571207),(1661,1080994217999245484),(1662,1085495068914892964),(1665,118211795853513),(1668,14430150809),(1671,10805780496),(1672,8302034751047589240992),(1673,1040449724912705683),(1676,14497259667),(1677,8302007728900203028615),(1678,288265014862004261),(1679,7969714099905612644361),(1680,571992890830938160),(1684,8781695141207319584934),(1685,571992890495352854),(1686,571992890495377430),(1687,62129789476881),(1689,62129789476905),(1690,16174915777),(1704,16175112417),(1706,1085473625350602905),(1711,55529028624425),(1714,30829748465705265861550086),(1717,252558206272996199300352745478),(1722,117108257234996),(1724,1837528577726980174),(1725,38386715538020300621275180),(1727,88859848212345678522023942),(1733,83569393803297),(1734,16175169729),(1737,8302034750497363517593),(1742,140744266784809),(1743,572010484829003801),(1748,137446537306129),(1756,55528894382085),(1761,14966071328),(1762,954875284611965093),(1763,1085495068646285488),(1765,1837521980522930254),(1766,463926291520200745),(1767,40134322102289),(1769,1148553160883445982),(1771,2097371),(1776,33539064520742),(1777,40136536694801),(1784,6644531285),(1790,508962288800735305),(1795,88255274414892394825711620),(1799,139652338819167),(1801,6510305363),(1802,7583686695),(1803,123709488275652),(1804,4169459611598991245388),(1805,14757823148216879308818),(1806,84023517582450822507331602),(1807,999917878961578119),(1812,4027015221),(1816,30829305680793252013326340),(1820,9224371956382669381779),(1823,30226281806193013062418436),(1824,21762140573662811898560516),(1825,17531416839961858464342022),(1827,572017632325853246),(1828,14905261978522136944672),(1833,55528894382121),(1837,67103352950413652806238343),(1839,55531042127945),(1844,13503521126143398363185),(1847,117111478493317),(1851,9076870067985174806567),(1853,454892702644117512),(1859,463904850171043881),(1862,508942495712141344),(1863,53332488167441),(1870,10805321822),(1875,4685909891719199383577),(1876,84122639843460),(1877,495452588557656105),(1879,572008833883758630),(1880,123709488275589),(1881,35736879570961),(1883,4685936913316963606569),(1884,19647295310230786880356356),(1886,1842007985816510510),(1887,240188478282967622498522669102),(1890,3800484189480675614761),(1892,436884902143983641),(1896,328789163828871193),(1901,162179173105668),(1903,34156176249234388490338350),(1904,14160724053),(1907,17531453733450004876681220),(1908,27204004159657834113449988),(1910,572024229798355023),(1914,454917444138770437),(1915,53332622712849),(1916,436891499951816712),(1917,3726683708984293662752),(1918,69826370871355),(1919,40134926082070),(1921,40136738152473),(1923,4685896367724969664520),(1925,508942496182009897),(1930,7584202797),(1931,55530505183302),(1933,572024230469156911),(1935,30829748429675369062522886),(1937,1819524072808636460),(1938,572019281995808830),(1940,15839535297),(1942,67627347927078),(1947,2398355985748178935849),(1955,62128782958640),(1956,35737685041193),(1957,1639370194458222636),(1962,122608030015634),(1963,132506252288153),(1965,30240126869509),(1969,508967235126427693),(1970,155037179813915),(1972,29140413915141),(1973,553978492522766369),(1978,129750895804510),(1979,15053115172981817532478),(1983,2097379),(1988,680113367083835445),(1989,3557064723),(2000,69825297080375),(2003,16175112385),(2006,1736791),(2007,1157525167309324342),(2009,69825297096763),(2011,132506655170756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a400580150355 0x125c360400b8036 0x2c2d581aa802b 0x14e684800b904e) (w 0x15041f089e913dd 0x1f347a540e18016 0x10343d4857b0efa 0x3846248531192e)) (q (w 0x158c29a80e18a26 0x21844048af502fa 0x21b4433886b10be 0x18320a3c00b0972) (w 0x158c57a879f11de 0x20c4401882f0ae2 0x91e34286991b16 0xb0462f83e9199d))) (q (q (w 0x91c415424b82fa 0xd4c47b824a848f 0x2212125c8c902fa 0x51c411824707d6) (w 0x3bec511424780a6 0x21a42f2857b081a 0x2e7414f8ca109b2 0x158c28985350322)) (q (w 0x218440483ef15ea 0x21b4433886b10be 0x1a6402984d10d5a 0x16b46f04191848e) (w 0x19046248b6b0a82 0xa0c26c85e5081a 0x23bc1c98527072a 0x12e42b185650a26)))) (q (q (q (w 0x12b4149c00b0d32 0xa7e3428819102e 0x1bc439c8b1311d9 0x182478a8cb30e8a) (w 0xd741af83630d9e 0xa0c40387488563 0x215476485270de2 0x17c03382b116b2)) (q (w 0x12ac34282930596 0xa4e0be86990016 0x20c215dc06d17c5 0x644123829f0526) (w 0x14c0dd882500a6 0x3a0c8c8231056 0x200a03dc07b010e 0x374273408780a6))) (q (q (w 0x1a14681851f01bb 0x6440ddc4f50956 0x288440141918016 0x64414fc00b048f) (w 0x12c07f815c8597 0x152427b8323025e 0x6d4025c6850016 0x204c0c882cb0a6a)) (q (w 0x1592025c1910096 0x2094417856301c2 0x20c40be800b0972 0x5f46e140e18096) (w 0x208c415804b01c2 0x38666a8bd28097 0x12e00581bb0095 0x2f4c166831b0d7d))))) (q (q (q (q (w 0x47423b8dd28323 0x1a1402584f30372 0x18da0dcc00b0956 0x23ec00741bb8daa) (w 0x39416c42cb80fe 0xddc23b868109e2 0x1b545c489a30b02 0x12ac34286990aea)) (q (w 0x6e647881b881cb 0x18d409a895b0889 0x2c46684f5014a 0x1a1427a8cf9177e) (w 0x2c07b804b0956 0x1a145df80e10372 0x12e00581b909ea 0x12ac27b8cc91079))) (q (q (w 0x1e7c158860c814b 0x373a070c57102fa 0x384411413582f6 0x1a642d286851042) (w 0x20c40058ba9104a 0x2c05288030096 0x412070c82b0096 0x6e65ac89b7145e)) (q (w 0x38647f88f101c1 0x38200bc0171891 0x257a123c00b048e 0x2f4c27888e30816) (w 0x1112158c1eb0d0a 0x31643028bf51c72 0xdfc205800f09b2 0x1a145e982b109e2)))) (q (q (q (w 0x39c34c8ba90956 0x20b2169c00b0096 0x1a1457a8c51002e 0x5e0be800b0972) (w 0x33ec11682a91829 0x144400b87f509b2 0xac01284450936 0x4245fa83ad07aa)) (q (w 0x12c0f580e71752 0xb4c00486991b52 0x208c00580e1048e 0x280467d40179056) (w 0x313c24d87ff09b2 0xeb41ea802b004a 0x39c004810917ea 0x2ea400b888b05a6))) (q (q (w 0x2c07082470096 0x9e402c8218802f 0xae0be8ec90286 0x208a073c7470ac9) (w 0x2f4c0d9882b0056 0xd741bf8309021e 0x18bc20289e109e2 0x12ac3428247002e)) (q (w 0x384005804b03d6 0x840128bf4802f 0x20fc15381b30432 0xac447a867d0c62) (w 0x5c1bd831f0602 0x38402581eb0956 0x200a00bc8ff0016 0x86005804b014a)))))) (q (q (q (q (q (w 0x8400b82931041 0x12c5d4882b104a 0x23c441188310016 0x3c08681908043) (w 0xc6c4b588d30e4a 0x165c4a8402583d6 0x9401084ab09e6 0x5e005804b002e)) (q (w 0x18d448b895b1779 0x13d427384f519aa 0x5e0b180168043 0xd42012cb131429) (w 0xae3428c01168a 0xac4598d3310f5 0x1a640a386cf0c12 0x5c00584ab0d0a))) (q (q (w 0x1b2c40b404b80a6 0xac1ae88b310f6 0x12ac34c81470096 0x12e00b80530016) (w 0x219c45386990055 0x12c07281ba8057 0x5c00584ab0056 0x1c41f0816c8057)) (q (w 0x84015404b93ea 0xae00584ab0d0a 0x200c01580a50015 0x2c25586850096) (w 0x2c5d48825002e 0x2d8c3b7402b8056 0x2094255804a80a7 0x2c015829f0d0a)))) (q (q (q (w 0x12ac3428021002e 0x1052010c1630016 0x211c1a683e1075a 0x8440186850016) (w 0x12e19983728057 0x84005802b0276 0x200a015c825002e 0x2884255868500a6)) (q (w 0x222a029c0170016 0x1a6460c84db029e 0x5c015805310e2 0x176c057402b8042) (w 0xac00b84d108e6 0x13d406e40218042 0x2c25586850042 0x27443c940219056))) (q (q (w 0x165c28088088057 0x2382029c4f30956 0x9cc087805304d6 0x5c77f800b0042) (w 0x2c0108273021e 0x2094010800b049e 0xa7c005802101ee 0x4741f0801713ea)) (q (w 0x2094010800b0d0a 0x5e005802101ee 0x208c09d81b51055 0x21c00b85510a6a) (w 0x7c470c401791e2 0x182c010c68d025e 0x209c417882116da 0x14d428888330a7e))))) (q (q (q (q (w 0x14e41880170ac6 0x286c2f58f151281 0x209c4178b6d0c16 0x21e2b188330a7e) (w 0x14c41880170a22 0x29600b883280a7 0x1abc0668cd11041 0xed470c882d0f32)) (q (w 0x30c43c388b90976 0x169426888270a56 0x1594066c53f0d12 0x20c428880a50ac6) (w 0x28b2029c80300a6 0x16403f841b07c2 0x1344513889881bb 0x38600b851308be))) (q (q (w 0x21c30580211041 0x14ac2898535105e 0x8600b85650ac6 0x158c2b280e108be) (w 0x21c548825a810f 0x158c2b2851301c2 0x28a42b1408788be 0x38600b889909a2)) (q (w 0x159407085130199 0x200c22f80870ac6 0xe541298ebc810f 0x3861338f230726) (w 0x14c22280871061 0x24e45334053904a 0x25e402f83ab1076 0x5141738c310e66)))) (q (q (q (w 0x158c29f8b6d0fba 0x2942688827010f 0x3e2a084c05301cb 0x24e4397883b0752) (w 0x17c4bc853f1862 0x5141738563023b 0x42444b8b6d0287 0x14e02984d1014a)) (q (w 0x2092084c11d05cd 0x334010405380a6 0x15942b185390a7e 0x20c441380a51006) (w 0x22da066c0e50043 0x8406688970286 0x14c223801709a2 0x198c05f4021904a))) (q (q (w 0xed41ca8281179a 0x3c8c1a98abb076e 0x38413386cd1172 0x14e5b68b47087a) (w 0x2fe41186dd0d41 0x30bc397878700a6 0x2db431e84d11862 0x4bc0ab40538a7e)) (q (w 0xd9412640cd8646 0x84029880281c3 0x175c0e34021814a 0x339c46440539022) (w 0x842b140e59226 0x13440844021904e 0x2942b1814516da 0x864128021104e))))))) (q (q (q (q (q (q (w 0x2d52084ca2b1949 0x2b04170411d871e 0x4bc0d7882f03d6 0x208408e868d0646) (w 0x3320a1c55d1062 0xc8c048858f1d52 0xe1c3718142828f 0x23220a1c55b002e)) (q (w 0x1af41938a111ad6 0x244c4e68365007e 0x53e59b82c11a56 0x7a44ab8a3b00a5) (w 0x4bc2c781470df6 0x208404882b50646 0x332029c0170fd6 0xb5403f800f01f6))) (q (q (w 0xc8c34686fb0622 0x53c02981428123 0xe1c0bb84d10aba 0x28ac0a3405382fe) (w 0x3843f58821025e 0x14c463817f02ee 0x84052855b095a 0x184c13e8a3c80a7)) (q (w 0x1a54418882309a6 0x2441ae86bb0d7a 0x14a40bb8821025e 0x246010855d0a56) (w 0x2420a1ca810c8d 0xd5a048c0a500a6 0x1da44648913047a 0x134c3088506828f)))) (q (q (q (w 0x5dc411892b1062 0x15747d081471b96 0xdac50886bc828f 0x51c048414f81ca) (w 0x24601080a500a6 0x2460488053017d 0x14d441080dd0199 0x231c084855f02ee)) (q (w 0xebc20e40cd814a 0x191c11d8d7b017a 0x20c41b4836b1e2a 0x231c29c824d0d6a) (w 0x2fc05280cd0abe 0x200c02980210122 0x1ad40a14053904a 0x2e4374409186ba))) (q (q (w 0x28bc70e870d0986 0x38a205ec5a10582 0x282c17040bf9f66 0x1dcc4a0836d0756) (w 0x2fc29585291b96 0x8ec30880cd8d3a 0x11aa06ec0bf0d3a 0x277c1078c81047a)) (q (w 0x2fac24c4109918e 0x50c18f8c908287 0x20cc2ae80dd1062 0x5dc029817d02f6) (w 0x2d8c08480170042 0x14c01080171066 0xedc1da868681bb 0x5f412c813d083a))))) (q (q (q (q (w 0x37448988c90582 0x53a010c0530042 0x2092029c55d1f42 0x1dd478f40218042) (w 0x235c069810481bb 0xd9434a8353068e 0xb0469589cd007e 0x1e6c2c488b881a7)) (q (w 0x1cfc33582e30f16 0x4140ee80d70e7a 0xb0434a85eb0c16 0x8441341059c2a) (w 0xda430581b88043 0x3dac35e41098bd6 0x1a42e241438d6e 0x105420e844707ca))) (q (q (w 0x166c01883ad07b6 0x14a428e40318b3a 0x1a5460383430a72 0xedc2858b4915fe) (w 0x16c4100841d075e 0x17940188579192e 0x285c32386411e2a 0xc62c180830c16)) (q (w 0xeb41ed88e91365 0xc441740698386 0x842f088310042 0x22c2018c825014a) (w 0x20e44688b51d8a 0x20b20a3c21f16d1 0x1f04456414f9d8a 0x123c529414f829e)))) (q (q (q (w 0x221c3058839103e 0x20c0a7888b1112 0xc600b80210062 0x20e15f828d1415) (w 0x1d0c69986110d45 0x14a429588230b06 0x60414889d6829f 0x1c4c304871f00c2)) (q (w 0x28cc29c8e190eb2 0x160c46385650abe 0x16e403441578afe 0x14d43f580a309e2) (w 0x19dc33c88eb0626 0x53c19089711942 0x1a2409d812f02ae 0x8405289d31042))) (q (q (w 0x200a034c0310afe 0x1c4a051c10f1dfe 0x55c77f89f50082 0x1a240a78041918e) (w 0x3320a7c02113a6 0xf842ae84cf08be 0x5c40189f516a6 0x28c1c386890ab6)) (q (w 0x1a4287814f0082 0x274c01886890ab6 0xc64188021014a 0x3bdc67b86b51a5d) (w 0xc601888248083 0x59a034c7c110d1 0xc641280210062 0x3314230825f1281)))))) (q (q (q (q (q (w 0x30c1a983550836 0x33dc0378ef716da 0x30e0bf828f0272 0x372a0a7c1f7001d) (w 0x55e29f855d06c2 0x14ac2948f4914b5 0x55c2b18b370286 0x1c4c1c7807282cf)) (q (w 0x106a0b6c565041e 0x309a0bfc4150556 0x231c0b641819936 0x32940ba416d82ce) (w 0x172459480eb08b2 0x32ea0c8c5fb0afe 0x6be0d083b510ba 0x30e01080c30fd5))) (q (q (w 0x22e441683ad1f6d 0x14a43ad87850f82 0x371459441b38a56 0x64629b85f50322) (w 0x6440d981af1059 0x48c06c419189a2 0x97433185231936 0xe7c38188b91282)) (q (w 0x1e140b28f490286 0x1c7438a87d917f6 0x14a46e5878f0eb6 0x55c2b18b370a56) (w 0x1bac09188ba82cb 0x12ec03086f30e36 0x106c3a48745076e 0x50c2318619082a)))) (q (q (q (w 0x158c59b81651e92 0x212030c52902ae 0x10c00782070332 0xeb464d8413006a) (w 0x13c4516849d097a 0x14d429c817f07c2 0x231c2af812f0d1a 0x5b406180610b42)) (q (w 0xc431e84d10042 0xd6410813b014a 0xd5a021cd550fe5 0xf9453140858336) (w 0x10a061ceed0c2a 0xb82021c7f3030e 0x48c16280d91eca 0xedc25d83ed0dea))) (q (q (w 0x14a40378a7b0836 0x1f22037c7150e3a 0x3ecc14d89cb00e6 0x208a039c2270452) (w 0x372c037804319ca 0x208409d803109a2 0x8405280c3006a 0xfb40c084f08087)) (q (w 0x14d429c817f07c2 0x10c2af85a10186 0x4bc34680a50042 0x64441740439042) (w 0x214171406f924a 0x1bc010408585c2 0xd441080a50062 0xf840c640358086))))) (q (q (q (q (w 0x14e429a88c702fe 0x2084097868d014a 0x157c01080350b42 0x3e9c4054035806a) (w 0xb1464d4043902a 0x27d4781808507da 0x2d4c585855d00e6 0x372c3b487570086)) (q (w 0x14a431e81670186 0x1860d1806080df 0x1da46738f071eed 0xb147c5808505c2) (w 0x2fc01d83b71662 0x2d4c2ae89f51e06 0x18402180711dfe 0x18f429587c100de))) (q (q (w 0x1860d188028087 0x14d40518ee109d5 0x2e7c104406f8d1a 0x1c4c01f866119ce) (w 0x277c05f84bf041e 0x1bc40180711dfe 0x143c02188c700c2 0x156c0528821006a)) (q (w 0x209401884d10042 0x22dc1488b548063 0xd62ad83870dc6 0x7fc75e8f770835) (w 0x27340ab89131e6e 0x5c01a8b3306ca 0x1c5c4ce40358a56 0x244c0b386bd03fe)))) (q (q (q (w 0x2ccc1b289cd02ae 0x8401a863d014a 0xd629585290062 0x3a1c5178aff0909) (w 0x14c34a836916e6 0x14a47ad82c101ca 0x2946af8b330a56 0xd601a80310042)) (q (w 0x10e05288c701c1 0x39438981cf1bc1 0x29459988c71192 0xc401080350086) (w 0x3cdc5178eb88063 0x209201acb3306ca 0x9fc32340318062 0x347417140438c26))) (q (q (w 0xcac222405385c2 0x197432a86750c5a 0x17242fa893280c3 0x173c428406f8afe) (w 0x28e28a852e80e7 0x2fe1b28f891039 0x182061c1930fc1 0x22c2030ca5d0bea)) (q (w 0x304a070c86f1abe 0x182091c29d063e 0x153c23440618d36 0xedc46741578a96) (w 0x59e1f2854482cb 0xdac4988e1504c5 0x34b408a860c82db 0x13bc49a417f86ca)))))))) (q (q (q (q (q (q (q (w 0x2ef41ce418189f2 0x63636d8dd71b8e 0x862079c0f300fd 0xaf4205815d005a) (w 0x189405a402d80fe 0x133c33d83fa816b 0x1a2427e812f0192 0x13ec68d419187fe)) (q (w 0x5cc2408c3e8327 0x318a0b9c5cf087e 0x6be1608b59068a 0x6ce0e682530411) (w 0x22c2034c06910c5 0x6d644688990f82 0x16fc116863300a9 0x173434581eb00ea))) (q (q (w 0x13c37b40558afe 0x17342df4075863e 0x127a0ddc57f03d6 0xeac5b441238246) (w 0x2fe41fe84448387 0x3160628808838f 0x30d2030c06114b9 0x6e42b8810906d6)) (q (w 0xb04171823d1062 0x7746f041b99066 0x1ba41ab87370452 0x96416f81110ebe) (w 0x3c7c01241e9847a 0xb8c6dc81e8804b 0x6e40f8c2c11082 0x9601287448373)))) (q (q (q (w 0x5b61608a1102d9 0x6e646481b91005 0x9541af879f0049 0xe5c4d58393046e) (w 0x28bc78f41f791ee 0x27344ae8b7f0403 0x92113c17d06ca 0x89c45b879f1d1a)) (q (w 0x23dc0fb835506a6 0x385478f422782fa 0x28bc3ba82e106a6 0x22ac116c365139a) (w 0x89e16082271152 0x27340b68a2f01b9 0x206440d836501a6 0x70a069c1b9044e))) (q (q (w 0x37616089110212 0x4265898ef91861 0x37646480dd1061 0x6e65088ced0c8d) (w 0x37612580dd1065 0x17ac160891101c9 0x8e47b141c38c16 0x212c3718b38844f)) (q (w 0x22ac30581c3070e 0x37606980dd1152 0x6b42f38c2f1ee9 0x15c45b485e51356) (w 0x1d1439787490c82 0x2f3211bc5eb1e2a 0xd9458c84d31dbe 0x17ac3a2872f046e))))) (q (q (q (q (w 0x182c0dc8f150c82 0x2064409881b0ae2 0x34e16080d301ba 0x50420d803b0249) (w 0xb14505883b0a7a 0x1e8206ec70f05c2 0x2c5c06e41b9852e 0xa5c32440dd8e8a)) (q (w 0x2cc42c588dd046f 0x1ba43c2874f1172 0x19ac70984a8848f 0x9360d6872b0afa) (w 0x1ada06ece2901b9 0x23ca12dc6110a7e 0x6ea12fc0dd13f2 0x15444e42638d16))) (q (q (w 0x15643a889f10ca 0x97e12f89f105c9 0x6b41fb87830e55 0x159407380670a82) (w 0x7420e426b828a 0x6e445c427380ce 0x9ac3c1875102f6 0x1439587330e5e)) (q (w 0x8425c824d035a 0x1844309841100aa 0x1e3202ac2e304e6 0x19241fb82970eae) (w 0x373c07385e71e2e 0x21e3088613010e 0x50420e80d716b5 0xa5c5bd88b88373)))) (q (q (q (w 0x1e3c3c987550f0e 0x6e409e80d91bfa 0x184c123808702f6 0x21e17182730c22) (w 0x36602f803b0835 0xcf458c808700a9 0x2da434a83390676 0x36412f83ab019e)) (q (w 0x1e0c45c40558c26 0x2d240d6844b0e56 0x2c9c2c58a04810f 0x198c1718273010e) (w 0x1a7447985390a7e 0x19041d580cf16d2 0x20c412f8055043e 0x112445c405581a6))) (q (q (w 0x47c13b853f0f16 0x5f457a8d9f0ac6 0x15641980551062 0x182c78a8a1b01b9) (w 0x182c50d8f15028e 0x113413b40879062 0x182c57a85630c82 0x20cc043883102fa)) (q (w 0x200c41580d300aa 0x2cf4084856280ab 0x2d645e4408780e2 0x24629f8091145e) (w 0x27d40488fa101c9 0x15c404381770086 0xcc4410805505f2 0x3ecc5b4409180aa)))))) (q (q (q (q (q (w 0x14d404182e10756 0x2f4c46c84f103e6 0xf84255818b17ea 0x1c420e83ad13ea) (w 0x209a041c68d0086 0x1fac04180d38062 0x10445a9817b105e 0x24402a80cf1052)) (q (w 0x68c41888331046 0x1a4c624408380aa 0xf9451b855f019a 0x243c5a9817d13ea) (w 0x107430586410896 0x87c576409180e2 0x14e44a08b490586 0x190478a844b0122))) (q (q (w 0x1c450b841d0c16 0x20c41989f507ca 0x244a02ac83100aa 0xb047ad88c90e6a) (w 0x200c02a882a8107 0x6ac00b86a480ab 0x5c414405580aa 0x336344841e8123)) (q (w 0x37627989e91955 0x208c47b817f1065 0x2cc420584c48213 0x4fc02f8067105e) (w 0x33406e8eb1028a 0x208a06eca4b0212 0x4f447041099496 0xeb4464841d0716)))) (q (q (q (w 0x208209ec0551c2e 0x10541f08cab17a6 0x33470b8eb1075a 0x42402a84f3027a) (w 0x37602a80dd00aa 0xe601c81f11191 0x1dac02a413d91ee 0xdba09ec13d1046)) (q (w 0x7dc306835306aa 0x28a0bfc79f11ee 0x1cac398857d0f56 0x130472f8449035a) (w 0xb147c584a30b42 0x99c0b280d91662 0x4f40bf8827027e 0x28e06e80550ab6))) (q (q (w 0x111201cc5710071 0x1734074832b0852 0x179479440d98afe 0x15ca09ec027054a) (w 0x3a42ff84450a9e 0x15fc2e680d91266 0x1b7c013886b027a 0x3340bb841108fa)) (q (w 0xe602a80391046 0xd540128e15136d 0x23242b888410716 0x1f2c4624025868a) (w 0x1304261838b071e 0x9441040d9960e 0x249c4cc8932804b 0x17c2074c57f0b9a))))) (q (q (q (q (w 0x167c2a5869b12fa 0x15fc2e680e901d6 0x20bc1d683b5105a 0x3a406c883281d3) (w 0xe441380250ab6 0x20a402a80dd0146 0x1c7c4e98182804b 0x156c0c78083056e)) (q (w 0x42434f8b530822 0xe9443a403980aa 0x15401280390107 0x43c1f08caa8073) (w 0x385c1d6814113c6 0x852051c07109e6 0x13040da85e5075a 0x97425186590c86))) (q (q (w 0x1c4c6b28b310f96 0x3bfc1a2803f03c6 0x88c208855b104e 0x67c0cd81991462) (w 0x28a01fc2911da2 0x44401a40a38d12 0x28c41440dd9a5a 0x9401c882f007e)) (q (w 0x294c5e6402580aa 0x53441d81db058a 0x1d145b4872f0e72 0xb9c02f8067043e) (w 0xb9a01cc60b028a 0x182c50d8039044e 0x17c03387c88073 0x8fc172403f828a)))) (q (q (q (w 0x182c074c227100a 0xe601c80248213 0x198c1618b170d71 0x70c09ec14705c2) (w 0x1a4c0b3414d8c16 0x182c1b2884b1e4a 0x16bc2b685b082cf 0xb841c588d682ff)) (q (w 0x59c0bf86670cbe 0x3bf40a187490f6e 0x156c50d860b029a 0x9402a860b01d2) (w 0xb0c0bf40398072 0x1560a382e10cce 0x3a60c7802710dd 0x16d201cc0391065))) (q (q (w 0x1f5a0a6c3ed03a6 0x182c0a68167828e 0x182c69981091436 0x24401c80251066) (w 0x198472f402585f2 0x9601288308073 0x12ac7588d190631 0x94401409189e6)) (q (w 0x536160822c804b 0x1a347588bd30e15 0x127c7bf82128317 0x20bc36e88290d12) (w 0x1fb441541ab804a 0x223a0d5c1ab1046 0x20820dcc8910042 0x153401241ab8356))))))) (q (q (q (q (q (q (w 0x76e0d586e703a7 0x275443c856f0ce1 0xad43f541e388fa 0x264c6f181c90436) (w 0x104436d853703c6 0x66452085d10582 0x20bc520832f1226 0x76e0d5802503b6)) (q (w 0x3ebc2a6849910c5 0x6ac2ad81db10ca 0x6ae012863d0822 0x21ba0edc0a51051) (w 0x76a0f1c865002e 0x19f408d41ab8356 0xc1c10d802301d6 0x7ac2e882b3063e))) (q (q (w 0x1faa075c8230047 0x2cc47c581990d92 0x4fc02c805f00ce 0x5f417a8135028a) (w 0x9441780eb1056 0x20b2075c8290356 0x46e36d882708a6 0x9409ac6db127a)) (q (w 0x3ae41480eb03a6 0x6ae45a8017113d 0x30c42788449082d 0x15940878b130a6a) (w 0x1b40bd88dd18da 0x3ae06780ea80db 0x2aa20e9c0311129 0x81c4f181c907c2)))) (q (q (q (w 0x14dc5948199075a 0x1faa0f8c0710bea 0x21e20f9c6dd106e 0x68c03681f31abe) (w 0x20841608f690956 0xb04729889280db 0x104403680690062 0x22946af886680d3)) (q (w 0x3ac012833100d2 0x11143138c1e80d3 0x34d41ec8f7f0fbe 0x1a2443c86dd1bae) (w 0x1c45e383e280db 0x7ce0d08f8b1432 0x7de257893f1479 0x1b40f981771046))) (q (q (w 0x1b617a802503e2 0x25dc57641a38346 0xcd443b838f096e 0x286473d81c903ee) (w 0x68c5a988a502ee 0x9434481f100d2 0x20a441780eb00e2 0x28c0f8811a80d3)) (q (w 0x9441780691052 0x5f4036406981d6 0x22c46af886f03e6 0x9400b81f11156) (w 0x20a407580690356 0x7c405181b480db 0x1b43738411002e 0x3ac01280690356))))) (q (q (q (q (w 0x5c43a4069819e 0x5c455406d90fe 0x18431d40a39136 0x17d432a865d08e2) (w 0x3ba45cd40618bae 0x2b4075cb591632 0xb04072805305c2 0xb04488857b109a)) (q (w 0x66415086d6815b 0xb8448983371bc2 0x20b208dc2c101ca 0x8425c8061015a) (w 0x20a441586dd0566 0x169401284111046 0x48a030c6ad00d2 0x2b601288210dba))) (q (q (w 0x208a091c5d71291 0x92030c061015a 0x76c41180611482 0x20ec05c841c80c3) (w 0x8f41a9874518c6 0xd9448988c916b2 0x3b22056c2c11222 0xa642bd8a53163a)) (q (w 0x390c397874f179a 0x3b220d1c7450e82 0x68a0dac25306ce 0x2cc41a982c501ae) (w 0x4fc0568de3007e 0x514033805f04ce 0x4d201fc1b502fa 0x20a4012882b0a9a)))) (q (q (q (w 0x18f40348061007e 0x9617c81db004a 0xb0c129880516d1 0x67c7b48ed105ca) (w 0x2d2a01fcb5302fa 0x17e0a38b690b4e 0x3e2c06b82e10336 0x50401f8b31058a)) (q (w 0x5f403881b3121e 0x3b4201fc3ed16a6 0x27d2030c19b100a 0x1a4c2a2403f807e) (w 0x3da408c805e80cf 0x1f5c0a08b690586 0x1c40d9806107da 0x19c35c405f921e))) (q (q (w 0x1edc51885ad0286 0x17c55d838b071e 0x2d4c1f683e50fae 0xfc03881b300c2) (w 0x9403481db13ea 0xfe04c847c804b 0x9640182f90049 0x17e464823d1225)) (q (w 0x1861aa87bd1a41 0x1a3409882d512c5 0x21945e7886880cf 0x1fea034c86110d6) (w 0x1fd43fb87fd179e 0x4665b488c8815b 0x142c6178c6d046d 0x4c63a0874f0e92)))))) (q (q (q (q (q (w 0x1af43208d791d1d 0x6ec41641358476 0x18240d1c0690d16 0x2c5c41781350377) (w 0x4c421b8b691192 0x1e445cd41318e96 0x1cf42ae879d0986 0x77447b80b90e6e)) (q (w 0x2d644db8a2f1c62 0x3e841b488c90a72 0x51c0dd882e826b 0x4c609881351c52) (w 0x22920ddc50b0c91 0x151435e41f1804e 0x1b7c23d41f386da 0x2184433886506f2))) (q (q (w 0x98c01388a683ef 0x7ca0f8c06903e2 0x182417484370872 0x1eec3b6811903e2) (w 0x466098874b0e82 0x19ac2a284a11c35 0x1cf439d879d0f6e 0x26dc51781dd0e6e)) (q (w 0xda42f5846716b2 0x7ce34a82c31f42 0x7c4304821f05c1 0x4c408c82c303e6) (w 0x2084493882c8233 0x5b441781a314b2 0x46412886ad0c7a 0x14c51781e88233)))) (q (q (q (w 0xb0448988c91b72 0x26dc5178e308263 0x7ce76f864883e3 0x163414b84491d1d) (w 0x1d3c4a08edf03e6 0xdb458c41f38e82 0x1db4170866703e6 0x19aa0f9c74116d2)) (q (w 0x49406b80e70ade 0x39e09f8145006e 0x1406b80770281 0x130c002c66b0f2a) (w 0xa5c324858b0b0e 0x1d34073817b0aba 0x1d643ae86fd0e1e 0x1de1718db90f26))) (q (q (w 0x218443285d319c1 0x39c18f877081cf 0x164224858d0af2 0x12109c1450aca) (w 0x27422883bb0b12 0x1d543a987050dfe 0x5ec2ae82970e9e 0x179c32482790426)) (q (w 0x3ecc0cc8b1900ee 0xb841718053105e 0x7cc16186951b72 0x184430481190262) (w 0x96c0f94005804a 0x51c17086630586 0x9408c8131000a 0x1de5ea82e2800b))))) (q (q (q (q (w 0x6a41618b6905c9 0xd0409f409d9b72 0x50401e80c083e7 0x18fc0f9818300b6) (w 0x331404f83c10b1a 0x199c505864b0872 0x1c1c39382e10f92 0x1d2c3a48b690f02)) (q (w 0x1e5201ec09d0c22 0x174c694405b8986 0x7ac01388851136 0x2762a1844703ee) (w 0x39c04fc0271055 0x27428d866b0af2 0xf416186950d76 0x2c5a01ec6110c12))) (q (q (w 0xf601e80530586 0x20ba041c0831135 0x9408c8131007a 0x11f44484005800a) (w 0x4c4002813c807b 0xb82002c0250232 0x1e3c331876706ae 0x8a42698f1b1632)) (q (w 0x30612a8646813b 0x2763098b27013a 0xf44178ba91049 0x20c320858b0982) (w 0x1af408c82e30a6a 0xe8436386630cc2 0x4640028613013a 0x26dc0d14005804a)))) (q (q (q (w 0xb8c0d6800103ba 0x1f6c161872d0e7e 0x6ac31089e70fa6 0x17cc11b409d8c12) (w 0x1cdc39c87bf0ea2 0x68c4db8a2f03ba 0x27421b846718da 0x8aa04ec6090356)) (q (w 0x27402982c30582 0x22342b388b0813b 0x39e07181eb1146 0x5ec3a882970c8d) (w 0x7c40ee88f70e72 0x4440298de1022a 0x39448988c904b2 0x39c0f182c1013a))) (q (q (w 0x234c03a409d8356 0x38c0f588a3111a 0x4c40f14075863e 0x6ac04e858300ea) (w 0x5c07488aa813b 0x3044db40e38106 0x39c0f18a111c2a 0x276071809d0356)) (q (w 0x36e43ea811503d1 0x78c16089131192 0x6ac04e858300ea 0x164118025000a) (w 0x1d614a89070ac5 0x4fc0a281f30771 0x3060f58820813b 0x1bfc37980750139))))))))) (q (q (q (q (q (q (q (q (w 0x1d60be87ed023e 0x39e1b282011399 0x174c522848913c9 0x98c44e8887114a) (w 0x1dc32440e980d2 0x2a6416280d70d62 0x1bfc04e8125052a 0x3a40f9813f0de6)) (q (w 0x1824417814500b2 0x98c04a888680ef 0x1a603480e9015a 0x220443080911109) (w 0xffc06085c08123 0x2b641480910ba6 0xe2c1c68b7b05c9 0x1e3c2db86930d76))) (q (q (w 0x2b406c856f0066 0x184403b817900d2 0x27203bc82f0c12 0x2b637986ff1a5e) (w 0x226a048cba90121 0x244441889d09fe 0x10dc17440c1904e 0x14d40608cc50a8a)) (q (w 0x209c04888288183 0x3d1c1c7820e8123 0xcc662878f0a5e 0x14d406080910ade) (w 0x1dc05681770286 0x1d243d687bb01ce 0x1d441783450e96 0x1de1a281e680eb)))) (q (q (q (w 0x1dc1c58201136d 0x76a03bc3451192 0x184c323407580ea 0x1d40ed80918506) (w 0x2252002c025000a 0x1d644485e301ee 0x2b6098813501c9 0x7540f481a91059)) (q (w 0x23240cc8537015a 0x2182056c2c11226 0x208a060c8710046 0x2b406cc821009a) (w 0x14012882f1062 0x3a62a6882a815b 0x207c43c8a411149 0x1bc12c811503d2))) (q (q (w 0x3a401e88c91226 0x21aa074c82f0582 0x219a08cc87b009a 0x2b92011c8770046) (w 0x208c1e982b30db6 0x8c27c80f70926 0x4642e880c107fe 0x20c4056808301d2)) (q (w 0x8e0ed8005004a 0x2b655d8c2f0ac5 0x13c2060c9e90f5d 0x4fc08780731b86) (w 0x20a4066882507fe 0x5f43f68831105e 0x2541cd814480e7 0x291424489e500b2))))) (q (q (q (q (w 0x222c45088a90ba6 0x1fe436d84a4819b 0x86c15a87f50fee 0x5dc0bc89130332) (w 0xd4c0738b7f072a 0x273419782e10392 0x9417a82c106ca 0x3dc41540e9870e)) (q (w 0x1b4c523804e8233 0x1744410882b09f2 0x20a4066882507fe 0x20bc06685d101d2) (w 0x8c002802500e6 0x228400b88b680e7 0xd8c0ef8e40819b 0x51403b81f3169a))) (q (q (w 0x193203bc17d11ee 0x7ac31c88430cea 0x22341ff807703c6 0x1de0d585d1002e) (w 0x1de03b81631145 0x1b4c252805913f9 0x303c4158017111a 0x3a413488a281d3)) (q (w 0x3342e880771056 0x9401180730356 0x63c1364005800a 0x7242b3882c8047) (w 0x249c4314073942a 0x336571844480ef 0x3a6439804d10c5 0x224a08fc66300a5)))) (q (q (q (w 0x14d4619407780ee 0xd944e684e10392 0x1606780048263 0x12067c0251049) (w 0x196c410413580be 0x43c27a814100b2 0x28f437c413d8f5e 0x7ac31c867d1046)) (q (w 0x174c34482351042 0x1e9a0a1c82f07fe 0xf0c662852f0ef6 0x2c1c30486b70892) (w 0x1a433181a5041e 0xb84172817d00ee 0x134441782670e52 0x4f40a183550516))) (q (q (w 0x1441780cf07fe 0x13440ed8135004a 0x178c0098828800b 0x16a002c0050027) (w 0x3e8458487a10aba 0x1bd40038b1909a6 0x20c45b481670de2 0xf5c453811105fa)) (q (w 0x7f401181450282 0x273c170887b03fe 0x67c06e8b330606 0x6ac6af8913115a) (w 0x1e16084d11112 0x8e1608f6901b9 0x1cc7d08b6915d9 0x1ebc5d4810f0a6a)))))) (q (q (q (q (q (w 0xc0a02dcb330582 0x38fa034c5670392 0x43c0888fa1160a 0x1a4449825916d2) (w 0x357c48989cf05c2 0x2ccc1ff8689004a 0x1c02d82c11ed2 0x8c0678025000a)) (q (w 0x17c26881db000a 0x8e0188880800f 0x1de4410813311b1 0x96c2d1405b8f5e) (w 0x1a617286630586 0x172c3048b8d1265 0x180a039c57f179e 0xb0c294835704b6))) (q (q (w 0x109c01982e50cc6 0x20b40d0856f1ca6 0x94026882700e6 0x21a2019c8211046) (w 0xd6c1bc82051b3a 0x1ce42f88670dbe 0xcc039809f1045 0x5f4060403380b6)) (q (w 0x219c1e784c680e7 0x12ac07b84f500e6 0x19ac359856280e7 0x394c101879b1d92) (w 0x7bc1628f8b01ae 0xd8409f8145006e 0x33c002803302fa 0x7ca03bc007105e)))) (q (q (q (w 0x231417086eb0716 0x151448e86690946 0x6ec0cf84370872 0x1edc39c83c70b2a) (w 0xa4404887490e8a 0x1b6c2bb4091868a 0x20c427c8a450912 0x209c048882b0fd6)) (q (w 0x1dc03984d11d66 0x1441780cf0066 0x3b6a019c0a5000e 0x82c2ca8a0f00ca) (w 0x1ce0cd82250512 0x1de434804d10f1 0x1bc17282410f86 0x16c039883101d2))) (q (q (w 0x33c7a4819b1f16 0x1c0028025105e 0x277a002c0130066 0x45a003c2e300d2) (w 0x4e29e817d02d6 0x2324072805301d5 0x213448981a90582 0xce16089110af6)) (q (w 0x20b202dcc17055d 0xcbc08d406987ae 0x14ac5ee406f85ea 0x1a547d08c031862) (w 0x39402982591626 0x21344648913103e 0x1bc034857b0066 0x20940e1883107ba))))) (q (q (q (q (w 0x141608911004a 0x42402a403383b6 0x14029ca1b0c16 0x1a6391893280ab) (w 0x20c403b806f8bea 0x9402a80d880e7 0xce17c81db0066 0x15604c890f03b5)) (q (w 0x131c60b87ef10d1 0x13d426488d91972 0x140198055104a 0x218202ac4ab004a) (w 0x20a2048c871009a 0x21202ac09900aa 0xb7c464875f0672 0xb047438c011ed2))) (q (q (w 0x27e02a8826810b 0x182c0a282030c8d 0x182c50d81468183 0x198c2ae8a36819f) (w 0x30406782e1041e 0x27c003c109000e 0x1da04fc0050066 0x1ce41880730baa)) (q (w 0xb941dd82c304ad 0x6846e68e530f86 0x8c04f80e900e6 0x140198055010a) (w 0x1c4474073804a 0x28dc0e6811e800f 0x1c29e89f31c8e 0x1cc0ed40078c16)))) (q (q (q (w 0x1c026407389a2 0x1cc282806b125e 0xcc02a800b010a 0x52a003c005004a) (w 0xb145e6857b17c2 0x1ce404e812500c6 0x1bfc379878b0e5e 0x5140f987490e8a)) (q (w 0x5f41a28267027e 0x92c26881b50067 0x305c434404d804a 0x335468c8cb9001e) (w 0x15641284ab09ea 0x136002804d000d 0x16e25584f500b5 0x35c7c587090291))) (q (q (w 0xdc5988033058a 0x226409f814512f2 0x13444681e300b6 0x9426880170496) (w 0xce003817d000a 0xde441801b1101 0x24ba019c0330dcd 0x3e2c151404d8016)) (q (w 0x156012805480b7 0x21b443485d500dd 0x69c418406b90c6 0xe541ae866f105a) (w 0x4fc0a2810f0406 0x1ac0d0819902fa 0x16c0d080550046 0xe1c19a80250762))))))) (q (q (q (q (q (q (w 0x1c00287d102fa 0x1a444740238066 0x2dc08585d50bea 0x16c44188a10342) (w 0x8c0be80130762 0xcc0038005004a 0x2cd4130808e8027 0x2d041ca835506a6)) (q (w 0x228c0b188a10522 0x294026824b0132 0x4c0be83870ab6 0x1e00280070066) (w 0x4e43884191109 0x207c45240238232 0x6343d881230dd2 0x33142a287cf07ba))) (q (q (w 0xcdc7d088310542 0x454088860b0c2a 0x66412c814719ce 0x2324489805f1222) (w 0xf426880130582 0x14c06c40338046 0xec3808ac680a7 0xce019805280ab)) (q (w 0x1434041801b007d 0xf0a019c033007f 0x2c5c3bf8a1d086e 0x3cb41d040538e92) (w 0x6cc0b3405b839a 0x424305800100ca 0x51c0298b0680bf 0x16e305805a80a7)))) (q (q (q (w 0x16c0a38e2900a5 0x364305810900be 0xcc011803d121e 0xfc2011c03f09a2) (w 0xf630b81cd0d8e 0x394c17282c30559 0xcc01e80230342 0x8c071806c8047)) (q (w 0x248a011c03f09a2 0x114421e869318ae 0x273416086150b52 0x1af432f88fc8067) (w 0xfe1b2884b143a 0xfc30585ef0065 0x2e46dc80190a5a 0x2aec75e86f10f56))) (q (q (w 0x24445ac8a2f068a 0xd9403089131192 0x6601184d10582 0x5fc6bf861507e5) (w 0x49435386670067 0x1e2c37980030002 0xd143a087370e92 0x2f5c32985b28003)) (q (w 0xb1437880038076 0x1cac0008bcd0cce 0x61a287490dde 0xc5988e410281) (w 0xb9433382c5034a 0x99c1aa817905c2 0x1e2c01940018002 0xe3a087370e92))))) (q (q (q (q (w 0x8c26880190001 0x1ca402a80028067 0x8c26883450007 0x1c00c80330af6) (w 0x1eca00cc025000a 0x118430f85450f0e 0x1af432f86930b5e 0xce30b83670d72)) (q (w 0x130425085451189 0x1d2400e86150f6e 0x18448981af007e 0x761a2803306ca) (w 0x74000857b0005 0x13440198019068a 0x1401280070046 0x214c0a740018dce))) (q (q (w 0x13d4255868d182e 0x1694442889110ce 0x21840c588868007 0x1fbc70b40199102) (w 0xc05088810032 0x20b2001c0230fa2 0xec441886db127a 0x1bc200cc0231056)) (q (w 0x15ec77a80551f16 0x3d243a480190342 0x8c01e8003068a 0xc13a83250007) (w 0x8c1c38001066a 0x60128005000e 0x223445580f71131 0x23fc4514003802e)))) (q (q (q (w 0xc026850d0132 0x1400d81da800b 0x601280070002 0x2e14007807d0165) (w 0x220c00b888c800b 0x662038870800f 0x7643280f710c5 0x9c43a80f710e5)) (q (w 0x2c419401d803a 0x9658587ea8047 0x200a002c5170009 0x17422240018002) (w 0x1b6c6eb8943004f 0xee030803e8067 0xf1201ec01b0195 0x1a24501819d0966))) (q (q (w 0x2f14755405389f2 0xb2a02aca971802 0x24ac4828129025a 0x427d803280b7) (w 0xce41588291062 0x1c64649802d0619 0x7ac09788d30186 0x427d80170646)) (q (w 0xcc31e83871042 0xcc0a68829105e 0x62402d8822805b 0x20a4016800109f6) (w 0xb64158829014a 0xb2019c05b0001 0xb400d88270132 0x56c079815e80b7)))))) (q (q (q (q (q (w 0x23040ae405f8002 0x1f9c4108323025e 0x20a427b84ab1196 0x76a032c0990002) (w 0x12ac46a40698132 0x14d4707806b89ee 0xd4c073825d0d7a 0x43c030899305c2)) (q (w 0x169402d800111c2 0x1941b286ad0582 0x13dc019406580d2 0x19441140699052) (w 0xce0c3803280cb 0x2640c380690001 0x2272032c00100ca 0x39c29b81970072))) (q (q (w 0x6e448983450332 0x24bc1b280610732 0x2c2e880370a0a 0x1942d2805b0ab6) (w 0x15c432c81f08073 0x16c48c853d16ae 0x5b44a0406986ca 0x2f426981050a56)) (q (w 0x2c6403481b91142 0x1846968993145e 0x141401b892f06ca 0x2c000813b0072) (w 0x169402d855b0582 0x97441a403780ca 0xd1410e80e704f2 0x223c48980bd0332)))) (q (q (q (w 0x1844c983990392 0x174c282892f06ca 0x409d8037012e 0x19400585a500b6) (w 0xe605280378582 0x174c1ff81311045 0x16c03280370042 0x78201bc0390b4a)) (q (w 0x23ec61d403980ca 0x36c04b85d307fe 0x24ac01c802109fa 0x169402d8001006e) (w 0x1fc4410403780ca 0x19401b80390042 0xde00085a500b6 0x1b9c01ccd090001))) (q (q (w 0x2f475f88c880b7 0x244401d8615104e 0x8420880010276 0x1b9c1b284d10582) (w 0x208401b805b105e 0x208c37384d103b6 0x1b6c6eb8b708077 0x13ec0c480bf112e)) (q (w 0x2472030c0011122 0x271c34980bd050e 0x4dc37887ab0946 0x1840ec857b1b72) (w 0xb041b28911145e 0xb402d80010276 0x208437384d10076 0x1b9c26881db1046))))) (q (q (q (q (w 0xee16d8000805b 0x1b9c00084fd0065 0x1b9c019800080c3 0x18401084f70067) (w 0x18601680010dce 0x196000847f1055 0xcc034c4fb1055 0xb403086e70002)) (q (w 0x25c17f815c805b 0xb4097832309fa 0x1872019c6e70002 0x13dc02f810302aa) (w 0x4bc19180370042 0x863738001005a 0x1a3401b815300fd 0x1b9c000802d025e))) (q (q (w 0xcc010882a806f 0xdc4b4892880bf 0x1b9c000802d00be 0x8403480330042) (w 0x8637380010066 0x3ec48b8dc309d1 0x57c0bb815d01de 0xb601081fb0002)) (q (w 0x208c019cd2d1041 0x1344016810f03b6 0x208447287ea805b 0x3bc01d89250042) (w 0x3c04980010252 0x4016808d0102 0x1b42078800806f 0x344c01b88b503c6)))) (q (q (q (w 0x24c0468081001e 0x1344000802d00b2 0xb64158021002e 0xc443187d110e5) (w 0xc601c802103a6 0x56c29a8ef71a1d 0x12ac46587e700d6 0x43c01940378002)) (q (w 0x840fd8823006e 0xb4069802d0062 0x1d82016c4d103b6 0x1e6c26082870a2a) (w 0xd46af84a30b42 0x3af444887ad1eb6 0x1f441b28f371a12 0x28c43b82c11666))) (q (q (w 0x84268800110ce 0x13dc27e80d28063 0x4018802d006b 0x43dc8558805b) (w 0x4bc2558cf3002e 0xb40008a210d1a 0xeb426088268063 0xde24e84cf07f2)) (q (w 0x1a3400b8c170802 0x343a01dc001025e 0x3a740ac405f8176 0x1484076800f011a) (w 0x212467985350ab2 0x4097868d002e 0x18601680310076 0x10d40568ae71059)))))))) (q (q (q (q (q (w 0x1fac02081391062 0x8413d8827105e 0x3c0ac817700be 0x127425884b310ae) (w 0x4097803b00c2 0x13b201dc031005a 0x3ec48b800f006e 0xec00b800101de)) (q (w 0xb4000812f0d1a 0x2c0c2e340378062 0x20c43b1882d0522 0x840c884cf117e) (w 0xffc097868d002e 0xdc00080c90cf6 0xc40698823005a 0x2016c0a51056))) (q (q (w 0xb6415802d006a 0x56c087803303b5 0x13ec268802103f6 0xc6000802d0312) (w 0x13ec2dd81850889 0x3072019c0010312 0x1114117823108b6 0x340c98e5b1eaa)) (q (w 0x5d40b780330136 0x1614418403399e2 0x344c1f08f57105e 0x34440078535148e) (w 0x5640c0808101be 0x4097818909f6 0xd601680310d1a 0x1a343f180330041)))) (q (q (q (w 0x62427d812f02b2 0xb401880350002 0x11543544031814a 0x20448b848b094e) (w 0x4007812d09f6 0x1fac4e988308067 0x82c0d08825105a 0x111455186db157e)) (q (w 0x16403c8e1f0a96 0x62427d81fb02be 0x3c019812d0326 0x407780fb0042) (w 0x84201ac02d0062 0x209c3f588310f82 0x2a8c36d80ff104a 0x4b434687e3088a))) (q (q (w 0x3c0c4819309f6 0x8400080ef01f6 0x5a411782b8806f 0x31c02281710162) (w 0x1b6c01b8491014e 0x1f8c0a884451546 0xcc01a868d0fd2 0x64c0c484fb0042)) (q (w 0x3ec007812d005a 0x208c000803101de 0xc6046846c805b 0x2082019c3d70059) (w 0x4b42748535152e 0x8400084fd0802 0x20bc26881db1062 0x19446c640338066))))) (q (q (q (q (w 0x3fc61d83df085a 0x240168187141a 0x4b427484410102 0x5c00084fd0802) (w 0x2a5c43440358066 0x38441780211b9a 0x20c42ef8431075a 0x13a429a8033006a)) (q (w 0x13f409680810802 0xce01080170002 0x2344426857919f9 0x74474382070332) (w 0x347a01ac0210582 0x3c068803501de 0x2084600810f01be 0x8427e802d030e))) (q (q (w 0x8201ac5d50002 0xd601a8821180a 0x208430580550041 0x427e80351062) (w 0xcc41784d103b6 0xfe45e783de8067 0x310c267844108f2 0x13f4004812d129a)) (q (w 0x3022004c3ff0d12 0x72441685c30342 0xeb41e8810f142a 0x173c0b98431099e) (w 0x39bc1ff86890042 0x240188d13001e 0xc6000801709fa 0x5c27e88bf1809)))) (q (q (w 0x208401880210002 0x11fc00040218066 0x4aa010c021005a 0x84000802d09fa) (w 0xb4032803901a6 0x602d8fad1052 0x1ba2010c3650db1 0xd3c3868285048a)) (w 0xfb416380d50242 0x2f4430b8993060a 0xd94093861503a2 0x5b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,968343195560345672),(2,8043685736430227832977),(3,109959619199048),(4,76775312950215533927800967),(5,2089172),(9,109957605818432),(10,72846340961481333920702609),(11,2089175),(12,1013419872153501750),(13,712789),(14,8301940103979037360182),(16,65289926931155452428738601),(17,1736830),(18,79171347095577),(19,132506252427470),(20,12953264180),(21,27203708975708465048649732),(22,2576143349365575092878768225984536),(23,72846562322417915956723764),(30,10201260056),(31,2576138397605417946854069002158124),(33,69826572050473),(36,574460400068223070638363279400),(37,7859177766594483224617),(38,14363033726),(39,110510717607976),(40,100609676443673),(41,76775645023141756283838665),(43,609133602681357538039763304520),(46,16175079629),(51,7932969247590541787283),(58,1035951616199131208),(61,80274080735272),(67,314466089123084599865100148740),(68,110510717673609),(69,84121834528808),(72,900781502957617206),(74,110510650499112),(75,110511187370024),(76,1744983),(84,869299194036363304),(85,9076766458802043297844),(87,8412152194057900466201),(90,77380144826435018595885209),(98,7859132685512864088088),(102,77380144826431169566941360),(120,84122639949876),(122,132506520821832),(123,123709488275657),(124,117107988783156),(126,10268876852),(128,84122639835188),(131,97867273379892),(134,117107988668468),(137,454903699236659205),(142,1152983631376392225),(147,4685968447310448222249),(171,1031448024693006549),(176,65288783404191010264350866),(178,46734143332357),(194,112710210715793),(199,15101075511),(202,72845197092194933309243432),(216,95118829191208),(219,90718635196456),(222,4706083593995028985776418560475268),(223,1085473625417711668),(224,101165338615860),(226,1026915284114505769),(227,65289853491010213759819911),(237,1032278),(240,1753300),(242,96218475716648),(246,127004801294376),(250,819750800901324841),(252,574473698252265853157117050920),(262,10268180532),(267,574473397053909693417846382644),(268,6789194543930004275240),(272,8560118009300832550952),(273,4169319985165457760281),(285,34156212976071755363057680),(289,1013431976379097233),(292,9076766462650870865972),(295,123709488275508),(306,15435874391),(311,122407318197095717618630660),(312,118211795779636),(313,40134657646597),(317,571992889958408224),(334,106114751782952),(345,132504104607784),(349,2271810629665761341916591599796233),(358,12282388532),(359,12550823988),(360,12013690932),(366,4685968437415044980791),(373,101167016476724),(375,828760198978109492),(376,97867541938228),(377,101166076821556),(380,87),(397,101717106917416),(398,101717107744820),(404,101715093651496),(406,8560320698773867495464),(409,864792845495762985),(415,69820151992624458739548185),(421,10268844165),(440,106115287646248),(441,14295695412),(450,9445746395516646293705),(456,508967235394977837),(460,70126220505421030774784055),(461,79169199546393),(465,9445602264932789157928),(467,8449577165794013380660),(469,7583801389),(472,572019281995767849),(473,125905154768936),(478,14499523692989178331142),(484,7895855035226115022873),(494,132506789158952),(506,572019281995743270),(513,8781695141206379520040),(529,609136927743874817037295599753),(530,1080994217998942356),(533,106115288719412),(541,101167016386612),(542,224306412503116),(551,132506252468439),(567,828752501658509364),(569,12952436760),(570,828746453001601064),(574,123709285892160),(579,100615582810164),(580,123709689569481),(591,17181843630),(595,1130522268155822230),(613,8449577176790337634356),(614,8523427196324475748404),(617,572019281593229374),(622,9261238420729274294334),(623,463926289104052231),(625,116560447070262),(641,117661972742198),(642,117661972824128),(658,1842012383460196377),(659,35738289020960),(673,3542202753600629358668),(675,572017630178107414),(681,13221199957),(691,1040457422434017446),(692,137454054793377),(716,15100993600),(733,8302007728900203085969),(742,128108608659496),(745,128108608430120),(747,132506789388328),(748,128108474212392),(750,828762947018973236),(757,69826370822199),(758,9076694401206528942132),(764,1013432526134952140),(775,27204004132632391682940934),(789,4685981958108659130390),(802,4685981937217938071569),(807,572019282331312175),(811,4685981958109330333737),(822,7379382232158222712856),(825,2576145825246096493595024995975200),(840,8255217732),(843,69218419628781467808890904),(850,1753301),(882,132506252402833),(885,218254266122244),(887,213858904293420),(890,224851335888900),(905,414377900197355526),(906,3350807),(913,1933539),(914,7932928714642998607924),(919,3252517),(924,3252519),(929,62129655259177),(946,3800358072196287201305),(955,9445818456958974992544),(964,3285319),(971,15052948535398095282194),(978,101167016222772),(994,70126220870269782511984775),(997,508959540827103280),(1038,65289927034751441219412030),(1054,8523395679932774555780),(1061,572024230267854903),(1063,382848304423444505),(1069,553996086185402441),(1116,12027736550504854528068),(1119,628946084029577262529404018841),(1121,70126147164364328548991125),(1123,69825498677327),(1131,572024230469492798),(1133,572017629976780822),(1139,314466089934835922396606816260),(1148,508963389318815791),(1152,609136323133165821067375706160),(1153,977365238222078024),(1156,8449437548705657290792),(1164,16107044951),(1165,14905261975772955222054),(1168,8449622213886123122823),(1169,572024229194113079),(1174,139652204838999),(1181,8302003219252859297939),(1182,17181843685),(1184,3320765255823988736044),(1186,12349235252),(1187,123709488275604),(1189,15101075640),(1191,101167352021044),(1193,1031425480005681192),(1194,125904349462568),(1196,17181843661),(1198,571992890495336480),(1204,10805780576),(1205,968374534258720808),(1213,572019281996005438),(1215,106115154214964),(1216,117107988676660),(1218,84122774044758),(1219,118211795820596),(1220,101167351889972),(1221,10000318516),(1224,968358592548855860),(1225,571992890495352870),(1227,1031425481684066356),(1230,33854018585810625662386222),(1232,38387195238940657437827113),(1234,1153053461304311956),(1236,135802035404852),(1242,12282175540),(1249,101166076862516),(1257,1031386441974095889),(1281,76775645023141755612676297),(1284,11879194734),(1304,328789163828887577),(1309,139650863194285),(1313,16175079637),(1314,1040455223679312073),(1321,60480052568102),(1328,7969822193993922060423),(1338,105011884277854),(1355,4685981958111276490793),(1356,508942496181723153),(1359,13221044232),(1377,17248952384),(1379,56631627399206),(1380,1933435),(1400,27203708975708466122588185),(1420,69825498669118),(1425,1933491),(1435,69825297129531),(1441,3394583758416937795588),(1443,572010485097603104),(1444,4021840617514677665836),(1449,40134926139417),(1452,34088551653395),(1461,274751466596843564),(1462,53332018831392),(1465,69825498570784),(1470,69826572566622),(1471,69822679752751),(1472,454910296507883545),(1485,441397847553171511),(1493,900775456515891225),(1507,22542136057861),(1511,1071983720276877513),(1512,4685936903971114770473),(1515,56631425687559),(1524,17181614132),(1533,1819489987478298665),(1535,247720521641435143),(1547,7969961829224622252167),(1559,1824027674583752780),(1560,1783495277937418316),(1567,574473094970082798742581878982),(1573,123705863905296),(1575,40136738021393),(1576,436892599463739424),(1600,55531511914569),(1616,16779092141),(1625,1819489987813892140),(1628,125908511531209),(1641,9445818456959444771017),(1659,436884902143926289),(1662,1085495068914892964),(1665,118211795853513),(1668,14430150809),(1680,571992890830938160),(1685,571992890495352854),(1690,16174915777),(1704,16175112417),(1722,117108257234996),(1737,8302034750497363517593),(1743,572010484829003801),(1771,2097371),(1776,33539064520742),(1784,6644531285),(1795,88255274414892394825711620),(1804,4169459611598991245388),(1828,14905261978522136944672),(1844,13503521126143398363185),(1851,9076870067985174806567),(1863,53332488167441),(1875,4685909891719199383577),(1879,572008833883758630),(1883,4685936913316963606569),(1892,436884902143983641),(1907,17531453733450004876681220),(1925,508942496182009897),(1938,572019281995808830),(1957,1639370194458222636),(2000,69825297080375),(2006,1736791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696955 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2fa2018cd090d49 0x1c8c67e40338dc6 0x41d985f50bae 0x151c087881c806b) (w 0xdca01bc60b06ca 0x2604484403986e2 0xca01dc31b12d6 0x401940418ab6)) (q (w 0x41c38017049e 0x102022c0350067 0x400b80390002 0xe60c78822802f) (w 0x11401a80171056 0x2084000803a802f 0x200a00bc6a5002e 0x71c012403b8062))) (q (q (w 0x340c1e684cb09ea 0x239c54b40258002 0x9441240418c56 0x1d43448056804b) (w 0x13cc01b80f902ae 0x222c4428013128e 0x3d401280031972 0x400b84b90076)) (q (w 0x132c27a8c168007 0x12ac2c1880d018a 0x14404840138002 0x4c65c88610c7a) (w 0x4e00080030062 0x21c44bf810d074d 0x2224009888b0762 0x32e400384cd10c2)))) (q (q (q (w 0x400b80990006 0xbd41c3804a8007 0x2a7c13840078002 0xc01d80710002) (w 0x2552001c6a5002e 0x423940138002 0x96000820c802f 0xc63b282730081)) (q (w 0xee0008d75090d 0x22c0fc40419006 0xca44014045801e 0x216c70c404b8002) (w 0x156269860b11ae 0x200c000804b12a5 0x15e010882e8097 0xbc3048ac91095))) (q (q (w 0x48438a878c805f 0x169c1648bd707e6 0x2f444c983050c2a 0xd940e88127005a) (w 0xbc31e882f005b 0x76c00080030bea 0x270a017c04b1042 0xbc414405b8002)) (q (w 0x13f445f8056805f 0x200c0ed80030016 0x15e414802f0096 0x240202fc003104d) (w 0x1a241d78de10392 0x20bc5a48b6b0afe 0x3c2c26987430756 0x20c402180550522))))) (q (q (q (q (w 0xd9458c8583104a 0xbc02b805f0002 0x4741ca40438096 0x10c0ed40559e16) (w 0xd9414880548087 0x12c021804d1142 0xbc001800b0dc6 0x94410855b070e)) (q (w 0x14fc70c402f9006 0x16c2021c60b152e 0x12e30581d11be2 0xd9475b839904c9) (w 0x140c4d082650b92 0x4c49684d10006 0x13601780030016 0x34847d083ab16d5))) (q (q (w 0x24641488eaf0396 0x24b4000853d06ca 0xbc026801309c6 0xbc01e80030016) (w 0x134401485048027 0xbc40180010006 0x3a9c44c40138026 0x21ba014c01b0016)) (q (w 0xa600580291b3e 0x17ac0e88b731cd1 0x5f44ae8bfb1236 0x9bc0ed802f8fb2) (w 0x18f40be8bff178e 0x4c0018029006a 0x182c14c40359042 0x1d540a281dd00c6)))) (q (q (q (w 0x30c461787390dd6 0x2dac7d085eb1bc2 0x159400082390a56 0xe4c5ac8b7f022a) (w 0x5f41b2895d027e 0x13602f81db007b 0x5f44ae8291005d 0x3b241d58cb2805f)) (q (w 0x392401788b70522 0x1345ff8bc704de 0x20840be80030016 0xc0098029006a) (w 0xa4561893c8053 0xd60018022805f 0x15845b6853f1685 0x512026cbc717fe))) (q (q (w 0x1ec02384230792 0x176410c850f00b2 0x156c02481e50b9a 0x41d980030276) (w 0x3284119829d1316 0x19e433f82d1059e 0xdc417982eb1352 0x41d9801b1046)) (q (w 0x280c22f8af0808f 0x2c5e38087104a 0x12629585290006 0x280c304845f1c31) (w 0xaa02ac583179e 0x106c5be816508c6 0x157402a882500e2 0x2c0f0882f0092)))))) (q (q (q (q (q (w 0x14a429580430006 0x10f2015c8310b06 0x12021cb470a4a 0x191c0fa8279001a) (w 0x159c30486330886 0x20944178bcf1406 0x1fac0f0884f0096 0x11c01588311d1e)) (q (w 0xbc02f80030016 0x1f12002c0130052 0x11c431981f50aa6 0x2f3c50185670b96) (w 0x7840258825105e 0x11c0158e8f0fd6 0xbc02f80030016 0x381a006c0130052))) (q (q (w 0x386439786091cee 0x30c41f0857f0d12 0xc441781650a72 0x1c42af841b118e) (w 0x5dc0f08005001a 0x11c0158831009a 0xc02f8029005e 0x20cc00085830026)) (q (w 0x1641080030016 0x4001821705e5 0x270c07e81608017 0x4177400d8002) (w 0xa6000842a8027 0xbca015c00105e1 0x4078402f8002 0x11e00080f88063)))) (q (q (q (w 0x432024c0010201 0x4166404b8002 0x156000894e809b 0x2ba02bc00116d5) (w 0x43d240598002 0x18e000898680c3 0x265a032c0011321 0x44da40698002)) (q (w 0x1b6000898880d7 0x1a5a037c0011315 0x44a240738002 0x1de000824e80eb) (w 0x17b203cc0010e49 0x40df407b8002 0x1fe000837280fb 0x3f2040c0010639))) (q (q (w 0x421d40838002 0x21e000832c810b 0xca2045c0010765 0x41b8408d8002) (w 0x1460008050811f 0x6da048c0010381 0x418d40938002 0x27600081b08137)) (q (w 0x11ba04fc0010155 0x41d340a18002 0x29600084748147 0x1772053c0010745) (w 0x44b540ab8002 0x2be0008106815b 0x112000c0010491 0x23405085d91242))))) (q (q (q (q (w 0x1441540458116 0x2342e6800a8143 0x17e441e400b8116 0x20c27d834b030a) (w 0x144c35d40b18b76 0x354405040b38d26 0x2e600181e0816f 0x20c205dc0390141)) (q (w 0x8f402b40b7816e 0x2f6104820b0396 0x28427d80371129 0x2a05fc003016e) (w 0x203c23e80bf00a6 0x1ab405b863d0006 0xdc40b40bf8142 0x2dc039804509f2))) (q (q (w 0xda022c0a1031e 0x134440688711206 0x19047a584bc80e7 0x250437783af0f8e) (w 0x198434983e503ae 0xe4446b8f2507ea 0x30630585eb06ca 0x63c2c180730072)) (q (w 0x2fc05b80450142 0xaa022c82f000a 0x16fc0e48993057e 0xeb440582dd0c12) (w 0x173404388c30016 0x1142bf868900a6 0x1ab405b863d0006 0x2fc050818f0116)))) (q (q (q (w 0xae01b882e8017 0x30401f403789f2 0xfd41c8882703ae 0x182c001858306ca) (w 0xef43d8403f816e 0x16bc23085430a8a 0x45432f86610d26 0x236c35c8b5912f6)) (q (w 0xfc05d40458c16 0x105201fc82f09a2 0x1a2430485bd07c2 0x151c2f58ee680e7) (w 0xd9432780730722 0x179400588250072 0x115c1ed8011075a 0x14c001808b0b3a))) (q (q (w 0x2dc31e80a10d5a 0xfc2bf85cd010e 0x4602988248017 0x2dc31e80a10d5a) (w 0x3c15f80ae80a7 0x43c094812d1a56 0x1ce27d808302b2 0x312c3f584fb0161)) (q (w 0x2dc050803f13a6 0xfc02988030016 0x2dc31e801080a7 0x2cdc3e587128023) (w 0x28c411180bd039e 0x3c2c413801100e2 0x28435680050006 0x14c05b829106ca))))))) (q (q (q (q (q (q (w 0x2e405d800b007e 0x1ac001c821006a 0x1600180511006 0x208a005c01b00bd) (w 0x1a40514005800a 0x13441480050052 0x200a001c00b0006 0x52002c8291a12)) (q (w 0x14413400b8b9e 0x209408986f4800b 0x17ac03187970b5a 0x15ec02b8de11736) (w 0x2c645bf8b59105e 0x45476483930472 0x5f44168365027e 0x164410833f0006))) (q (q (w 0x208c41488270006 0x102002c82b000a 0x4a008c82700a2 0x12009c04b0126) (w 0x11c03640118022 0x4e0568013001e 0x202a00ac04d0136 0x21d401d801500b2)) (q (w 0x14008887310ee 0x2440de40058006 0x25c27e808d014a 0x164a008c3dd0006) (w 0x2140cc8b230bca 0x6e41283b500b6 0x23441684b90022 0x17aa008c8030006)))) (q (q (q (w 0x314413d8057133a 0xd941c9852716da 0x157434886ba8053 0xed41b280291902) (w 0x2c4128003105a 0x33dc01687eb105e 0x20841b28b190022 0x2e00288031062)) (q (w 0x15143da87891171 0x1a44491884b08ce 0x461da83650166 0xaa005c00b1055) (w 0x6c35684fd0012 0x20b40528091001e 0x2692004c003011a 0xe540bb863d0106))) (q (q (w 0x2400183650522 0x2c356863d0dc6 0x264108803000a 0xc02c803d1041) (w 0x2dfc15d81448017 0xd945ac895d0a4e 0x24005882a8037 0x10a002c823000a)) (q (w 0x2629f852b0aba 0xbc1a4809d0465 0x294007803100ca 0xa603588028017) (w 0x712015c0031059 0x1b402480551476 0xc34680810002 0x140288028805b))))) (q (q (q (q (w 0x652002c8291046 0x1b740534029811e 0x24c01740318566 0x1340094035801e) (w 0x23c03f4013811e 0x1bc01a403b800a 0xee01d8826806b 0x2740498067001d)) (q (w 0x5a01ec0ad011e 0xec002803f80b2 0x2b1a01dc82b0006 0x882020c6150c1e) (w 0x100c0f686091412 0x5c00240438ba6 0x2db40208a52802f 0x5dc0e48b1909be))) (q (q (w 0xc403e802906ba 0x23c03a804f0822 0x17ac0bd823a8053 0x20c4305867311f2) (w 0x10441c3857b0052 0x332014c003105a 0xacc36e8d351bae 0xd404780428063)) (q (w 0xa441780311062 0x140478075009e 0x29d2014c03b002e 0x1fac00480a90d22) (w 0x20941da8c4f0986 0xa4001808f105a 0x26002803b002e 0x2b401e806f005d)))) (q (q (q (w 0x14004808f1042 0xc01f40099056 0x20a400480051056 0x404f800a800b) (w 0x2640024001815a 0x334a002c0051f5a 0x27c24f40098db6 0x2e34680050db6)) (q (w 0x290c4508d091031 0x6240064017800a 0x1427d808d00ea 0x2d4013400d9006) (w 0x20c436d8dd7105e 0x200c00284fb0042 0x2082006c829001a 0x1a34000400b8016))) (q (q (w 0x6046800b10da 0x664007893b0cd9 0x203c02e805500c2 0x26c0568005009a) (w 0xac00088191012 0x2c016886c8003 0x440183870d5a 0x9400b8829001a)) (q (w 0x113c00440019006 0x1dc0024009800a 0x6c372839a8017 0x140008009104a) (w 0xffc02e8c3e8013 0x124c27c80f70b9e 0x844178003000a 0x36002800909f2)))))) (q (q (q (q (w 0x340058bab104d 0x2601580010012 0x400480511041 0x2e00280390013) (w 0x36439801510bd 0x3441380131041 0x1ddc0bb8b52801b 0x3441186e1104e)) (q (w 0x4002801d0032 0x252a006c00b0012 0xe12009c823011e 0x560028dd712b2) (w 0x1b6c00a8b810031 0x34002802b0026 0x20a400080090016 0x195c000c2f91062))) (q (q (w 0x248c1d686908013 0x2e0448535085a 0x7c354898509b9 0x20c0398175084a) (w 0x431e855b12d2 0xd94002882909f6 0xe41088030006 0x364c253856914c1)) (q (w 0x1e4024807b001e 0x1a34097806d0156 0x20a4040800509f6 0x10ca001c8030006) (w 0x125404a83ff0ba6 0x400284f9006e 0x3600086450fd6 0x3e000863d0065)))) (q (q (q (w 0x3c4138045105d 0x41b280050ab6 0x4426140138006 0x461da80050ab6) (w 0x16940078827104a 0xc015800d0026 0x1d4005400d9042 0x1427c87eb0486)) (q (w 0x141ff8a450912 0x1c00888268017 0x2a64417800b104a 0x41b280090056) (w 0xc09d800d0666 0xa000c821070e 0x6414800100a2 0x166441080050072))) (q (w 0x617c8001000a 0x4011809903b6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h40 h44 h52 h58 h59 h60 h62 h64 h79 h94 h110 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3917,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1800,(R u126 Z2797 126)⟩,⟨⟨Z176,Z4103,Z176,Z176⟩,Z1190,Z2043,(R (R u121 Z2945 121) u122 122)⟩,⟨Z499,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2262,Z3359⟩,⟨(R (R Z798 u14 14) u15 15),Z1597,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3965 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,Z1849,(R Z2832 u53 53)⟩,⟨⟨(R u78 Z284 78),Z4129,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1215,(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨(R Z534 u15 15),Z1426,(R u101 Z2317 101),Z3470⟩,⟨Z898,(R Z1653 u94 94),(R Z2592 u122 122),Z3706⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R (R (R (R Z2880 u40 40) u52 52) u64 64) u184 184)⟩,⟨(R (R Z376 u40 40) u136 136),(R u57 Z1239 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3251⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2394,Z3517⟩,⟨Z929,(R Z1734 u33 33),Z2643,Z3769⟩⟩,⟨⟨⟨Z151,Z4053,Z151,Z151⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨(R u65 Z441 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3310⟩,⟨Z617,Z1557,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3599⟩,⟨(R Z962 u17 17),Z1765,(R Z2698 u124 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1810,Z2806⟩,⟨⟨Z180,Z4107,Z180,Z180⟩,Z1195,Z2048,(R u121 Z3039 121)⟩,⟨(R u78 Z503 78),Z1373,(R Z2272 u124 124),Z3384⟩,⟨(R u78 Z816 78),Z1608,Z2551,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3971 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1859,Z2840⟩,⟨⟨(R u78 Z291 78),Z4137,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1220,(R Z2086 u33 33),(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩,⟨Z542,Z1434,Z2330,Z3475⟩,⟨Z903,Z1657,Z2607,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u37 Z1910 37),(R (R (R (R Z2885 u40 40) u52 52) u64 64) u184 184)⟩,⟨Z402,(R u57 Z1251 57),(R (R Z2166 u110 110) u122 122),Z3259⟩,⟨Z594,(R u85 Z1487 85),(R Z2408 u15 15),Z3524⟩,⟨Z936,Z1750,Z2674,Z3811⟩⟩,⟨⟨⟨Z157,Z4057,Z157,Z157⟩,(R u85 Z1159 85),(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨(R u65 Z449 65),Z1328,Z2218,Z3319⟩,⟨(R (R Z670 u69 69) u79 79),Z1566,Z2471,Z3604⟩,⟨Z970,Z1773,Z2766,Z3895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z1027,Z1818,Z2814⟩,⟨⟨Z184,Z4115,Z184,Z184⟩,Z1200,Z2052,Z3105⟩,⟨Z515,Z1390,Z2276,Z3427⟩,⟨Z820,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3977 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z1868,Z2850⟩,⟨⟨Z332,Z4147,Z332,Z332⟩,Z1225,(R u121 Z2102 121),Z3226⟩,⟨Z554,(R Z1444 u124 124),(R (R Z2354 u14 14) u62 62),Z3495⟩,⟨Z920,Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R (R Z1931 u40 40) u166 166),Z2897⟩,⟨Z406,(R u121 Z1271 121),Z2170,(R u126 Z3292 126)⟩,⟨Z605,(R Z1496 u94 94),Z2414,Z3547⟩,⟨Z945,Z1754,Z2680,Z3817⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨Z488,(R (R Z1339 u94 94) u122 122),Z2222,Z3325⟩,⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z1577 u15 15),(R Z2484 u110 110),Z3610⟩,⟨Z981,Z1785,(R (R Z2777 u53 53) u62 62),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3936,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1036,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2826⟩,⟨⟨Z189,Z4123,Z189,Z189⟩,Z1205,Z2057,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z522,Z1421,(R u37 Z2285 37),Z3445⟩,⟨Z883,Z1640,Z2586,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4019,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u37 Z1875 37),(R Z2856 u117 117)⟩,⟨(R (R Z352 u69 69) u79 79),Z1230,Z2117,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u79 79),(R u21 Z1449 21),Z2385,Z3501⟩,⟨Z924,Z1728,Z2630,Z3756⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2909⟩,⟨(R (R Z429 u10 10) u137 137),(R Z1282 u81 81),Z2188,Z3300⟩,⟨Z613,(R (R Z1525 u14 14) u62 62),(R Z2432 u79 79),Z3553⟩,⟨Z956,Z1758,Z2689,Z3824⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,Z1182,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨Z495,Z1353,Z2254,Z3351⟩,⟨Z794,Z1584,Z2488,Z3633⟩,⟨(R Z988 u81 81),Z1796,Z2792,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3919 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,Z1801,Z2798⟩,⟨⟨Z177,Z4104,Z177,Z177⟩,Z1191,Z2044,(R u121 Z3036 121)⟩,⟨Z500,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2264,Z3372⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1600 u79 79),Z2541,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3966 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,Z1854,Z2837⟩,⟨⟨Z285,Z4132,Z285,Z285⟩,Z1216,(R u57 Z2074 57),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨(R Z537 u15 15),Z1428,(R u101 Z2320 101),Z3471⟩,⟨Z899,(R Z1654 u94 94),(R Z2593 u122 122),Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1102 u150 150),(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z378 u40 40) u136 136),(R u57 Z1242 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3252⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1461 21),Z2399,Z3519⟩,⟨(R Z930 u81 81),(R Z1735 u33 33),Z2644,Z3773⟩⟩,⟨⟨⟨Z152,Z4054,Z152,Z152⟩,(R Z1154 u151 151),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨(R u65 Z443 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2201,(R Z3315 u124 124)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1558,(R (R (R (R Z2460 u40 40) u44 44) u64 64) u176 176),Z3601⟩,⟨Z967,Z1770,(R Z2699 u124 124),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1811,Z2811⟩,⟨⟨Z181,Z4110,Z181,Z181⟩,Z1196,Z2049,(R u121 Z3040 121)⟩,⟨(R u78 Z504 78),Z1384,(R Z2273 u124 124),Z3385⟩,⟨(R u78 Z817 78),Z1609,Z2560,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3972 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1865,Z2841⟩,⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R u121 Z2093 121),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩,⟨Z546,Z1437,Z2340,Z3488⟩,⟨(R Z904 u17 17),(R Z1658 u94 94),Z2610,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2886⟩,⟨Z403,(R Z1256 u17 17),(R Z2167 u122 122),Z3260⟩,⟨Z597,(R u85 Z1488 85),Z2409,Z3525⟩,⟨Z941,Z1751,Z2676,Z3813⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u85 Z1166 85),(R (R Z1983 u40 40) u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z450 65),(R (R Z1336 u94 94) u122 122),Z2219,Z3321⟩,⟨(R u78 Z702 78),Z1571,Z2478,Z3606⟩,⟨Z971,Z1774,Z2769,(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1029,Z1822,Z2815⟩,⟨⟨Z185,Z4116,Z185,Z185⟩,Z1201,Z2054,(R u57 Z3117 57)⟩,⟨Z516,Z1391,(R u37 Z2278 37),Z3428⟩,⟨Z821,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z87,(R (R Z3980 u15 15) u79 79),Z87,Z87⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1869,Z2851⟩,⟨⟨Z333,Z4150,Z333,Z333⟩,Z1226,(R u121 Z2106 121),Z3227⟩,⟨Z558,(R Z1445 u124 124),(R (R Z2355 u14 14) u62 62),Z3496⟩,⟨Z921,Z1725,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z2899⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),Z2181,(R u126 Z3293 126)⟩,⟨Z607,Z1501,Z2416,Z3548⟩,⟨Z946,Z1755,Z2683,Z3820⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u121 Z2938 121)⟩,⟨Z489,(R (R Z1340 u94 94) u122 122),Z2250,Z3326⟩,⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z1579 u15 15),(R Z2485 u110 110),Z3612⟩,⟨Z982,(R Z1787 u33 33),(R (R Z2778 u53 53) u62 62),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1037,(R (R (R (R Z1843 u40 40) u44 44) u52 52) u164 164),(R Z2827 u53 53)⟩,⟨⟨Z190,Z4124,Z190,Z190⟩,Z1206,Z2058,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z528,Z1422,(R u37 Z2287 37),Z3447⟩,⟨Z894,Z1641,(R Z2588 u122 122),Z3697⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R Z2858 u117 117)⟩,⟨Z353,Z1231,Z2122,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u21 Z1452 21),Z2387,Z3503⟩,⟨Z925,Z1729,Z2639,Z3757⟩⟩,⟨⟨⟨Z146,Z4046,Z146,Z146⟩,(R u21 Z1141 21),(R u101 Z1941 101),Z2910⟩,⟨(R u65 Z434 65),Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 Z3304 126)⟩,⟨Z614,(R (R Z1526 u14 14) u62 62),Z2435,Z3557⟩,⟨(R Z957 u17 17),(R Z1760 u97 97),Z2692,Z3825⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,Z1187,(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨(R u78 Z496 78),Z1355,Z2256,Z3352⟩,⟨Z795,Z1586,(R u57 Z2490 57),Z3635⟩,⟨Z989,Z1797,(R u126 Z2793 126),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1808,(R u126 Z2799 126)⟩,⟨⟨Z178,Z4105,Z178,Z178⟩,Z1193,Z2045,(R u121 Z3037 121)⟩,⟨Z501,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2267,Z3373⟩,⟨(R u78 Z814 78),(R Z1603 u79 79),Z2547,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3969 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z1855,Z2838⟩,⟨⟨(R u78 Z287 78),Z4133,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1217,(R u57 Z2076 57),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨(R Z538 u15 15),Z1431,(R u101 Z2322 101),Z3472⟩,⟨Z900,(R Z1655 u94 94),Z2594,Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2882 u40 40) u52 52) u184 184)⟩,⟨Z400,(R u57 Z1245 57),Z2152,Z3257⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u21 Z1462 21),(R Z2404 u15 15),Z3521⟩,⟨(R Z932 u81 81),(R Z1737 u33 33),Z2645,Z3774⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,(R u85 Z1156 85),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨(R u65 Z446 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2211,Z3317⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1560,(R (R (R (R Z2461 u40 40) u44 44) u64 64) u176 176),Z3602⟩,⟨Z968,Z1771,Z2753,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R Z1813 u97 97),Z2812⟩,⟨⟨Z182,Z4113,Z182,Z182⟩,Z1197,Z2050,(R u121 Z3041 121)⟩,⟨Z505,Z1388,(R Z2274 u124 124),Z3424⟩,⟨(R u78 Z818 78),Z1614,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3973 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z1866,Z2842⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4141,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1222,(R u121 Z2096 121),Z3211⟩,⟨Z547,(R Z1442 u124 124),(R (R Z2352 u14 14) u62 62),Z3489⟩,⟨(R Z906 u17 17),Z1712,Z2613,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2887⟩,⟨Z404,(R u121 Z1265 121),(R (R Z2168 u110 110) u122 122),Z3262⟩,⟨Z603,(R u85 Z1490 85),Z2411,Z3545⟩,⟨Z943,Z1752,Z2677,Z3814⟩⟩,⟨⟨⟨Z159,Z4061,Z159,Z159⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨Z455,(R (R Z1337 u94 94) u122 122),Z2220,Z3322⟩,⟨(R u78 Z708 78),(R Z1574 u15 15),(R Z2482 u110 110),Z3608⟩,⟨Z972,Z1775,(R (R Z2774 u53 53) u62 62),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1030,(R (R (R (R Z1839 u40 40) u44 44) u52 52) u164 164),Z2823⟩,⟨⟨Z186,Z4117,Z186,Z186⟩,Z1202,Z2055,(R u57 Z3118 57)⟩,⟨Z520,Z1392,(R u37 Z2281 37),Z3430⟩,⟨Z822,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3666⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1076,Z1870,(R Z2853 u117 117)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4153,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1227,(R u121 Z2109 121),Z3231⟩,⟨(R Z559 u79 79),(R Z1446 u124 124),Z2382,Z3498⟩,⟨Z922,Z1726,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2907⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),Z2183,(R u126 Z3294 126)⟩,⟨Z609,Z1511,Z2420,Z3550⟩,⟨Z953,Z1756,Z2685,Z3821⟩⟩,⟨⟨⟨Z163,Z4069,Z163,Z163⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨(R u78 Z491 78),Z1341,Z2251,Z3327⟩,⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z1580,Z2486,Z3613⟩,⟨(R Z983 u81 81),(R Z1788 u33 33),(R u126 Z2790 126),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3963 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R (R (R (R Z1844 u40 40) u44 44) u52 52) u164 164),(R Z2829 u53 53)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4125,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1213,Z2064,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z532,Z1423,(R Z2299 u173 173),Z3449⟩,⟨Z896,Z1650,(R Z2589 u122 122),Z3703⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859⟩,⟨Z370,Z1232,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z570,(R u21 Z1455 21),Z2388,Z3505⟩,⟨Z926,Z1730,Z2641,Z3765⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,(R u21 Z1142 21),(R Z1957 u110 110),Z2911⟩,⟨(R u65 Z437 65),Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 Z3305 126)⟩,⟨Z615,Z1553,Z2439,Z3560⟩,⟨(R Z959 u17 17),(R Z1761 u97 97),(R Z2694 u124 124),Z3854⟩⟩,⟨⟨⟨Z174,Z4075,Z174,Z174⟩,Z1188,Z2009,(R u121 Z2943 121)⟩,⟨(R u78 Z497 78),Z1358,Z2258,Z3353⟩,⟨Z796,Z1588,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3637⟩,⟨Z990,Z1798,(R u126 Z2794 126),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1809,(R Z2802 u117 117)⟩,⟨⟨Z179,Z4106,Z179,Z179⟩,Z1194,Z2046,(R u121 Z3038 121)⟩,⟨(R u78 Z502 78),Z1372,(R Z2270 u124 124),Z3378⟩,⟨(R u78 Z815 78),Z1606,Z2548,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3970 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),Z1858,Z2839⟩,⟨⟨(R u78 Z288 78),Z4134,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1219,(R u57 Z2080 57),(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩,⟨Z541,Z1432,(R Z2325 u110 110),Z3473⟩,⟨Z901,(R Z1656 u94 94),Z2606,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z1905,(R (R (R (R Z2884 u40 40) u52 52) u64 64) u184 184)⟩,⟨Z401,(R u57 Z1248 57),(R (R Z2164 u110 110) u122 122),Z3258⟩,⟨Z592,(R Z1470 u157 157),(R Z2406 u15 15),Z3522⟩,⟨(R Z934 u81 81),Z1749,Z2646,Z3810⟩⟩,⟨⟨⟨Z156,Z4056,Z156,Z156⟩,(R u85 Z1157 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨(R u65 Z447 65),Z1317,Z2217,Z3318⟩,⟨(R u78 Z651 78),Z1562,Z2467,Z3603⟩,⟨Z969,Z1772,Z2765,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3929,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1026,(R Z1814 u97 97),Z2813⟩,⟨⟨Z183,Z4114,Z183,Z183⟩,Z1199,Z2051,(R Z3050 u124 124)⟩,⟨Z512,Z1389,(R Z2275 u124 124),Z3425⟩,⟨(R u78 Z819 78),Z1620,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3974 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z1867,Z2849⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4144,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1223,(R u121 Z2100 121),Z3225⟩,⟨Z548,(R Z1443 u124 124),(R (R Z2353 u14 14) u62 62),Z3491⟩,⟨(R Z908 u17 17),Z1723,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1128 u94 94),(R u37 Z1914 37),Z2896⟩,⟨Z405,(R u121 Z1268 121),(R (R Z2169 u110 110) u122 122),Z3263⟩,⟨Z604,(R u85 Z1493 85),Z2413,Z3546⟩,⟨Z944,Z1753,Z2679,Z3816⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨(R u78 Z486 78),(R Z1338 u122 122),Z2221,Z3323⟩,⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z1575,(R Z2483 u110 110),Z3609⟩,⟨Z980,Z1782,(R (R Z2775 u53 53) u62 62),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1031,(R (R (R Z1840 u40 40) u44 44) u164 164),Z2824⟩,⟨⟨Z187,Z4120,Z187,Z187⟩,Z1203,Z2056,(R (R Z3129 u53 53) u62 62)⟩,⟨Z521,Z1393,(R u37 Z2284 37),Z3443⟩,⟨Z823,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2583,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4018,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u37 Z1873 37),(R Z2855 u117 117)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4164,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1228,(R Z2112 u97 97),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z560 u79 79),Z1447,Z2383,Z3500⟩,⟨Z923,Z1727,Z2627,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2908⟩,⟨(R u1 Z421 1),(R u121 Z1280 121),Z2185,Z3298⟩,⟨Z612,(R (R Z1524 u14 14) u62 62),Z2425,Z3551⟩,⟨Z954,Z1757,Z2686,Z3823⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,Z1180,(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨(R u78 Z492 78),Z1352,Z2253,Z3328⟩,⟨Z777,Z1583,(R Z2487 u110 110),Z3632⟩,⟨(R Z985 u81 81),(R Z1791 u33 33),Z2791,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3964 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1039,Z1845,(R Z2830 u53 53)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4126,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1214,(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨(R Z533 u15 15),Z1425,(R u101 Z2313 101),Z3469⟩,⟨Z897,Z1651,(R Z2591 u122 122),Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2863⟩,⟨(R (R Z375 u40 40) u136 136),Z1235,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3247⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2390,Z3506⟩,⟨Z927,Z1732,Z2642,Z3767⟩⟩,⟨⟨⟨Z150,Z4050,Z150,Z150⟩,(R u21 Z1143 21),Z1958,(R u57 Z2923 57)⟩,⟨(R u65 Z440 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 Z3306 126)⟩,⟨Z616,Z1554,(R (R (R (R Z2456 u40 40) u44 44) u64 64) u176 176),Z3598⟩,⟨(R Z960 u17 17),(R Z1763 u97 97),(R Z2695 u124 124),Z3866⟩⟩,⟨⟨⟨Z175,Z4078,Z175,Z175⟩,Z1189,Z2042,(R u121 Z2944 121)⟩,⟨(R u78 Z498 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2260,Z3357⟩,⟨Z797,Z1592,(R u121 Z2516 121),Z3639⟩,⟨Z992,Z1799,(R u126 Z2796 126),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
