import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2612076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1573027) (lf 57349) (lf 57349)) (lf 1384489) (lf 14564335815) (lf 9076870067985174806694)) (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 14966972559) (lf 1859795)) (node (lf 12147957909) (lf 1107986675349635222) (lf 123709622509781) (lf 141304291885248)) (node (lf 2214780943) (lf 106115691421873) (lf 8523620447) (lf 3162443))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 876623) (lf 1958123)) (node (node (lf 113811198713999) (lf 139652339056726) (lf 113811198713999) (lf 113811198713999)) (lf 3288703017) (lf 15101206673) (lf 114248139091603012690067514)) (node (lf 5838659603) (lf 4094124083) (lf 6376087635) (lf 3178773)) (node (lf 10805780625) (lf 9445602264933595545776) (lf 1144037465621479630) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 7315529805) (lf 8523735087)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 1744981) (lf 68726725247036)) (node (lf 17593863946260) (lf 68723570810925) (lf 68725987057749) (lf 3227943)) (node (lf 1466531) (lf 1459208065340948484) (lf 9445746397716005191840) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 1572971) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 5436465223) (lf 60480119504944)) (node (lf 29138736029715) (lf 101716973625493) (lf 52232641470535) (lf 69826371108926)) (node (lf 14698373275) (lf 139100905971885) (lf 15101305037) (lf 3277117)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 61029942616135) (lf 12886147096)))) (node (node (node (node (lf 286739) (lf 14227767331) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 14564237449) (lf 7047274537)) (node (node (lf 11342585993) (lf 117661971955796) (lf 11342585993) (lf 11342585993)) (lf 12819243183) (lf 5436465169) (lf 17114783975)) (node (lf 117110136316053) (lf 12416622761) (lf 123709622509721) (lf 3195139)) (node (lf 4228079639) (lf 141300197744825) (lf 69825364418639) (lf 3293515))) (node (node (node (lf 2483200005) (lf 12886278184) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 1679555) (lf 8389501005)) (node (node (lf 26939175854089) (lf 138553498501216) (lf 26939175854089) (lf 26939175854089)) (lf 106114751783057) (lf 6107603027) (lf 17114816731)) (node (lf 118207768879251) (lf 8254906427) (lf 16846135515) (lf 3293463)) (node (lf 15100813457) (lf 9445602263833815416992) (lf 53332689952801) (lf 3342691))) (node (node (node (lf 4764852231) (lf 123157382692916) (lf 4764852231) (lf 4764852231)) (lf 1532067) (lf 7315628109) (lf 140203773452463)) (node (lf 3422724115) (lf 12550824083) (lf 46734747664404) (lf 141304224653501)) (node (lf 88520954929301) (lf 12953559227) (lf 12839492374438441861196) (lf 3195179)) (node (lf 29139809902597) (lf 1745093) (lf 1859683) (lf 13087408144))) (node (node (node (lf 13745036271621) (lf 14227767363) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 6375989319) (lf 1007667)) (node (lf 46730922074117) (lf 828761849185206420) (lf 51682885550102) (lf 140203773386943)) (node (lf 12684845197) (lf 1564735) (lf 16980353237) (lf 3244351)) (node (lf 10846892702916925472774) (lf 15503909063) (lf 495453140528414790) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 972891882010476680) (lf 15638257833)) (node (node (lf 95117487743109) (lf 15772319828) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 6510223377) (lf 2023655)) (node (lf 117110136283269) (lf 12416524441) (lf 14564368537) (lf 3293443)) (node (lf 423372451980984334) (lf 106115557171377) (lf 123710025195735) (lf 3244369))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 1794255) (lf 16980484269)) (node (node (lf 44533509398537) (lf 138553901154406) (lf 44533509398537) (lf 44533509398537)) (lf 106114751733905) (lf 102157552558725185994768402) (lf 2072701)) (node (lf 14429642899) (lf 16845873339) (lf 14967070875) (lf 3244321)) (node (lf 123708011454609) (lf 680003) (lf 436900847076114464) (lf 3285391))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 15906513101) (lf 1144045712696787118)) (node (lf 12013707411) (lf 29140480991253) (lf 117112149942421) (lf 1153060609606779068)) (node (lf 101715631349909) (lf 16980091067) (lf 15101305051) (lf 3326251)) (node (lf 95119098552453) (lf 117111747289221) (lf 15637979301) (lf 126453501706256))) (node (node (node (lf 9740061023700435124228) (lf 15033172035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8707709976289488437388) (lf 14027448519) (lf 67076786634802)) (node (lf 10182981044251920580612) (lf 12819308695) (lf 135804250415303) (lf 9445881521099197104318)) (node (lf 846764701211852940) (lf 12953575611) (lf 53332690034775) (lf 3227973)) (node (lf 127005338443943) (lf 118211393151111) (lf 495452590436827174) (lf 15771828248)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 1044953874766004360) (lf 909419)) (node (node (lf 13758734477) (lf 126458199326806) (lf 13758734477) (lf 13758734477)) (lf 1450033) (lf 123709085573265) (lf 8389615707)) (node (lf 47830433718291) (lf 106115288604825) (lf 6376104027) (lf 3178761)) (node (lf 6509830169) (lf 141300197695665) (lf 140202833862863) (lf 3277149))) (node (node (node (lf 13221601413) (lf 15771959336) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 8523735143)) (node (node (lf 6493974569610265067656) (lf 17046683755) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 14698602707) (lf 68727664902236)) (node (lf 18143619768341) (lf 16845856923) (lf 53332555817045) (lf 3309861)) (node (lf 417827) (lf 1728707) (lf 123710025212065) (lf 3277179))) (node (node (node (lf 11208351879) (lf 14228652116) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 15906611405) (lf 7449747505)) (node (lf 14161207443) (lf 29140413874196) (lf 972894631594852500) (lf 69826438225983)) (node (lf 7969822186296669536392) (lf 12953559213) (lf 123709890928845) (lf 3309875)) (node (lf 11342749829) (lf 56630687948871) (lf 127558517031076) (lf 10200834072))) (node (node (node (lf 11342520455) (lf 876611) (lf 11342520455) (lf 11342520455)) (lf 3288719375) (lf 14966972615) (lf 2023603)) (node (lf 12147925139) (lf 16577257623) (lf 9076798002144061571222) (lf 141304359002305)) (node (lf 990895282853150860) (lf 140200686117039) (lf 69825498701911) (lf 3211591)) (node (lf 11745419399) (lf 14027382981) (lf 9076870068535266394310) (lf 11275624488))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 14564253833) (lf 1908841)) (node (node (lf 10268778629) (lf 16913031292) (lf 10268778629) (lf 10268778629)) (lf 7449600047) (lf 16040714383) (lf 1859763)) (node (lf 14295441557) (lf 1107989974287171734) (lf 14564384981) (lf 141304157438144)) (node (lf 4228128791) (lf 106115691421857) (lf 69825364451415) (lf 3195211))) (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 876635) (lf 1925347)) (node (node (lf 113261375783055) (lf 126458870415456) (lf 113261375783055) (lf 113261375783055)) (lf 3288670225) (lf 1008921229322190992) (lf 17114833147)) (node (lf 5838659591) (lf 4094124059) (lf 4501428942933745877018) (lf 3227925)) (node (lf 12953329817) (lf 9445602264933595545760) (lf 1843297) (lf 3195235))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 6241755205) (lf 69826438291535)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 51132995510293) (lf 141304224768237)) (node (lf 13745371906056) (lf 1423171021246464044) (lf 68725987057741) (lf 3309863)) (node (lf 1859747) (lf 14295867589) (lf 9445746397716005126304) (lf 92368640737296))) (node (node (node (lf 1122313) (lf 1925312) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 6376005711) (lf 59380607877168)) (node (lf 46730922074131) (lf 103915996881045) (lf 51682885648454) (lf 141304358887647)) (node (lf 119859250946194) (lf 16980091061) (lf 16980386013) (lf 3309885)) (node (lf 1368103) (lf 14430101703) (lf 61029808365639) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228414548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112224777) (lf 15638143185) (lf 860201)) (node (node (lf 11342651529) (lf 123159530176596) (lf 11342651529) (lf 11342651529)) (lf 11879702671) (lf 6510223437) (lf 17114783959)) (node (lf 12147925125) (lf 12416622745) (lf 14564384921) (lf 3227907)) (node (lf 6375858199) (lf 106115691323553) (lf 6376054863) (lf 3342667))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 1794253) (lf 8389500973)) (node (node (lf 44531361898505) (lf 139653010145376) (lf 44531361898505) (lf 44531361898505)) (lf 106114751766697) (lf 5704933395) (lf 17114816699)) (node (lf 10268893319) (lf 8254873627) (lf 14832853147) (lf 3244315)) (node (lf 15101075617) (lf 1597507) (lf 53332555735073) (lf 3195245))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 6241755149) (lf 1144045712696983758)) (node (lf 3422740499) (lf 1482805) (lf 50583239688212) (lf 139104127525053)) (node (lf 119307280507029) (lf 139101174472891) (lf 12839492372788973043788) (lf 3244331)) (node (lf 10773096719422698307588) (lf 14295801989) (lf 13060772241828601151522) (lf 116557896908816))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 12684992653) (lf 7449731143) (lf 811091)) (node (lf 46732801155093) (lf 846776247694688404) (lf 119311441748119) (lf 9445881521099734106334)) (node (lf 14832328845) (lf 8523341883) (lf 16980353229) (lf 3277119)) (node (lf 10847144907794593103878) (lf 14430036103) (lf 495453140528414758) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 1044949476048404616) (lf 1908905)) (node (node (lf 11611021453) (lf 138552693194836) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 12396644407632502292496) (lf 2023639)) (node (lf 7822230218758660702340) (lf 106115288703145) (lf 15101272217) (lf 3318163)) (node (lf 423372451980951566) (lf 106115557105825) (lf 140202833862875) (lf 3342673))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 876591) (lf 1925327) (lf 15906480301)) (node (node (lf 44533509529617) (lf 139653412798566) (lf 44533509529617) (lf 44533509529617)) (lf 864788446912544936) (lf 14430150867) (lf 68727732019261)) (node (lf 14429642887) (lf 12819325083) (lf 14698569883) (lf 3326241)) (node (lf 1335331) (lf 811075) (lf 53332622835744) (lf 3252619))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 14832738501) (lf 7449976937)) (node (lf 14161191059) (lf 33538661720085) (lf 121510599237781) (lf 1139548160517701820)) (node (lf 6789122479188201341064) (lf 106115557138605) (lf 139103053766869) (lf 3178801)) (node (lf 11611218085) (lf 13758931077) (lf 15906414757) (lf 15771762704))) (node (node (node (lf 9731907719) (lf 15033983072) (lf 9731907719) (lf 9731907719)) (lf 1433647) (lf 14966989007) (lf 2056439)) (node (lf 10268876947) (lf 12416508055) (lf 122609976533143) (lf 9445881518900173848766)) (node (lf 990879889287708812) (lf 140200686117051) (lf 69825498701915) (lf 3260741)) (node (lf 11342766215) (lf 127007486173319) (lf 131407277777063) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 647245) (lf 876643)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 15101206733) (lf 8389615675)) (node (lf 1677910023) (lf 864792845361676440) (lf 6241869907) (lf 3244301)) (node (lf 6509830161) (lf 141300197695649) (lf 140202699612375) (lf 3293533))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 1679437) (lf 7449927759)) (node (node (lf 7674566190327676371080) (lf 17047576702) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 14430134419) (lf 68727664902204)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 68725987057755) (lf 3326245)) (node (lf 811043) (lf 1859779) (lf 141302345474209) (lf 3342715))) (node (node (node (lf 11208417415) (lf 14362869846) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 15906480269) (lf 7315529777)) (node (lf 14161240211) (lf 32988905898004) (lf 990909030104334484) (lf 69827176546398)) (node (lf 7969822190145161576584) (lf 139101174472877) (lf 139103322218709) (lf 3178813)) (node (lf 12148121765) (lf 56630151012359) (lf 129757540286628) (lf 10939990040))) (node (node (node (lf 84122371432581) (lf 1925187) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 16040714439) (lf 2056419)) (node (lf 14295408787) (lf 855785096216887446) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 2214813719) (lf 17114325179) (lf 6510338135) (lf 3227975)) (node (lf 15503581351) (lf 14564253893) (lf 9076870068535266394278) (lf 12080021539))))) (node (node (node (node (node (lf 286725) (lf 1335363) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 15637995657) (lf 860263)) (node (node (lf 11342520453) (lf 17046683715) (lf 11342520453) (lf 11342520453)) (lf 4058562945784431820814) (lf 1712209) (lf 1728691)) (node (lf 99516071190661) (lf 1107989973884518550) (lf 119311441764505) (lf 3162371)) (node (lf 6375612439) (lf 141300197744829) (lf 6376087639) (lf 3244363))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 113261375774854) (lf 15033262176) (lf 113261375774854) (lf 113261375774854)) (lf 11215841098488869093392) (lf 1728595) (lf 16980599003)) (node (lf 10256777027746147745798) (lf 8254890043) (lf 14967087323) (lf 3277077)) (node (lf 15100813465) (lf 9445602264933595480224) (lf 53332690051153) (lf 3228003))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 7315497029) (lf 69826438291503)) (node (lf 1204243) (lf 1532083) (lf 50583239802948) (lf 141304224768221)) (node (lf 17593863946248) (lf 1423205656064114732) (lf 68725718556749) (lf 3326247)) (node (lf 1351717) (lf 1679557) (lf 9445746397715736690848) (lf 98965710602256))) (node (node (node (lf 13745036271623) (lf 16913006716) (lf 13745036271623) (lf 13745036271623)) (lf 12684992677) (lf 7449747535) (lf 1007715)) (node (lf 46732801122323) (lf 846777897163571364) (lf 51682885648406) (lf 141304358756543)) (node (lf 10805797013) (lf 16980091053) (lf 139103053717709) (lf 3326269)) (node (lf 56628003282983) (lf 15503843527) (lf 56631493189671) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 15638143113) (lf 1908967)) (node (node (lf 1207006484530044932) (lf 126458065109076) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040468655) (lf 53331750395921) (lf 2089207)) (node (lf 14295408773) (lf 12953526441) (lf 15101272277) (lf 3252619)) (node (lf 279240770828025870) (lf 141300197744817) (lf 8523604055) (lf 3178833))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 26940249612297) (lf 15435915366) (lf 26940249612297) (lf 26940249612297)) (lf 97318390276241) (lf 6107619411) (lf 16846119099)) (node (lf 118207768879239) (lf 12819341499) (lf 14967070931) (lf 3277083)) (node (lf 106113677861009) (lf 565315) (lf 53332622934096) (lf 3309933))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 14027432133) (lf 1144045712696983726)) (node (lf 3025491222364862709779) (lf 33538661834789) (lf 119311307530389) (lf 1153060609606910172)) (node (lf 119307817394327) (lf 12685107381) (lf 123709890978005) (lf 3260715)) (node (lf 10773132750418740527108) (lf 1613957) (lf 1892579) (lf 117657408552976))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 5302181903) (lf 811059)) (node (lf 46732801122309) (lf 846777897163456660) (lf 122610110881991) (lf 9445881521099734106302)) (node (lf 10805747853) (lf 8523341871) (lf 9298167940976811344076) (lf 3350935)) (node (lf 11745435815) (lf 15503777927) (lf 468430992672604198) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 1044953874094915720) (lf 1925227)) (node (node (lf 13758505101) (lf 139652204838996) (lf 13758505101) (lf 13758505101)) (lf 16040583343) (lf 15101206735) (lf 2056315)) (node (lf 1237015) (lf 106115288703129) (lf 1008925627905638552) (lf 3326211)) (node (lf 1318945) (lf 141300197728433) (lf 123710025162959) (lf 3195219))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 2951695233922430500872) (lf 16912449643) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 797232803100295312) (lf 14698586323) (lf 68727731888189)) (node (lf 963853893275631750) (lf 16845889723) (lf 9224371956933029675162) (lf 3178789)) (node (lf 303139) (lf 1614019) (lf 53332488618016) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1572931) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 15906480325) (lf 7449976913)) (node (lf 10403111059) (lf 32988906012708) (lf 990910679573217476) (lf 1153060608667254972)) (node (lf 7969714099905612644488) (lf 12953559221) (lf 14832853205) (lf 3211569)) (node (lf 99517145063557) (lf 14295801989) (lf 129757943185604) (lf 138548129792016))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 3288719399) (lf 16040730831) (lf 2023651)) (node (lf 99516071190675) (lf 12013854871) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 990895282853200020) (lf 12953575599) (lf 6510338139) (lf 3293509)) (node (lf 15503532199) (lf 127008023044231) (lf 135805324288167) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 745549) (lf 1007723)) (node (node (lf 3154255887) (lf 15772336214) (lf 3154255887) (lf 3154255887)) (lf 3288719401) (lf 14027432081) (lf 8523833435)) (node (lf 5838675991) (lf 1531963) (lf 8255152219) (lf 3211535)) (node (lf 53328528744465) (lf 141300197630113) (lf 140202699579599) (lf 3342685))) (node (node (node (lf 13221666949) (lf 139649252048936) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 5436448837) (lf 7449927727)) (node (node (lf 7674638247921714299016) (lf 139654889193596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289668610479358230546) (lf 14698569875) (lf 68727664771132)) (node (lf 18143619768329) (lf 1548349) (lf 68725718605909) (lf 3162407)) (node (lf 1351843) (lf 1613893) (lf 9445746397716005191888) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 15033958496) (lf 13355901063) (lf 13355901063)) (lf 3984766962290204639244) (lf 8707854109071898083468) (lf 60480388137040)) (node (lf 7748434236364146507923) (lf 99517816152213) (lf 990910679573102740) (lf 69827176546366)) (node (lf 7969822190145161560200) (lf 16980123837) (lf 15101305045) (lf 3195197)) (node (lf 11611185285) (lf 56630687883271) (lf 129757942939812) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 1597547) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 13893165199) (lf 2056403)) (node (lf 117110136283283) (lf 1107989974287270054) (lf 9076798002144061472918) (lf 141304224555201)) (node (lf 4228128795) (lf 17114325167) (lf 69825498701903) (lf 3293511)) (node (lf 15503515783) (lf 15637995717) (lf 9076843046387410583718) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 15638143173) (lf 7047274537)) (node (node (lf 10268844169) (lf 17047249022) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 6510223439) (lf 1126035161941164210)) (node (lf 117108257235077) (lf 12953526453) (lf 15101272279) (lf 3187075)) (node (lf 6375858209) (lf 106115691389105) (lf 8523604059) (lf 3260747))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 1695949) (lf 1941613)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 5839167571) (lf 16980598971)) (node (lf 10268893331) (lf 4228341811) (lf 14832853203) (lf 3293461)) (node (lf 12953329809) (lf 9445602264933327044768) (lf 53332690051105) (lf 3309923))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 5167947789) (lf 140203773452495)) (node (lf 1543675923) (lf 1466515) (lf 50583239802900) (lf 141304224653533)) (node (lf 17593863929864) (lf 106115557187765) (lf 12839366271999406669900) (lf 3162411)) (node (lf 29140078370853) (lf 13758931077) (lf 9445746396616225063072) (lf 12886081552))) (node (node (node (lf 22541666164743) (lf 17047224446) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 5436465167) (lf 1007699)) (node (lf 29138736029701) (lf 846777897163571348) (lf 47834259308566) (lf 140204578824383)) (node (lf 12684894363) (lf 9298023808194401697964) (lf 14832804045) (lf 3211583)) (node (lf 56627600613383) (lf 13893165191) (lf 61029808136231) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 9731940485) (lf 14227955796) (lf 9731940485) (lf 9731940485)) (lf 12819226791) (lf 5436448785) (lf 16577781975)) (node (lf 14295670933) (lf 12953526425) (lf 123709622493337) (lf 3260675)) (node (lf 423355958903881742) (lf 141300197744801) (lf 8523604047) (lf 3211601))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 876589) (lf 1695939) (lf 16980484301)) (node (node (lf 44532435656713) (lf 15772467302) (lf 44532435656713) (lf 44532435656713)) (lf 106114751766673) (lf 5839151123) (lf 9372081034554964132026)) (node (lf 14429659287) (lf 12685107355) (lf 16846151899) (lf 3326235)) (node (lf 123708011454617) (lf 581699) (lf 53332622934048) (lf 3342701))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 14832771277) (lf 1076488969238724782)) (node (lf 10134659219) (lf 33538661834773) (lf 121510330785941) (lf 1153060609606910140)) (node (lf 88520954912905) (lf 139100906021045) (lf 139103322218715) (lf 3309867)) (node (lf 99517413531813) (lf 14295867589) (lf 15638225061) (lf 123154966773776))) (node (node (node (lf 9739988966106397196292) (lf 14362894422) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218125) (lf 7449862223) (lf 679987)) (node (lf 10182836929063844724740) (lf 12819308711) (lf 122610110881943) (lf 9445881521099733975230)) (node (lf 14832279693) (lf 1432213954964701230) (lf 1826911) (lf 3178821)) (node (lf 96218610196615) (lf 127008023109831) (lf 495453140528185382) (lf 10201423896)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 1044953874766020744) (lf 893035)) (node (node (lf 13758472325) (lf 123159664394326) (lf 13758472325) (lf 13758472325)) (lf 16040452239) (lf 14027448465) (lf 8523849851)) (node (lf 1677910035) (lf 101716973658265) (lf 1794139) (lf 3350935)) (node (lf 2214797329) (lf 106115288670369) (lf 140202833862871) (lf 3178845))) (node (node (node (lf 11074117765) (lf 11275165736) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 1925339) (lf 1957999)) (node (node (lf 2951695242168969052172) (lf 16913358972) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1466419) (lf 14295916691) (lf 68726792364093)) (node (lf 1253401) (lf 12550824091) (lf 1810525) (lf 3260709)) (node (lf 319523) (lf 1630403) (lf 123710025212121) (lf 3219847))) (node (node (node (lf 10134610055) (lf 1597632) (lf 10134610055) (lf 10134610055)) (lf 4094009381) (lf 13758931085) (lf 7449976881)) (node (lf 12013723795) (lf 32988906012692) (lf 990910679573217428) (lf 2089087)) (node (lf 7969822190145161576596) (lf 139101174472885) (lf 16980353243) (lf 3277107)) (node (lf 12148088997) (lf 1630279) (lf 129757943185572) (lf 139647641436176))) (node (node (node (lf 10268778631) (lf 15436636262) (lf 10268778631) (lf 10268778631)) (lf 4228259887) (lf 14027448463) (lf 2023635)) (node (lf 117108257235091) (lf 12819161239) (lf 8191327264458147414166) (lf 141304359002337)) (node (lf 990895282450497676) (lf 17114341567) (lf 53332690001999) (lf 3342661)) (node (lf 127004935774343) (lf 8486466157489704943750) (lf 131407143297191) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 745551) (lf 1941739)) (node (node (lf 9961593105863934074886) (lf 138552827412566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941055115281) (lf 123709085556881) (lf 8523833403)) (node (lf 47830433718279) (lf 4228358203) (lf 6241869851) (lf 3244303)) (node (lf 1297089471455625232) (lf 7121298999747529801888) (lf 1008928926708973774) (lf 3318163))) (node (node (node (lf 13221798021) (lf 12886376500) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 6241787981) (lf 8523735119)) (node (lf 7674638256168252850316) (lf 1482931) (lf 8043744303020015894674) (lf 563017030879117372)) (node (lf 18143619751945) (lf 68723570860085) (lf 53332555767885) (lf 3211559)) (node (lf 1368227) (lf 46734412128261) (lf 8302034753247350751392) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 15436611686) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 1695823) (lf 60480388137008)) (node (lf 1220629) (lf 103916265447589) (lf 1761367) (lf 69827176415294)) (node (lf 1270064576834265106) (lf 12685058221) (lf 139103322218701) (lf 3244349)) (node (lf 12148056197) (lf 12027664488512300269574) (lf 1892455) (lf 98966247473176))) (node (node (node (lf 9731907717) (lf 1925315) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 16040845519) (lf 2056371)) (node (lf 10268876933) (lf 1107989974287270038) (lf 9076798001593970114710) (lf 141304291885280)) (node (lf 6375612443) (lf 1144019871287689390) (lf 6510338127) (lf 3342663)) (node (lf 8486285992611741450374) (lf 13356277897) (lf 9076870068535266164902) (lf 1572899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a350c61d0d41 0xc0a45fc3d90aee 0xbfa17dc2fb0cf2 0x7541764303857e) (w 0x1a5c36f48c18216 0x231625384e49187 0x231e132826702e1 0x232635c86670989)) (q (w 0xdce1b983790499 0x171a465c6670dbd 0x115c04d48cd8df6 0x23462bd84e8919f) (w 0xb9a469c0eb05ad 0x13d246ac355062a 0x17ea46bc68b0b3a 0x1b7246cc6790d06))) (q (q (w 0x75c17548db8c72 0x5e4197816291bb 0x19bc272417382e6 0x237e35186cc865f) (w 0x13e2470c4a7098d 0x19dc27e48e38d16 0x16541f184f789ee 0x4441e584d889fb)) (q (w 0x234608e88d091cb 0x239e18b83151051 0x2112474c1d70445 0x1be436848eb8a22) (w 0x1a8c36848ed8d46 0x23c61ab88ec91df 0x23ce28985111115 0x225a47ac6050cc1)))) (q (q (q (w 0x18247bc5130a16 0x184c414406187d6 0x23ee288885891f3 0x20a247ec6130ba9) (w 0x1f8247fc30f0622 0x240647f87dd061a 0xfa434781f50bf9 0x216c414885f1207)) (q (w 0x241e1f485fc920b 0x20a4482861110bd 0x24261f484fa920b 0x138c485c6670db5) (w 0x1f7418987e0921b 0xf0c26a490f91ce 0x244e289885c9223 0x1b3a48ac5131155))) (q (q (w 0xfac27b49178d46 0x246e37b88ee9233 0x93248ec67905cd 0xf0c26e491f8556) (w 0x248e36385d49243 0x249629b86270da5 0x209a389c7130e51 0x1ca6473883f0632)) (q (w 0x10943a7879f0f11 0x7cc18048e78472 0x24a616182e6924f 0x1b42495c3eb003d) (w 0x1c5c3a8492d86ae 0x1a3417f47518472 0x24c60f982fa925f 0x932499c2c705fd))))) (q (q (q (q (w 0x40c42249358d4e 0x15a426b49378202 0x105422684169273 0x24f612f824c9277) (w 0x17fa49fc2c7003d 0xd8c17345ff8d22 0x250e0f682fa9283 0x20fa1bdc37b0499)) (q (w 0x24aa4a2c849035e 0x6bc42c492b876e 0x6bc42d49479116 0x1a1427d4949912e) (w 0x6940d1885c9297 0x6f40df8222929b 0x254625384c8929f 0x1b7a48cc5911231))) (q (q (w 0x1a1418049538d3a 0x1a9429a49558cee 0x255e34683008a6b 0x8e24acc66f0991) (w 0x7dc112474f8e9e 0x24fc180495b8c22 0x24fe0fa869107da 0x11e429284530871)) (q (w 0xc024aec5c50b8e 0x6fc0e0895f8d26 0x250615f894092c3 0x221c0958127003d) (w 0x68c1ae83a892c7 0x259e1e484d892cb 0x2e24b4c08702a9 0x21c0ad496b811e)))) (q (q (q (w 0x25be22885d492db 0x25c61478287073d 0x17624b9c0ff02b9 0x25de0e289758792) (w 0x138a4bcc66f05ad 0x714106497b8af6 0x25fe0e285d692fb 0x1c2a4c0c6a30dd5)) (q (w 0x2c3a589838f66 0x261e1de85d4930b 0x17542ec82690c69 0x98c13482269313) (w 0xd84126498b8c6a 0x263e29b84da931b 0x1e124c6c34f1319 0x260e212800b1306))) (q (q (w 0x138a4c8c2bf05d1 0x16042d949938af2 0x265e31785d4932b 0x266616486a70d0d) (w 0x9324cdc1db05c9 0x175a1a8c35106ca 0xa44052499d83ae 0x1c5638b87148523)) (q (w 0x1a1a38bc2c301b9 0x1dbc1e0499f858a 0x10943c089a18e0e 0x24a607c89289347) (w 0xda44d2c6950dbd 0x26a6162824c934f 0x1af24d5c6970d71 0xdc41d149ad8d2e)))))) (q (q (q (q (q (w 0x26c6355824c935f 0x16d24d9c4910b65 0x1c2c00549b5890a 0x7142ee470b8e1a) (w 0xa3c14383a08e1b 0xb6433784c6936f 0xa3c14383a49373 0x26f603681449377)) (q (w 0x1ae24dfc1150281 0x26a417f49c1888a 0xb924e1c1bf03f6 0x7c412649c5857e) (w 0x271e158839e83e3 0x27124c2c9850471 0x19a416b49c983b6 0x1d2e3a582389397))) (q (q (w 0x273626386670d71 0x9323c2c7850849 0xd3412649cf868e 0x2746431834d86be) (w 0x13144e9c6670d79 0x266625d899893ab 0xb9a4ebc95905b1 0x3ac16c49d984ca)) (q (w 0x2776047817893b7 0x26524efc1990b65 0x18c42eb49958332 0x278e1de84c893c3) (w 0x2a4f2c6690dbd 0x1c12383c7070e0a 0xe7a382c00b1342 0x1bb24d0c299067a)))) (q (q (q (w 0x45427449e786ee 0x26c631289b093d3 0x27ae0da81b913b5 0xcea4f6c1990289) (w 0x1a8c37649ef858a 0x27ce253899293e3 0x17524fac11d0281 0x15ec45049f78c3e)) (q (w 0x27ee1ea85d893f3 0x16ca4fec0e7028d 0x19a435e49ff8af6 0xf5426e4a0185ae) (w 0x28161e484189407 0x136a503c3c909a9 0x20f2504c2d701be 0x1a1a505c8310af2))) (q (q (w 0x20a2506c4b7058e 0x1ec05d4a0f83ea 0x284e25984f89423 0xcde19c83370d0d) (w 0xce631583410d75 0x273a50ac08b02b9 0x77c17449cf86a6 0x286632086da942f)) (q (w 0x175a50dc6670991 0x16fa50ec5d908aa 0xcc20c4a1f88e2 0x6c00b81349443) (w 0x289633585e89447 0xaa44e74a2789ce 0xdca514c3a70746 0xd5c36783a30c62))))) (q (q (q (q (w 0x18e436d4a2b8d46 0xdc41ba824c945b 0x3c0068134945f 0x28ce324824c9463) (w 0xe8c14682610569 0x165427a4a35874e 0x9841a4824c946f 0x13d251cc3a70746)) (q (w 0x13ea51dc4b90b22 0x1a4c0988a3d8976 0xea412f82ec947f 0xddc2cb86ee9483) (w 0x22dc4e74a438d26 0xd641264a4586ae 0x17c1804a478692 0x11ec3284a4980ba))) (q (q (w 0x293613381789497 0x190e321864511cd 0x7fa527c5cd0bf5 0x14c0ad4a51851e) (w 0xbfc5248a5094a7 0x294609784fb0602 0xe9c1d48375148d 0x295e33285e894ab)) (q (w 0x157c52cc49b0b8d 0x2976097896094b7 0x15442e04a5194a2 0x4ac0ff4a5f8b22) (w 0xbf417f81bf050e 0x298e041897294c3 0x18dc532c3d70c01 0x29a61b488c294cf)))) (q (q (q (w 0x29ae44f858d1179 0x55a536c1150601 0x1372537c15b0062 0xa1c1d34a718a6e) (w 0x273c15783a894e7 0x6c4514837906e6 0x29d60fd82fc9453 0x29de37e85630da1)) (q (w 0xbf253cc3710499 0x284a53dc68d06ee 0x1bec5214a7d8a02 0x29fe31385da9487) (w 0x230a540c6391119 0xa2449e4a838b1a 0x2a1602a85fc927b 0xb9c17682c11279))) (q (q (w 0x16344624a878752 0x2a2e34182e49513 0x175a546c6890bf9 0x1a0c1744a8f9516) (w 0x2a4e34786009523 0x1bb254ac28d074d 0x2a5e1b983a7051a 0x13da38ac7150015)) (q (w 0x29cc17e4a998b2e 0x2a2444e4a7386ea 0x1f5a54dc115025e 0xcb41bf4a9d8546) (w 0xdee1be837a953f 0x1bb4550c29305f9 0x2a8e34686a306fa 0xafc181828f0601))))))) (q (q (q (q (q (q (w 0x29d63488a74851f 0x2a7a552c6910605 0x105a54fc303051e 0x27641744aa787da) (w 0x2aa62cb88e293b3 0x2aae0f1836905f5 0x1f1a556c6390cbd 0x18dc37a4aaf8546)) (q (w 0x2ace0828a169563 0xc0a55ac28705f5 0xdc0bc4ab786f6 0x189c34a86d29573) (w 0xafc54f82e69577 0x2ade3468ab6953f 0xc0a55ec2a30f79 0xbf255fc3770d1a))) (q (q (w 0x156c26b4ac180b6 0xd6c1a5824c9587 0x2b1414689f0958b 0x2b2633f86ec958f) (w 0x2ad61ba8ab5074d 0x176a565c6291345 0x2b3e3668acd8cf6 0x2a1c33f861f0d9d)) (q (w 0x2a1e1ab83a305ce 0x1bc637886730de5 0xa42379c039119d 0x1894357405980b2) (w 0x192e310864a8523 0x193a1fbc3b707ed 0x1884326464f8c42 0x12fe1dc84be8c9b)))) (q (q (q (w 0x7fa27ec50709f9 0x188432841ff837e 0x18d630f86348ca3 0x2afa0f0c1bd03c1) (w 0x6f449e46af860e 0x24f63108a4a919f 0x18b246ac10111a9 0x6dc0f4462d8c2e)) (q (w 0x7ae0db81ea83d3 0x12c215ec1b90579 0xeb41e044b18762 0xf7e1d783de8783) (w 0x172a1f0c3af07c1 0x6d40e545cb8c36 0x7360da81cc8397 0x258a4adc07912b5))) (q (q (w 0x20044e84963904a 0x25761da895c93a3 0x262a4e1c6911385 0x1bec514498b8c3e) (w 0x24fe1db893e9453 0x2b2a525c395158d 0x18643214abf8c2e 0x1c46388800a8c87)) (q (w 0x2a384c7090015 0x1d1c11c400b8e1e 0x1d1e3a482388e1f 0xaf211cc74d0471) (w 0x1d6415e47498eae 0x1d363c08424857b 0x10923abc7830849 0x1e2421247598f0e))))) (q (q (q (q (w 0x10963c584248f03 0x172a258c7950961 0x1ea42e547838f4a 0x1e263d185ca8f0f) (w 0x172a3c5c7a70b95 0x1ee435045cb8f42 0x1a863dd86a08f2b 0x1c3a39ec7b50e79)) (q (w 0x1ed43a6470f8f6a 0x172e3da85ca8e9b 0x1eaa3aec7b70eb9 0x1edc38447a18f6e) (w 0x1d1e3db87468e13 0x12c23abc7b70ead 0x1edc3c444b18f6e 0x1c8e3d987228f13))) (q (q (w 0x1dc23a0c7b30e81 0x1ecc3bd47718f66 0x1e0e3d987828ef7 0x1dca39bc7b10e6d) (w 0x1ec400547738f62 0x8e63d882388017 0x1c9a3acc7b10eb1 0x1e7c3ba47278f3e)) (q (w 0x1df63cf877c8eeb 0x1c423cdc79f0f35 0x1e7c3c047118f3e 0x1cee3b6873a8f03) (w 0x1d12397c76d0e5d 0x1db43b247458eda 0x1cce3b687328ecb 0x7a3b6c87f003d)))) (q (q (q (w 0xee400f442f885e 0xed61da801e8773 0x7a3cfc803003d 0xeac00f47a390fa) (w 0xede1db801e8757 0x7a1ddc3bb003d 0x10d400f44298852 0x1e96416801e886b)) (q (w 0x7a3d3c86b003d 0x220c00f47a990ae 0x1ec6443801e8f57 0x7a3d9c86f003d) (w 0x1f9400f47b590ee 0x1ee6439801e8f6f 0x7a3ddc843003d 0x7421c401f8f92))) (q (q (w 0x1f264038438803b 0x10e2009c0130871 0x20743e440198032 0x1db640e876c8873) (w 0x1e8a3cfc1b30f3d 0x20141d547a39036 0xeee0e183ba8757 0x1e2a3c3c1bb0f0d)) (q (w 0x6ec2e5478b8376 0x1e260dd87888b97 0x1e923c1c1bb0f05 0x202c3d347a58ff2) (w 0x1ea640087a88f4f 0x1ec23d5c8210f55 0x203c3d947b1904a 0x1ed640b87b48f67)))))) (q (q (q (q (q (w 0x1ee23dbc7db0f6d 0x1ff43dd47b99026 0x7e3e0801e8f77 0x292a3e0c9c305f5) (w 0xeb455f47c98702 0x200e37c8a2a8fcb 0xb62403c69314a1 0x49c3d4481d8cda)) (q (w 0x29fc360482d8256 0xaec15c89849087 0xb6c16b81c910af 0x21be1e6841890d7) (w 0x21ce09581270769 0x7d443bc6910bf9 0x21fe13686d090fb 0x1e92441c37b125d))) (q (q (w 0x212a443c0f7020e 0xedc20a49c38c72 0x21ce093812b10e6 0x28ae4aa81f30771) (w 0x292e09581270f49 0x294609581270f75 0x84a55fc1f50bf5 0xe9a563c2a300da)) (q (w 0x1f2656287c906f2 0xe8c15482af14f1 0xdd41d34a798752 0x29e456282a91597) (w 0x1f263e483a295a3 0x260a569c03b05c9 0xb5a4c1c4ab0952 0x98c49a495992b2)))) (q (q (q (w 0x261249ac6d50da2 0x1bba4c2c1e503ce 0x78c1064ad58d46 0xaa41264ad7838a) (w 0xda41cf4ad9855e 0x254e2b9895295b7 0x2b76243848b0849 0x24962da89250cc5)) (q (w 0x197a56fc5750b5d 0x832570c6170c32 0x18b2571c1b7036a 0x131a572c7810f5a) (w 0x37c2644ae78952 0x26fe0ca89be95d3 0x16ba575c5390989 0x832576c5390ae6))) (q (q (w 0x14e456f4aef83d6 0x38c08b814095e3 0x2bd618389c495e7 0x1b4257bc0630425) (w 0xf9c2084af98d4e 0x235e1f188d695f7 0x1ea257ec5651221 0x2bfe0098019003a)) (q (w 0x2aee32e8abb0db5 0x22ec00980190f61 0x23c03f80c29603 0x2c1637c8ad49607) (w 0x1b4c583c537098d 0x2c2e313865c9613 0xbfa586c6390bd1 0x122c2da4b0f860e))))) (q (q (q (q (w 0x2c4e1b586de9623 0x2c56033811b0289 0x2c5e30b86190cb9 0x19724c7c0df131d) (w 0x1aec45a4b198c72 0xd0a58dc6170c3a 0xddc37f4b1d8eb6 0x2b7258fc3a9073e)) (q (w 0xddc37a4b218d32 0x2c9630e86b89647 0x1af2593c50309ad 0x1a2c37a4b298d36) (w 0x9dc13d86dc9657 0x9dc13d86e0965b 0x2cc637c8916965f 0x1e32599c0df028d))) (q (q (w 0xfa427a4b358e9a 0xc1c1734b378d1e 0x140c27c4b39857e 0x4c43d54b3b8966) (w 0x185c5924b3d8266 0x6dc0da820e964b 0x2d0612986c0967f 0x51a5a1c04d0bd9)) (q (w 0x17a25a2c06b01d2 0x2ce25a3c46908de 0x12c5a14b4986ae 0x2d2e0af81909687) (w 0x2d3618383571389 0x1c2c3cc80e30a95 0x2c9a5a7c7850eb2 0x19fc3684b278966)))) (q (q (q (w 0x1b6a5a9c2eb16a3 0x17e25aac61d0c32 0x189c3664b5787d2 0x16cc23286da96b3) (w 0x94c35d4b5b8afa 0x2c3e15f8b0e96bb 0xed2233c4670b65 0x9e45a54b5f807e)) (q (w 0x9dc13c818c9697 0x2d8e0fd830496c3 0x24225a0c2551681 0x230a5b2c4b30a06) (w 0x1a4c5874b678b02 0xd5c4108a4496d3 0x2dae08784da948b 0x2d7a5b6c3690dbd))) (q (q (w 0x218c57f4b5f837a 0x2dbe34f86dc95ff 0x23225b8c01d076d 0x1eca464c43d0882) (w 0x227400e80130032 0x2dd607e896696e7 0x1a4c1f5813309f5 0x2de60f1820e96ef)) (q (w 0x2dee1aa810f1671 0x2cde28184b3166d 0xf7a5bec6370db5 0xfa420b4b7f8efe) (w 0x2e0e2c088bc9703 0x2c545798b450e15 0x15f42b98780962b 0x15f42b98784970b)))))))) (q (q (q (q (q (q (q (w 0x2bae2548aea970f 0x2c0645d801d1601 0x16ba5c4c5370b5d 0x12342da4b8b8a82) (w 0x7040de82e4891b 0x2dc25c7c355171b 0xeda5b8c3e307d6 0x12cc4724b9181fa)) (q (w 0x2e4e34c86b891cb 0x103a5cac3e909ed 0xb9a01ac417006a 0xa543274ad395a6) (w 0xf1c24e8410972f 0x14a41484b9980fe 0xfac09984f69737 0x2e7e25d83b8973b))) (q (q (w 0xb9a5d0c6970db5 0x16ca5d1c10f069a 0x13c1ef4b47968e 0xf043ba87ac974b) (w 0x119423085e88f5b 0x19c25a3cb47174f 0xbc05f4ba9856e 0x15fc2d94bab8182)) (q (w 0x2ebe0f682fc975b 0xeda5d8c6370bd5 0x15642a680cf0026 0x2ece02e84d509b2) (w 0x17125dac0d502c5 0x15c0524bb7892a 0x2eee03b87a49773 0x2ef60ab815b01ea)))) (q (q (q (w 0x2efe041810502b9 0x1bec1b983531481 0x2f0634689f09483 0x138a5e1c4bf0d0d) (w 0x156c26e4bc58ade 0xddc34687c8978f 0x2f2609781568f93 0x1bec1bb8ab51471)) (q (w 0x2a160298a849473 0x1f225e5c12f09f1 0x17dc0ff47c98df2 0x27c25e6c05f0526) (w 0x255427d4bcf8df2 0x198a5e9c12f17a3 0x2a5c5234bd58922 0x1dc1dc4a9786b2))) (q (q (w 0x2f6616187a497af 0x5725edc6390dc1 0x104a5eec15700a2 0x19d42ec4bdf890a) (w 0x190434f88e697c3 0x138c37086df08d6 0x2f962bd85ac97c7 0xe7a5f3c2c70f49)) (q (w 0xcf44d64be986b2 0x2fb62e984da97d7 0x2fbe07f807b02a5 0x13ea550c2951541) (w 0x3e43d24bf18966 0x2fd61e484dc97e7 0x2a8c2f9847f0c9d 0x1a341bb8bcf15aa))))) (q (q (q (q (w 0x2b2453d45f394f6 0x23b2564c1fb0c92 0x1e925fbc35d0ad2 0xbfc17e80cf00b6) (w 0x2fee31f86da97f3 0x13525fec2630741 0x2a844d84bff8966 0x30061bd86f10dde)) (q (w 0x266a601c10b142d 0x160441e499b86a6 0x281e2868a06980b 0x233a603c50d17e9) (w 0x4745444c0986e2 0x302660489c49817 0x2b42606c55b0da9 0xd7c4e44ad18362))) (q (q (w 0x2fc60998bf09393 0x16ba5f9c10b17e5 0x1b72607c53b0ae2 0x14842634c118d2e) (w 0x3ac26445218a32 0x19c2609c3ad0762 0xf426b4c158d2e 0x2044b94c1789aa)) (q (w 0x306e0cd89b29833 0x280a60ec33d0da1 0x4542734a03821a 0x30861d883af183f) (w 0x1a2432383e50bf1 0x287e2ca8a1e87cb 0x16fa611c09702e5 0x2d5a612c595092a)))) (q (q (q (w 0x16643784c278d1e 0x7400983aa9853 0x30b61e684109857 0x782617c68f09f5) (w 0xd7436a4c3184d2 0x30d61ae86d09867 0x21b261bc08b02b1 0x1a3c4844c3989ce)) (q (w 0x30ee37c8c349213 0x30f60eb831305d9 0x1b3a61fc5690da5 0x310631886a306b6) (w 0x1b52621c4990b89 0x6642d74c458c5e 0x13d402e84f8988f 0xfc61f884f69893))) (q (q (w 0x16f2625c05b09f5 0x1bba626c4850ade 0x17525cbc6eb172e 0x37c16b4c4f8792) (w 0x12cc2818afc98a3 0x31560ce89b298a7 0x56262bc1031271 0x16ba1cdc1550736)) (q (w 0x30f262cc537032a 0x7dc5464c5b86ae 0x259a546c3ed0b9a 0x15746034c5d81be) (w 0x318624d85be98bf 0x318e24d83c50821 0x30f2632c6391821 0x37c4a84c6786aa)))))) (q (q (q (q (q (w 0x31ae0848bf498d3 0x246627e89190031 0x30ae43d80191855 0xfc62ca812d07e1) (w 0x4b41f58c631231 0x37c0aa491980ee 0x31b6137863498c7 0x1762637c4b712cd)) (q (w 0x164429a4c718b9a 0x24b637e892c8a6b 0x31ce23984750de1 0x30b263acc49076d) (w 0x97c4f04c2d8106 0x31e625d890898ef 0x259a391c7230ebd 0x1dc2174c7b8966))) (q (q (w 0x31fe03b815498fb 0x31aa640c57b0b5d 0xf245ff4c6b8a22 0x28fc63e841497ff) (w 0x21ec4028b711856 0xb1c07980dc9857 0x13e45bb85310756 0x4bc3498c2b0972)) (q (w 0x74c44185a09857 0x109c43d8805100e 0x4bc34984f90856 0x320e187885498fb) (w 0xeac16384bb18fa 0x11441f583e90bba 0x30ac20c84150936 0x242464188069857)))) (q (q (q (w 0x1dc1d582c70976 0x30ae0978c2b0116 0x56263ec4b909f1 0x30ac0418c8301fe) (w 0x40c26c4c2b825e 0x290a643c4b3190b 0x30c42ea4c898d46 0x25ea618c6810bb2)) (q (w 0x21b4645c3b1075e 0xeaa646c8711856 0x6940ad4c8f80ee 0x21b46418c211923) (w 0x323a610cc8d1856 0x37c264886901ee 0x21540d7815714de 0x323464183ad0762))) (q (q (w 0x20c1d54c2b9842 0x30846158051024e 0x30ae0fa82229843 0x56a637c0f718dd) (w 0x323e0958c8d80ee 0x78c0ac840517a5 0xebc26485ed01be 0x180c1d983ad0762)) (q (w 0x183443a812f0d26 0x324c64388689927 0x25546424c879842 0xecc1d785ed03c6) (w 0xec41d78c1f10ea 0x1834643886d0c06 0x68c42a4c1f9842 0x37c08a81571843))))) (q (q (q (q (w 0x307c43484c909ce 0x21b41d683b1075e 0x4bc61c4c1f990e 0x30e61d883af022a) (w 0x139a60fcc83183d 0x21c2642c3b1075e 0x170a643cc1f0a26 0x321a649c56f090a)) (q (w 0x142c60f4c878af6 0x21b464384e2983f 0x307e1d883af183e 0xbea643c6930609) (w 0x1a1417f4c9586ee 0x32662ad84d4992f 0x326e2ad86f711bd 0x2f4a64ec1f50601))) (q (q (w 0x327e349805300aa 0x284a650c3c9183d 0xadc16b4a138d26 0x2ff65fe89169947) (w 0x10260ab840902a5 0x132406f8c21183e 0x21a41d683b11872 0x22c0ad4c1f9942)) (q (w 0x1baa61cc5131843 0xebc5864ca18b2e 0x99c0f04b0d8766 0x307e6418c1e994b) (w 0xebc436811d09cd 0x140c60f87e30762 0xc240eb89909907 0x32a61b182ea994f)))) (q (q (q (w 0x32ae1d683b10991 0xafc06f835505cd 0x21046558cad860e 0x1f8c64188691826) (w 0x1042641c855183e 0x743d34cab80fe 0x32be44880190026 0x13dc27c83f5173d)) (q (w 0x3fc3d34b9f8d1e 0xa343284cb181e6 0x75c16082e49967 0x247e153891e8583) (w 0x139a65ac69105f9 0x14642124cb7894e 0x1a3c5b24cb98892 0x267e348899e96cb))) (q (q (w 0x7a265dc03f03c1 0x32f62f485ed0502 0x1c5265fc5cd10f9 0x2752660c0e501da) (w 0x743db4cc38a82 0x33163f880130032 0x14d62a784b90a69 0x331e24a849b0031)) (q (w 0x9325e0c37b1781 0x1b44366826d065a 0xec018821c9993 0x215e42b82d69997) (w 0x572666c3410d79 0x33460458ccf8a22 0x129c669c11d09c9 0x335e043815299ab))))))) (q (q (q (q (q (q (w 0x1f40e882ad0441 0x4bc28484f680fb 0x32fe3078cbe855b 0x1b02488c5591221) (w 0x120c3274cd984b2 0x336416a4cdb852e 0x19fc5394cd98682 0xe8c5238a9714e7)) (q (w 0x1a3418783770df6 0x337623083e0952f 0x1e7a66fc12f1019 0x1e7a670c2e7019e) (w 0xafc09581271566 0x338e1ba8bae9567 0x2f2672c3bd0bb9 0x28b205ec0c102da))) (q (q (w 0x4bc27d416d8b02 0x33a631c85ea99cf 0x6dc3068ceb902a 0x249a676c6030376) (w 0x276455b49278266 0x2adc1bd8ac099df 0x20640d9810f13b2 0x1af2560c68d057e)) (q (w 0x173c29b86870d2a 0xba419e85d109b6 0x1e7c07e84b705ce 0x208c34682bf1582) (w 0xc1c3ff45cf99da 0x173e40485cf1583 0x285a472c50311c9 0x173c08882bf1582)))) (q (q (q (w 0x165c15645cf9012 0x85c4e782e499e3 0x29ec40c81b303da 0x33b44118ac10ffe) (w 0xcf458f4217857e 0x15042da86c1032a 0x19643df8a291022 0x2b8c2f586570546)) (q (w 0x183440a81ff050e 0x6cc0db82170fee 0x1ac430181bb1032 0x2b0453d805b0b9e) (w 0x208c3ff86af057e 0x2b4c670421799da 0x28a60eb8b4c8b9f 0xafc3ff86f90be5))) (q (q (w 0x85e5608217103e 0x85e10b8ced1045 0x2b443df82a315c5 0x17ce40c81b30dfa) (w 0x1e7a5d8cbb11029 0xb92670c0f5020a 0x33ce18482bf065a 0x33cc126826115a5)) (q (w 0x1e7c0ea8031044e 0xa3c18181f301f2 0xafc40c81b30602 0x88a679c309042e) (w 0x1ffa67ac1d50062 0x88c11282e31812 0xbdc67a879f00a2 0x33c18482171032))))) (q (q (q (q (w 0x33de085879e9813 0x33c60482fd00b6 0x302618482bf19e6 0x33d43cf805111d1) (w 0xc2410b80cf05f2 0x6cc1a642f99812 0xc2415f82e51032 0x23a6144821e869b)) (q (w 0x85c1a681ed05f6 0xbe60eb82f90612 0xd360f980d50269 0x136a17cc2f9194d) (w 0xd543ff4c098792 0x1392679c2bf05ce 0x293a67ac6f50ade 0x1a445508a4f83f6))) (q (q (w 0x33da67cc217057e 0xa3c67980cf03f2 0xbf41ba87fe83f3 0x33a20fcc2bf03f2) (w 0x1824147c1bb036e 0x20540fc868d1046 0x2b0417c87f719f2 0x2b0663d880883f3)) (q (w 0x1fda674c57b1021 0x33de17c8cf38c16 0x17ac35786391045 0x1ffc0db8cf70376) (w 0xc0467081fd102a 0x207a670c30b057e 0x142c411880d1506 0x5643ff86af1692)))) (q (q (q (w 0x18c181836919c2 0x33dc0da81b7041e 0x338618582f90fee 0x1a343488ceb1045) (w 0x33dc0db81bb19c2 0x173a559c30b1566 0xc1c15f8a7b00b6 0x6cc0fc8819139e)) (q (w 0x129c5d1880899c3 0x6ec0dc86970ce2 0x7e440c8307057e 0x6640a04ba38366) (w 0x17cc06f881119d7 0x208c5d1881f1692 0xbe43fb830719c2 0x45455987d919ee))) (q (q (w 0x338648584e49747 0x281267ccba30ffd 0x281625388090a1a 0x28142f98c15103d) (w 0x17ce0dd81b90942 0xc0c3488a2d1029 0x208c18386df06d2 0x2e243694a058d5e)) (q (w 0x1a5c272881f027a 0x15e450286950cce 0x1abc41185f31022 0x33e43ff8307139e) (w 0x7e410b88190366 0x1f6403687bf00c6 0x6d40db820f1566 0x2e2617c87f719ee)))))) (q (q (q (q (q (w 0x4f42e98bdf0b65 0x264c2728af507ae 0x20442bc8a050cce 0x2e8c35788230be6) (w 0x20640d98307139e 0x1efc03181f9042e 0x83c55987d900da 0x1fdc67b81b5036e)) (q (w 0x85e3ff8b8905f2 0xdc458781330b9d 0x273c57a81db049a 0x20640d987ff060e) (w 0x203434981f9057e 0x1b40a341f9842e 0xbe664f815a842f 0x4c00c801d0f3d))) (q (q (w 0x174e2bd88c48b9f 0x259a2f9c1db13c1 0x2a3a502c4b30a06 0x2d5a547c1d70c26) (w 0x2b8c3fb4ab38b9a 0x1bd433e84fe96af 0x2e8e2b78a2c9713 0x6ec0dc84a70ce1)) (q (w 0x1a5c2bc86da982b 0x2f7e0318bde99ef 0x6267cc54111c1 0x12dc5ba4cfb88fe) (w 0xc4c1a382c096eb 0x33f62888966868f 0x33fe095807502a5 0x1ae2680c6370cb9)))) (q (q (q (w 0x14dc57185eb0cae 0x183426d87f7102a 0x12940db83c90c26 0xb6406f81bb0ce2) (w 0x6d40fc87fb0372 0x16b2681c8090c06 0x17ac2f6865509c2 0x17542e688150c0a)) (q (w 0x1ae440886270792 0x6ec0db85370aba 0x19c42528d031812 0x202416c80df0376) (w 0x7e43fd81b50372 0x340e0cc8c8089c3 0x20443ec82d50d6a 0x6e44b3850d0a22))) (q (q (w 0x34160fc87fb036a 0x1e7c0fb83ed0bf9 0x181440a897503b2 0x180c33b8681096e) (w 0x341406f82d89a0f 0x1fec0da81b91a0e 0x1972679ccf303f2 0x18dc1eb8413090a)) (q (w 0x4ec1e48cf509ce 0xc343fb820f00c6 0x6d40db868d06ee 0x341e18787d89a0b) (w 0xb6416a86b31a0a 0x7e43fd81b50372 0x1a5c41186670d2a 0x202427087ff19e6))))) (q (q (q (q (w 0xa646688b569a0b 0x1f640d18377073e 0x37c3ff86971046 0x6d416a833d05b2) (w 0x33cc0fc87fb0372 0x33a25abc80909c2 0x13942b786ef0df6 0x2d5c08e83770d1a)) (q (w 0x1a5c41186670d2a 0x89a5abc4e10ffe 0x34145ab4ce983b2 0x341e68387fe9a0b) (w 0x4ec3068bb119e9 0xddc18687f7041e 0x2d5c16c8d070d1a 0x208c67987ff1a0a))) (q (q (w 0x138434a86670d2e 0x6ec0da81b9036e 0x138640481f90ff6 0xda41bb8a831045) (w 0x2ec616282fc96af 0x1fdc40a891f03ea 0x20640d9860b0c0a 0x124415887be99e7)) (q (w 0x33cc57186630fee 0x1a3454b82991022 0x1acc5ab8823073e 0xc3c0d18c150d2e) (w 0x6e416a87ff067a 0x1fec0da88190366 0x32fa359c4e103f2 0x27ac3ec47bf87ae)))) (q (q (q (w 0x1fec27086b315c7 0x27ac3fd44e183f2 0x26bc48f46b383f2 0x6e460e82d4935f) (w 0x2d5e0fc87fb036a 0xc4450ac5131429 0x2d5c37e87fe982b 0x1a54270881f0ac6)) (q (w 0x129c0dd81b90ce2 0x174e08a85d296af 0x33ce0458c1d82a6 0x204267ac08b02a5) (w 0x182c1074cf399e6 0x30740da81b700c6 0x30764088cf30fee 0x2d5c60e830f0ffd))) (q (q (w 0x2c425abc6b30fb2 0x68c3ff4c1d8a7e 0x6d40dc82d899e7 0x37c682c1f90ff6) (w 0x1f646798b571a0f 0x1dcc3b04b578d66 0xe82679c3450782 0x15a43684d09867a)) (q (w 0x343633e84da9a17 0x141a2872301e1 0x1611a822b0012 0x12004c4730b8d) (w 0x19c2002cb5709c2 0x6ec0dc84ad0d3a 0x6ee21f854a81e3 0x6e4682800505a9))))))))) (q (q (q (q (q (q (q (q (w 0x160fc87fb036a 0x19ec40a8ced0bf1 0xf5c31b86390ce6 0xd742748ce10da2) (w 0x2d5c404855b0dfa 0x4742c684e1103e 0x15e46234723800a 0x143ff87231022)) (q (w 0x1e6c0dd89de99db 0x8d411583450ec6 0x8ae2bc8b5709c2 0x2d6c23086671325) (w 0x3c411582d4846b 0x7e43fd81b50372 0x293a002cced000a 0x1c8c3ff40f18d22))) (q (q (w 0x16ca002c0051022 0x1ffa115c56f090a 0x2024002882317ee 0x16270881f16ae) (w 0x13863468377179d 0x1a0c2748a6719c1 0x1a4417d82fd022a 0x20642e747238af2)) (q (w 0x1e6e2e689028b9f 0x20461e680830829 0x33ea40fc12918f1 0x242427b893b0972) (w 0x207c3cf812d150a 0x17341f485f91022 0x1440688190d1e 0xa3e302828e8f3f)))) (q (q (q (w 0x1942408c00519bd 0xbec1f788d906ea 0x1a4c0fa8bd30602 0x27ac4044903825e) (w 0x7e43fd85691277 0x2426285890893bf 0x27ae25985011585 0x26ba527c30f02ad)) (q (w 0x6cc55a8a55148e 0xcf41d448199032 0x182c10682d50532 0x1fec0da81b9036e) (w 0x20643fb41b783f2 0xc3c40881a3036e 0x7e43fd8ae30ffe 0x6dc5028808836f))) (q (q (w 0x341406f8005101a 0x206622c8634836f 0x142c281893b0fb1 0x7e43fd8005101a) (w 0xa3e14788149277 0x24ec002880d1206 0x135a481c30d0dae 0x1b5c49d86ff0aba)) (q (w 0x203435988090966 0x6dc68280df000a 0x135a4d7c9030fb2 0x341406f89af13be) (w 0x1f6435988090966 0x24ec002880d1206 0x240c307828e9207 0x341c0ac428f8ffe))))) (q (q (q (q (w 0xc4451589038102 0x12ec49d81b3025e 0x1f624d7c005101a 0x12cc40489af0d66) (w 0x34124d7c005101a 0x20244d7893b18ba 0x240c21449df8d66 0xbec2e782c703e6)) (q (w 0x1b942cd859d125e 0x1f64097831111c6 0x20340d989af13be 0x208c49d81b7000a) (w 0x128458141b3851e 0x1e7c40a428f8352 0x1fdc49d86030c12 0xe6c3ff45cf8366))) (q (q (w 0x2cfc031893b1022 0x1fdc0db82d901be 0x7e43fd81b90366 0x1acc56041b3836a) (w 0xb6406f81b30fb2 0x1440681b50372 0x6ce0fc87fb1276 0x202468284b318b9)) (q (w 0x6cc2e787d90d66 0x16002880d1276 0x1e2a0d9cc1f0fc5 0xecc3c141b58766) (w 0x6e61d98786836f 0x1e220fcc3b30b95 0x116c636439b8766 0x172e60981b28767)))) (q (q (q (w 0x2ffa2e7c6f91881 0x144463746b38a06 0x1e1e285881e8f07 0x2fc23c4c5071849) (w 0x1a4c493478b8d26 0x1f6630b8cb88f3f 0x1e6a3f1c31119fd 0x1a4c5e9479b8c1e)) (q (w 0x1fee28589188fef 0x2b223ffc61715c9 0x1bf456848098d22 0x20460d18a96901b) (w 0x300240ac1ab1471 0xdf4404481f8d1a 0x208e2a288c89013 0x1092464c0cf1479))) (q (q (w 0x2fb2471c5390a7e 0x1b4436a8b530cfa 0x240e08783630ad2 0x24660f38067041d) (w 0x1b52382c0050e09 0x12842e3492788aa 0x1a8c34686869277 0x277e37c8c32935f)) (q (w 0x88a515c11909c9 0x2e4251cc07503e6 0xfec26b4a3d8222 0x13fa51eca3d09b6) (w 0x1312533c68b0972 0x1c1454bc4250a7a 0x1312560c0050e2a 0x3ba561c5451382)))))) (q (q (q (q (q (w 0x2b2600287070e42 0x73218bc31719e9 0x6bc0ae4ad184a2 0xecc0204ae38a1e) (w 0x27e62c089f895cb 0x28ca59fc6490bfd 0x7400f4a338c42 0x2d4e3e980190026)) (q (w 0x1982004c0090b81 0x2fea140c2750502 0x140464c4b578cce 0xc340fa8a7a9723) (w 0x198412a87fe97a7 0xafc46e4bed8cba 0x16c02f84f691bb 0x14402a84f697e3))) (q (q (w 0x1a3c1f48a3a97f7 0x2ffe1e58caa9477 0x300634e85830db5 0x304e08e858d19c1) (w 0x307e08e858509c9 0x16fa612c77f07c1 0x16244734b07960e 0x234a620c0050b06)) (q (w 0x126400948d38572 0x18c43664c5d893e 0x31be34084da98db 0x31e62d9843f0b5d) (w 0x21aa321c0050c85 0x144c2486b800a 0x1c1e0028706930b 0x1c22005c0050015)))) (q (q (q (w 0x144c14709800a 0x1c5600287149307 0x1c42385c0050e15 0x143a74711800a) (w 0x1d4600287508e9f 0x1c3a3a5c0050e95 0x143a3470f800a 0x8e600282388e8f)) (q (w 0x2c52473c00511cd 0x145a74b15800a 0x2f8e0028be2969f 0x330242bc00510ad) (w 0x14942cf4005800a 0x1d40f982249957 0x330618887f29973 0x6ec66fc7590f31))) (q (q (w 0x2ace3068ab28377 0x642676c7110e9d 0x183c2fd409f813e 0x33fe2e681f519f7) (w 0x1a9c18081ed0499 0x1c62682c6730cfe 0x1c60388d078e0e 0x1c2c3a7872b1695)) (q (w 0x1d040f44b4b8e22 0x15e43704d0f8e96 0x1e5633887951a23 0x7400980190f71) (w 0x1c542124d13914e 0x132c16989d29a2b 0x11fc6624d178a82 0x1be45e78ad50a4a))))) (q (q (q (q (w 0xd5c59888f108b2 0x173c1b94d198d1a 0x34663ed87f11a32 0x12ec349813109f1) (w 0x114e22989269a37 0x256c11280850f6d 0x19e467d49278c22 0x9b40bc495b8d06)) (q (w 0x6fc0f84cfb84de 0x2fc45fd806083e3 0xc3c17f4061825a 0x2fc63428677025e) (w 0x151a509c12f1425 0x2e268ec74d0f2e 0x347e03d8ad90122 0x1972690c315177d))) (q (q (w 0x348e31f86db08c6 0x2712692c11b0e15 0xfd42fe49c58612 0x25a20fbc68f03ee) (w 0x31c56449698a16 0x15dc2b887849593 0x220c0f689a89a4f 0xc2c50b49a985f6)) (q (w 0xdec37a4d29820a 0x32763488c9c9a57 0xf2c083851109b9 0x34be2c68cd29a5b) (w 0x21c06a809b02e1 0x2f740ae81570eda 0x37c07587f114c6 0x1322698c42d0482)))) (q (q (q (w 0x309c44e84a7130e 0x187c310860d1a62 0xe041c583870c46 0x187c31286ce930f) (w 0x4540ab87f09a67 0x238446280df01d6 0x34de3488cfe9a6b 0x22da69cc541098d)) (q (w 0x187c29b85410daa 0x187c3068c4e9a77 0x34fe4488d3d8c46 0xfec2ff4987930e) (w 0x18842eb85d5042a 0x20e26a0c6230c3e 0x350e3018d410c16 0x78c1fd870d0419))) (q (q (w 0x187c31085fb0bf2 0x1834348870d8c46 0x18446a04d459072 0x261c6a182991a8a) (w 0x18843488abe930f 0x351e3078d458c46 0x2ce434884cd0d0d 0x213c3118625057e)) (q (w 0x17e2266c381130e 0x17446a4c5fb00be 0x1a1416184d916be 0x188417682e70cf2) (w 0x18846a44d4b8c46 0x29243004d498c46 0x1db415f869103fa 0x13346a5811101fa))))))) (q (q (q (q (q (q (w 0xe041c386230c42 0xb92088c987109e 0x86c41c820d038a 0x180c427829903c6) (w 0x18041fa8bc28437 0x189400a8d490436 0x86e31184370c42 0xb9c34380d30ed9)) (q (w 0x1336311862515a6 0x213c1c083870436 0xf82088c111130e 0x44210dc7850ef6) (w 0x261c42782bf0d22 0x56c067815c8223 0x49c095876c870f 0x2f0e31c8660930f))) (q (q (w 0x16d26a4c197028d 0x31926a5c19d0922 0x22dc08888af06d2 0xe341bb88bb1a66) (w 0x160468941118702 0x353615f86868703 0x313e311861f189d 0x1db26a7c1970289)) (q (w 0x3ac0a14d51947e 0x35560f182fc9aa7 0x345e2a08d170989 0x1a6426382d30d79) (w 0x121c68b89a30952 0x1bd42b785ad0916 0x345e68986ff0a82 0xe1c0ad812d0ed9)))) (q (q (q (w 0x1c5431d8b7e9aaf 0x19ac25585eb0bda 0x355c66280670992 0x10cc216895116e6) (w 0x181c031887b086e 0x34c4176884e8bdb 0xf3444885ed01be 0xef441c83c9080e)) (q (w 0x71401285d70bb6 0x188c30f820d0422 0x35422f6c8390c0e 0x34c44a88b730266) (w 0xff420383cd1122 0x174457a884f0792 0xef421b8433085a 0x313c4a888908ba3))) (q (q (w 0x37c6aa8693113a 0x175c65d8b39057e 0x187c12083bd0ba2 0x17460f182fb0c46) (w 0x22745bfc6391825 0x355453d86931176 0x7844c382bf198a 0x10dc219842d0482)) (q (w 0x124a698c1e305f6 0x2ed40b84d51966a 0x92c698803b006e 0x176c0f182fb086e) (w 0x17b4311861f0ba2 0xe641ca81110532 0x160436d424b873a 0x167a2e8c6390d2e))))) (q (q (q (q (w 0x22ec37686f10d16 0x10cc31086250ba2 0x34ca2f6c5a3086e 0x355645b8d3186ba) (w 0x34d444e45ed8bda 0x1bc4345856f0b6e 0x1a5c42788bb0dda 0x189429b86bd06aa)) (q (w 0xe8c19e88910c42 0x1a343764d35916e 0x356e31086251ab3 0x1a5c3308c930db5) (w 0x34d46ad88bb0c72 0x6c41d1835d116e 0x17b630385ed114e 0x1314649c02b1345))) (q (q (w 0x185425388e11802 0x2dca69ac63910f6 0x170c29b8d350a0e 0x12142b784630b8a) (w 0x2ab433086db0c52 0x356c45d86390d2e 0x181c21b8433085a 0xf7a69ac8911072)) (q (w 0x8442f78cc500ce 0x239c3bd81e5061e 0xc7c2438573170e 0x198436d86290c56) (w 0x319455689ad19ee 0x10cc21686390d2e 0x181c43d8615086e 0x35746ac88ba9abb)))) (q (q (q (w 0x22dc69a8d131a76 0x17b41cb83911a66 0x188431282991122 0x44421b8433085a) (w 0x20e41238241056a 0xf242ed43918496 0x17b6311861f072f 0x121469ac50d0b89)) (q (w 0x6c436d86610ade 0x344a6acc8b70d2e 0x34c445b8d590ba2 0xe446ad88bb0c72) (w 0x10dc219842d0532 0x91c12082b50222 0x92e12588390c0e 0x1db21c8c62b11cd))) (q (q (w 0x29146994d5981ee 0x2b8a522c247116e 0x35760418ae3820e 0x313a6afc30d0495) (w 0x21bc6ab4d618c26 0x21be309808b0a16 0x1a346abc59f0de9 0x1bec312862110de)) (q (w 0x21be21b84331ab6 0x16cc2b7868d0de9 0x12444378cc5033a 0xe7437d8d130946) (w 0x10cc1588b531ab6 0x357c125842d086e 0x21be31286210222 0x1bf4689849111e9)))))) (q (q (q (q (q (w 0x10cc1588b530532 0x92c31c842d086e 0x22dc6aa886f1176 0x3314609889c9aab) (w 0x124445385130a0e 0x10dc219842d11ea 0x6ac2e24d5b8c72 0x15bc2428491114e)) (q (w 0x1a5c31c8a2d11ea 0x2d4c43788bb1ab6 0x10b421b84330562 0x356e6aa82990496) (w 0x106402e803d0ed9 0x144c20b838702b6 0x1214309808b142a 0x1ac431c86ff11ea))) (q (q (w 0x357c12582991176 0x356c1ce8d5510de 0x35960c581409ac7 0x224442780eb032e) (w 0x1b743098c4f151e 0x1a5c31c861f145a 0x35844484a8f9176 0x358c5478cc4989f)) (q (w 0x21bc6aa8d5b072a 0x92c1588b531abe 0x92e21b8433085a 0x34fa1cac6890dd9) (w 0x17142b784e3094e 0xf5c15a84a10362 0x1a442fd85f903ea 0x309c44e82470482)))) (q (q (q (w 0x92c45786210c46 0xf5c4f98d3e90df 0xe5445d86910bf2 0x309c44e86250222) (w 0x92c45786210c46 0x27ce1eb85fe872b 0x10dc43783951a25 0x33921cac42d0866)) (q (w 0x1c3441c486f838a 0xa6434885fb03ea 0x22bc6a186210c46 0x8421cac3950496) (w 0x1c54612470d80da 0x156c4d588b6951f 0xf5c4f44b538a6e 0x1a4430089e9860a))) (q (q (w 0x92c30688ae984b 0x35421cac39519cb 0x21ec30a853d0a82 0x92c34888ae9a87) (w 0xadc4bf89da9aab 0x45458782ff109e 0x187c69e8891196e 0x17e41eb8c27113a)) (q (w 0xe646aa86230c42 0x22bc6728111072a 0x10cc21b8cc50496 0x188c55f4395885a) (w 0x188c4fb497f8c42 0xe4c69d8d1293ef 0x37c0ae81af073a 0x27dc1de84c9098a))))) (q (q (q (q (w 0x224418c808b1a82 0x92c45783951a7a 0xe4e2168433086e 0xe7630f86250d99) (w 0x27de2eb8cbb0ba9 0x2afe311861f0482 0xe4c44e84a71121 0x188c3108c271a7a)) (q (w 0xb2c55f824b115e 0x2afe25786708727 0x22ea672c30f0729 0x13a42b7858d0dea) (w 0x45409783d7113a 0x339434882fb0c02 0x44431186210c4a 0x33961ca824b115e))) (q (q (w 0x28342ed83d50ed9 0x7140e48d171122 0x2f3c37d88b7041a 0x10b431086250dda) (w 0x187c30a84370866 0x20e4301887b0c46 0x345e07f8152885b 0x24ce3b689871265)) (q (w 0xf540a98a9b1121 0x18c0d685db007a 0x83410882b5038a 0x188c30f82470482) (w 0x10b445d88390c06 0x7f4499829903c6 0x22bc67285f5061e 0x4441ca83930496)))) (q (q (q (w 0x17d63448bce885b 0x22bc1c9860f0859 0x34a44c343938496 0x213c15f8691161e) (w 0x22bc08883950726 0x16c52941118496 0xe4e1878bc88497 0xe5609480f702b1)) (q (w 0x15f42d289830989 0xeda216c87b0c2a 0x6840aa80ff01e6 0x188c30f899c9267) (w 0x294e2598b90933b 0x2e462ad84b3182d 0x218a5e4c1071ab1 0x1a2c65041118222))) (q (q (w 0x239a650c6210c4a 0x21c20b4ce58506 0xae415d89849a77 0x35561e684129a83) (w 0x84a69dc50b1a75 0x341c0374d598392 0xace10082b29a0f 0x2314263811518c5)) (q (w 0x4bc17d4c63894e 0x14c10c81fe9ab7 0x312e02f8c4a8433 0x1aea6afc63d11cd) (w 0x1c443a14d618d2e 0x80e10185ea9ac7 0x16b26b3c31f11cd 0x160445d4d698af2)))))))) (q (q (q (q (q (q (q (w 0x189434689e69ad7 0x7142ed49e78c42 0x35be01d81e09adb 0x22ba6b8c2b905a9) (w 0x179c1074d459a8a 0x35d607589589ae7 0x35de2308b5709c5 0x2274559c68f1565)) (q (w 0x34c637e8d309af3 0x14f46bdc36b11cd 0x1a5c35e887b0c2a 0x35fe31f86411afb) (w 0x95c109806d1a85 0x21ec30a853d11ce 0x4fc1094d43887e 0x22741de81c512a2))) (q (q (w 0x183461385d50bae 0x3606311861f0c42 0x1fc46c1cd3d1122 0x361641c88af0c16) (w 0x28b46c3c18718c9 0x22dc34b8d851b13 0x361645388631a62 0x1aec29e85451acd)) (q (w 0x1b6c31f86570d72 0x1a5c43d86151186 0x239c1b58c109acf 0x26b435d85190cae) (w 0x359c34b887b0c2a 0x22743478d4c9b17 0x19c44278a83094a 0x239c0da8321067e)))) (q (q (q (w 0x195c35c85190f02 0x18946c581871822 0x1a5c43d86230c2a 0xa741508d67115e) (w 0x229c4318d31116e 0x18842c48d788643 0x18a42a286b89a9b 0x359c6a683211af3)) (q (w 0x218c69888b70d2e 0x22bc150829d114e 0x1a5c6c488af1a7e 0x229c4318d31116e) (w 0x230a190c8391b0a 0x22dc34b86db1afe 0x2c543a54d3f9a62 0x18543158d3f063e))) (q (q (w 0x1b6c32088c310f6 0x1fc469888b70d2e 0x198c18f8d429a7f 0x182c3f886b90d76) (w 0x350c3148d3e9a87 0x230c36d86410c7e 0x34fe69888b70d2e 0xd0a6a1cb150f09)) (q (w 0x1c3c290875b01d6 0x35fe43d861511ce 0x21ec30a85871a85 0x218c69f87f11b0b) (w 0x1b42494d89914e 0x118c31f86609b17 0x36346bc8d889b1b 0x34c445b86971a7e))))) (q (q (q (q (w 0x34fe30588a710c6 0x28b46bccd3d115d 0x34c445b8d898d2e 0x36464488d8f90c6) (w 0x34726bcc6391af1 0x364e43d86150a32 0x18546cac58711cd 0x7142f64d9790f6)) (q (w 0xc7c6cb827d041a 0x35e46088d93135a 0x34c445b862b0c52 0x36446c6889110c6) (w 0x182c45383211a7e 0x10fc68e4d799072 0x35e435c86630a32 0x185469f8d911b1a))) (q (q (w 0x34c445b869710f6 0x20e430588a710c6 0xc7c6bf4d3f8642 0x18a4608858f1afa) (w 0xa8414e8d670cae 0x1fc44318d31116e 0x1ae42a28d849af3 0x1a5c6b38d791a46)) (q (w 0x1fc43058d31116e 0x229c43182a1053a 0x26b428c8d7a9acf 0xa8414e887b0c2a) (w 0x195c36d8c110c52 0x34c445b86971a7e 0x35e641c88a710c6 0x18546bc831f1b29)))) (q (q (q (w 0x18a4150829d10f6 0x195c60886970db6 0x218c69888b71a7e 0x2cca6bcc839114e) (w 0x14042f78967040e 0x353444e88af0966 0x1b6c6bc858908d2 0x34c445b86970cae)) (q (w 0x1fc430588a710c6 0xc8469f8d671122 0x12842df4b339072 0x363c2b7850d1a9b) (w 0x359c4488b3316a6 0x34fc15187d30362 0x229c41c88630642 0x131c07489a28643))) (q (q (w 0x1b6c333869d098a 0x16b424584870caa 0x2cce3f8887b0c2a 0x19846c18639115d) (w 0x1b4c29b8b330b52 0x1fc430f862506ba 0x1b4a5a9c8630c16 0x359e29b8d3f86ba)) (q (w 0x35e630f86250b5e 0x2496312835d1249 0x10b410980450419 0x122c3ff89a304b2) (w 0x2d146bc857d124a 0x21ec30a8b5315da 0x218c45b860b0fe2 0x1fc40cc8320808b)))))) (q (q (q (q (q (w 0x213a216c3210b66 0x132c06f80eb1692 0x11242da49258b4e 0x15f45f68445124a) (w 0x196c431842d0ae6 0xc8443d80450cae 0x22dc41c860b0fe2 0x218c1ae8c3e808b)) (q (w 0x22dc216c61f0c4a 0x196e29b86b28caf 0x2242492c5690d65 0x350a022c0450cae) (w 0x21ec30a8d8115da 0x197c31f8aad115e 0x182c3f886630916 0x1a7434f88e68caf))) (q (q (w 0x122c24386590db6 0x16b25a9c87b0c2a 0x187c3128b531ace 0x218c150829d116e) (w 0x2acc45746578cae 0x182c310865d0c72 0x195e2c0865696a7 0x22dc32b842d1121)) (q (w 0x11641c8321008a 0x10b62a085811665 0x10b444885811b11 0xe940d387d2885b) (w 0x239c12b8863158e 0x230c50c8369063e 0x1bfc088887b0c2a 0x348c2d186d70d62)))) (q (q (q (w 0x1aec19e85430a76 0x182c3f8842d0d72 0x2d4c44e46578d2e 0x1ae432b85790b4a) (w 0xc840228697085a 0x1bec4f340459072 0x1ae2216c8630643 0x22ea32bc6990a32)) (q (w 0x20e64538045085a 0x23824f3c6f913cd 0x2e2a50cc8c50272 0x196c2d74b338332) (w 0x279c45b4b538332 0x1c5261fc0451176 0x355a6b3c119023e 0x189426f868d06ee))) (q (q (w 0x22ec21b84330c42 0x20e443185a3008a 0x2ccc5a988909aaf 0x1fc441c8863187e) (w 0x2c8a61fcd57113a 0x218c2bd889d0d16 0x18843128c3f0ade 0x11641c80451176)) (q (w 0x20e634d833f0d75 0x30fe30186051a89 0xe726a2ccd51121 0x1bf46a2839d8ab6) (w 0x22dc45387f110c6 0x355e67f88ae9a8b 0xe8261fcc3f0089 0x114088830d06ba))))) (q (q (q (q (w 0x22dc1b488630dfa 0x14dc19e86d49af3 0x232c4f284c705ae 0x22ec427889101d6) (w 0x1bf46508a45073a 0x351444e8d7910c6 0x22dc45387f10c3e 0x29161848302873b)) (q (w 0x28b26a2c25311cd 0xc8445d4d798d2e 0x1146a388af1af2 0xe76431839d114e) (w 0x22ba4bfc61112fd 0x18843018605184e 0x351c0224c278c46 0x351c5bf88ae9a8f))) (q (q (w 0x25fc0224d7b8fe2 0x198412a865c92ff 0x7a43a28d7d95ba 0x17a413e804f1a1e) (w 0x199434e869f0bd6 0x25fc4578a2d0c72 0x18546bd889d0d26 0x30fc022820110f6)) (q (w 0xef44a8497f873a 0x1a345e78862987f 0xda4310897f1176 0x14fc473497f916e) (w 0x2f6c4f388ba979f 0x22dc6a388af10c6 0x313c022497f92fe 0xe743f8897f1666)))) (q (q (q (w 0x10fc224865c873b 0x2cce2c688ba92ff 0x229c45b8d3110c5 0xe744f38d6a989f) (w 0x279e62788b710c6 0x2272627c57b0739 0x22441de80eb12a2 0x34f42ea884f184e)) (q (w 0x180c30288af133a 0x309e25085c2933b 0x198a69ec0df194d 0x37c4fa4d47887e) (w 0xc861908b329af7 0x18a435c843f0cb9 0xe7419088629667 0x1332190c89d114e))) (q (q (w 0xafc349879f06aa 0xc8443180450626 0x328437d8862899b 0x32866328d568f3f) (w 0xdb41b58b3311cd 0x1a5c43d86150db2 0xe742c3858f13ce 0x11431086931942)) (q (w 0x279c34b833913ce 0x1336266884f0642 0xc84266879f1175 0x16041ce4321914e) (w 0x313c19044cd8642 0x1bd41bb87028c2b 0x185444e868b0dd6 0x188431284cd1176))))))) (q (q (q (q (q (q (w 0x168c358839d0ade 0x2c8a190c9e70642 0xe7631086250d1a 0x188c30f899d0641) (w 0x2b0a022c0450fe2 0xda45414321894e 0x18560808044899b 0x261236cc0f30089)) (q (w 0x144c022479f838e 0x1b6636c876c8fe3 0x21ee37e85631865 0x29bc0ab824b0db1) (w 0x22424cec04505f6 0x267454d89871406 0xcf435e85370fe2 0x6bc08884cd073e))) (q (q (w 0xc3c69888b70d2e 0x327c36c47f1808a 0x4bc0ad8a6f02ae 0xc3c3f8889d0a12) (w 0x177236cc045035e 0x218a202c40507fe 0x229a36cc8a70db2 0x10b636c88bb085a)) (q (w 0x11201cc03902f1 0xc5a36cc2bf11aa 0x19942f543178202 0x18e4453ca2d0fe3) (w 0x26761ae86fe930f 0x1f4a4f3c39f074e 0x1140ca81ad1366 0x168c08889e7085a)))) (q (q (q (w 0x15e4022830f085a 0x1f4e43188bb085a 0x1a444f3c60d0bf1 0x18845ed88af1537) (w 0x232c4c983d70c46 0x22ec2bc87d306d2 0x20468b4621885a 0x218c2cf839c8fa7)) (q (w 0x137c2d184370866 0x1232310c621085a 0x41c0ac448d8a86 0x142c1fe84fa9647) (w 0xb540e285db0bae 0x227402286230c3e 0xbfc42782b70c42 0x1a4c5f8830f16d2))) (q (q (w 0x188444e8045025e 0x188e1b483fd90c6 0x218a61bc50b186d 0x68c02246d98db2) (w 0x327e2858156989f 0xe3c6994ca1808a 0xb5c06f8ca10706 0x22ec46188b713ca)) (q (w 0x11418783fd06ee 0x188c4318621113a 0x11409786d9109e 0x2c221fec621113a) (w 0x187e30f8625094a 0x18541fe833d1671 0xfd427f461590c6 0x3fc079861f0eda))))) (q (q (q (q (w 0x22bc64f804501be 0x168446188b717b6 0xe7c1b483771176 0x10cc349830f189e) (w 0x168c0228111086e 0xff419e8621113a 0x17b2088c42d10c6 0x114120810703c2)) (q (w 0x224428284b312ce 0x114310889d0222 0x2f2402242418c2a 0x114097824087fb) (w 0x3082120c621113a 0x1a2c2d045ed8a16 0x28c1f5806109f6 0x30dc2f683fd035a))) (q (q (w 0x168c21b8433048e 0x14142598319085a 0x22740888891008a 0x4bc43182410c42) (w 0x116310889d008a 0x15bc216839d1ad5 0x1c2a022c04510c6 0x11ac330406181da)) (q (w 0x19c08f81428147 0x90602782108223 0x1982123c3e1008e 0x2b221cec46f08c6) (w 0x231427183fd809a 0x28a216c1b3094e 0x1c543bf824719ba 0x129c46284e3009a)))) (q (q (q (w 0x1c541ee84e68147 0x1d2433844339ace 0x2a5a21bc61d046e 0x2e8230ac7770782) (w 0x1624271861f88d6 0x1d643cc85488c43 0x107e20f85488c47 0x902312ccdd09c5)) (q (w 0x359c38a84e700ce 0x10de30d84368483 0x1b6629e86990d79 0x7aa193c3270579) (w 0x1d26107821304ea 0x1db62a8856115fd 0x139c427c04f041d 0x1b6a431c11f00ce))) (q (q (w 0x8a40f548918d2a 0x1d2456881cd0422 0x22be3a28748913b 0x46445bc3ad0e09) (w 0x1e44249865c9177 0xf0430b86190ee2 0x1ac03685a71346 0x139c0a1814108d2)) (q (w 0x14841d68443023a 0x335425384c70992 0x2c262b18864952f 0x238c262843d0b69) (w 0x1c5456888629793 0x218a120c73b0482 0x10dc39b800b039a 0xd8c48d41cd845e)))))) (q (q (q (q (q (w 0x10de42e886510ce 0x9040e684250a8a 0xb2c07480e3190a 0x15ec2c68537094e) (w 0x335427384690a32 0x7362538a97023a 0x91a61bcd010de9 0x1cdc1ee886315a2)) (q (w 0x1dfc3ad87610e0e 0x2c2421b42478482 0x94c331443790ba 0x2b0c360869b0686) (w 0x10f42228247086e 0x9042738861084a 0x307c26282cb190a 0x7342bd858d094e))) (q (q (w 0x11a454b80e301d2 0x3354253811d09ce 0x91e1aa8b38839b 0x10de1078ad10421) (w 0x73654b8cad0399 0x268a431c0270e09 0x139c0a18469004e 0x2c260138146952f)) (q (w 0x110c4628521152d 0x313e25384c70992 0x20dc4158c9f823a 0x1092680c1cd1943) (w 0x7344144bc99792 0x7346568d00839b 0x340635b82da839b 0x8e61a282390ec1)))) (q (q (q (w 0x1d223b0c5e70dc1 0x22ec54b4d318bce 0x22ee1d68111109a 0x187430d82bb0ce1) (w 0x34ce0a18c4f10c6 0xeb408881190e09 0x148408888bb1a66 0x131c2648443075a)) (q (w 0x22ee66a81cd094e 0x109215ec7110579 0x160c2c486970642 0x734075883e8643) (w 0x4c04d4d339176 0x18bc35284950942 0x1b442e1817904de 0x1bf42b1887b06ba))) (q (q (w 0x10926abc0450356 0x1a542c58c1f1586 0x1bec1bb868d0dde 0x355c428832110a6) (w 0x38c120856f01be 0x3354420884d094e 0x22ec07588491a66 0x17a43a44241839a)) (q (w 0x239c3a3846f0e7e 0xc86107821304ea 0x1ac5a281850285 0x90666a824101d2) (w 0x10945f687451a61 0x335245dc20f075e 0xc12120c2410af6 0xe9433989351376))))) (q (q (q (q (w 0x26ee02286fd0da2 0x90441380eb1941 0x1dc3d541cd839a 0x34c635787f49943) (w 0x34ce10685e703d5 0x6cc6b5c1210e09 0x36062c98cc49aff 0x1a5436f8369161d)) (q (w 0x86a6c1c92d0ce6 0x9c0168d859ae6 0x14f45d0846b1346 0x4540d98d830fe6) (w 0x138c02684430a6e 0x34c43ef88c5094e 0x4543ef87eb0fc2 0x129c26384c9118a))) (q (q (w 0x40418589409a63 0x1342218d6a9283 0x129c27188c50366 0x1a443b0885e9b07) (w 0xafc17d830106d2 0x45441f81e30616 0xb410784a709c6 0x1d864628d83004e)) (q (w 0x6e26c1c30b12ad 0x6e610785e5115e 0x40418582bf19dd 0x11441f880110ce) (w 0x13243b08115115f 0x34c446284a7098e 0x179421b4761839a 0x14743bb86710e76)))) (q (q (q (w 0x1c144d183c10196 0x124a677c04d0886 0x84c45d8d898546 0x179c600874d0f1a) (w 0x110c677802d041e 0x138c1ec88c5009a 0x178c600478d894e 0x268c065851d0ce2)) (q (w 0xf643c6802710c6 0x129c271804d0886 0x1cec44e40cb918a 0xf043b787770e7a) (w 0xa84316865c8e77 0x1df41f08cdd08d6 0x1d2439f87430f42 0x110c39d802d0426))) (q (q (w 0x484431473b809a 0x110c065873b0e7b 0x231425384e3009a 0x1cee1508be28197) (w 0x22ac45e86731259 0xc5415f86af0602 0x1e861878c948f1b 0x1c1a3c6c78d10a6)) (q (w 0xb456887350242 0x1340d98211041e 0x6cc3c681e30e7a 0x1342218537022a) (w 0x129c27181b30196 0x35cc1f040cb918a 0x1e144d1877b005a 0x138c0268ba108d6)))))))))) (q (q (q (q (w 0x91a39ac8c5094e 0x70440a473d8202 0x214c1878377125e 0x1e36022873d1092) (w 0x110c08a81b30e6a 0x734065853d118a 0x11ac5d0878c8e6b 0x14f439a80271346)) (q (w 0x6cc69887610196 0x13242218115039a 0x231425384e3098e 0xadc46a88608197) (w 0x186c3f7884d0ce2 0x129c0e680cb0c3a 0x1cd64a088648197 0x1d861ec81e511cd))) (q (q (w 0x150440ac735107d 0x86a44ec1cd0fc2 0x34643fa48bb88d6 0xbfa496c7df0fe6) (w 0xbea568c30f06ee 0x9c10781e3145e 0x2d344e481c51afe 0x1f6c3ef87f3060e)) (q (w 0x35aa517c045022a 0x6cc5f1c4e3009a 0x11ac2f3821a992b 0x78c17d83690dc2) (w 0x3254013802d041e 0x6cc5178115062a 0x1cea64ac4e3009a 0x84c14c839f06d2)))) (w 0xc3c5f18027005a 0x325442881a306ba 0x138c02681b3145e 0xe77)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,9445746396616225054880),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(26,1044953874766020741),(28,8117454704923626340485),(34,235),(44,13825794191),(48,119989023840511190087385094),(56,19948751844240868136501252),(62,8560068465856640852101),(79,5476483349289677751891024563798022),(81,17282032983742503476604600765921771524),(94,7674638250120938897544),(101,3407702333959340040817175137951764),(120,130857454854319),(136,391835709247488007),(182,69827176489057),(185,8117549265121833009292),(217,548888),(218,27112816739),(219,26643054691),(220,31435724085085068981239814),(221,2515281262251981731508037960171586),(229,1315075283132653572),(230,756661917842055193),(240,810742502202318980),(244,1324083581899038726),(245,1324114368627269638),(248,8634116660276118233255),(251,8560329705974398263431),(252,26106183779),(255,1035923583082487942),(257,33249297426094274868748325),(267,184665178586120209),(268,1035925232752582793),(269,262474119257666047147430658054),(277,122609573044256),(282,4685909891720273322016),(284,4575269945379467411500),(288,6198574430962116272153),(291,12953493652),(293,7969822193993922060423),(320,57179973738535),(327,123706870472837),(328,1144052860663316666),(342,1013431976379072665),(345,864788446912544809),(350,19949416080169151068422148),(352,846779546632364201),(380,65289927187891973176606855),(381,104465954029718),(385,1107989974287294614),(395,815244452025278614),(400,79328117714731251028505786785693058710411083075616774),(403,1819488887564034066),(407,51682885394454),(411,1108009767241474203),(412,68727664451629),(419,106115422920873),(422,7895967663704337744023),(424,1139539361270186146),(441,9408893426020367302818),(445,1148546560659128482),(448,8265123243004034801759),(451,7969822190145161552008),(456,2535571103424878000936832075251758),(457,7969961819876021706900),(458,65289927318509556509859976),(459,129757540425892),(461,26374619235),(462,57180980633648),(469,80273342496835),(473,16913375373),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(480,178125984538628),(495,1468220762757849094),(496,1468229558850871302),(498,1148545463832297679),(504,8302007728900203028615),(507,1035945575865442438),(510,21460868502577773818322948),(514,129755728085129),(516,7268845915344198615188),(527,12839492374438441771084),(530,15053020595190753755202),(532,923326993851793540),(534,28412966877247168307175428),(535,932334193106534532),(537,1012666085185398941849200246788),(538,986377388634980484),(539,88255421988844984502124548),(540,119860593524899),(553,1153060606586691772),(563,436900846203305999),(582,563003284902903825),(600,14499546213186808733714),(607,981902380739747986),(614,105011884302423),(624,140204713033921),(635,999917878962077846),(638,123709488226454),(656,52232909922324),(666,1139534415481462938),(741,5704802357),(743,140204712665261),(744,69827377815649),(745,83019638169685),(758,7932928706946014584982),(761,1139538264241643693),(762,9408979019154983493822),(767,1071984270166769830),(778,8275532635339373413657462557917188),(783,572025878461669447),(784,572025877991931983),(785,307041169819187842248950251586),(786,98531217857769513719308294),(790,1639378441399271468),(794,138554371571884),(801,314470321470415540720478142508),(805,139654017630414),(806,139654017630382),(807,131407076245678),(808,139654017433774),(811,68726725271643),(813,14430150749),(848,15053110685878018850874),(855,140200686035094),(857,14765711573),(876,68725584339004),(888,1153061708313116862),(889,108313439240333),(898,2804215883863232135172),(899,1751936540138848260),(900,1769950938648330244),(901,1787965337157812228),(902,3837138962656239230993),(903,1751958533056086060),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,7748447747163028619411),(913,69822476674246443893792855),(915,3318037),(916,101715093651496),(919,3350811),(921,3350817),(922,105565264224380),(923,3285285),(925,1183181601558751773667101814160824323500349198901918760983),(926,12953493657),(928,3252519),(930,3350823),(931,1769972931565568044),(932,88859885123832280323784710),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(939,14499618272979467206722),(940,14794766178158820032578),(942,3219773),(944,144296839210555928168030771995941166981159),(946,3350845),(950,123709890871488),(952,3252549),(953,3285317),(954,3318085),(957,3252551),(958,3318087),(960,14942340130748496445506),(961,14295441555),(962,14610298737421724516418),(963,127008022667411),(964,1013430876867518624),(965,972895731307823239),(966,7121132345666703196212),(970,544472392338743929706584993514618278592562),(973,15503909033),(975,17614360195764928003623259366209241092),(976,1148524018992881814),(977,80273342496875),(978,756685010740740136),(979,954843394345042004),(980,105562915258500),(981,1134987379439861884),(982,200665972908036),(984,1143994578694602878),(985,963850593599782998),(986,1035908187637710950),(987,684627416702812184),(988,1008886589873487968),(989,810728206269186100),(991,15503532103),(992,8634116662475946819734),(996,77078356106882334946771104),(1001,6789163015433339715717),(1004,15053034108739421585474),(1009,761196308224704647),(1010,4612176960270029594628),(1016,554003234286264358),(1019,7969961822626411495577),(1021,1053966022292480135),(1023,37480722203628425615786028),(1025,631425893227580087885223968928),(1027,569517707998579925212902785177),(1028,9445881510650816430255),(1030,76473192180267822750122129),(1032,9408893443612687483033),(1034,105563384938548),(1036,138554371711148),(1038,54429382639636),(1039,633902377769191260138602070178),(1041,68725181653069),(1046,105563385159812),(1052,68726724976693),(1057,8338811117012024787004),(1063,3837242545447534395399),(1067,2150098844208105591415719610859524),(1073,2804215883863232159750),(1077,2150098844208105591415721020260358),(1079,129757941899301),(1081,70125667260755597067354244),(1083,1044962122311188646),(1085,139104060448961),(1086,1044962122311188649),(1087,9445872513899875238061),(1089,77077654905419305472770198),(1091,7859069664260307075112),(1096,137997233012830),(1102,475419753807369507615172894772),(1107,4685968447862754492454),(1111,864775251162021940),(1115,342311506039324676),(1117,274854729019115365490154291206),(1119,463924093772251215),(1120,846777897163497605),(1121,69827377741886),(1122,51682885672982),(1123,779213455983067284),(1124,9076770979995400183955),(1125,69825297276990),(1126,77077323026176458423279776),(1127,1053947328648847525),(1128,53332152991769),(1129,382838957635182617),(1130,106115020243097),(1131,1148536666665402575),(1132,1071984270166614182),(1133,69827176489022),(1134,103366241099924),(1135,1153061709319864540),(1136,50583374045204),(1137,123314344747336099095494722),(1138,118211795656837),(1139,262470492037476332793191841836),(1140,70124745022643199228035236),(1141,977380085454241844),(1142,1148557007965921468),(1143,1153061709319733436),(1144,1148557007965921461),(1145,119307280056404),(1146,60480052396080),(1147,119307280056406),(1148,15637938216),(1149,119309897769044),(1150,129757540286633),(1151,12416393256),(1152,12415467544),(1153,140754468642997),(1154,1017919075747807272),(1155,9076843046387410722982),(1156,1040449725516685462),(1157,69826371108947),(1158,572017632124526662),(1159,101716972601368),(1160,1013428677710069965),(1161,119309897769056),(1162,1144033612632408160),(1163,1153061709319864508),(1164,3837386660635610390535),(1165,1148557008301686972),(1166,1112492474403037332),(1167,8633945523490613698722),(1168,990910679573176468),(1169,9482765992150951502020),(1170,16980304085),(1171,571983915231563073497886507032),(1172,103366442524819),(1173,968383332164452484),(1174,7121127828872801714200),(1175,1148522370933604502),(1176,855785095612776583),(1177,534850247008244319655849689222),(1178,633901773306272447823716139170),(1179,84122639433780),(1180,1139529467276443796),(1181,9445746396616224669841),(1182,139654017376430),(1183,69822808715641422282408068),(1184,16980025497),(1185,855785096015585430),(1186,810736453881167924),(1187,954851641957023828),(1188,963858841211764822),(1189,9076770979995400429718),(1190,10805780576),(1191,1044936279962443912),(1192,47834460618772),(1193,69825498669118),(1194,116010826121366),(1195,1148519071995969686),(1196,382843355748802580),(1197,1071983716921057446),(1198,633896030576569881606447734944),(1199,968375086901149846),(1200,118209849352342),(1201,1143998428126150782),(1202,9445872482560236716185),(1203,118761551708308),(1204,7932820611758193541265),(1205,6493974569610265034885),(1206,7969822190145161576593),(1207,1044959372391325892),(1208,7121289990348647751840),(1209,7969822190145161461893),(1210,127558517170340),(1211,127558517170213),(1212,45633759518740),(1213,53332153090118),(1214,743151116342337574),(1215,60480119611469),(1216,9445881522749001547998),(1217,262468981064678267941168398340),(1218,2150190453584585897409895756611588),(1219,572014334193680422),(1220,9298212983020935807172),(1221,76171071437359852419358856),(1222,9335106447525834768546),(1223,959382182504931349),(1224,101167217803412),(1225,572010484829143110),(1226,69825498578969),(1227,1139538264241840324),(1228,9335160511064610136211),(1229,869295895300423853),(1230,1157564757244911805),(1231,1126026915603955899),(1232,7121298997546894991409),(1233,32039854985043497856811012),(1234,137997232881726),(1235,138001528119390),(1236,631420149206582900915682164886),(1237,69827377856604),(1238,69827377725500),(1239,1148557008368713906),(1240,1148555905367113890),(1241,53332622442513),(1242,114905475416096),(1243,9445602263833815408807),(1244,414377898519330836),(1245,42041399453610741073401535833182568598),(1246,184665178586136593),(1247,88520819679252),(1248,563017029805252677),(1249,1035926878865449012),(1250,103366241099940),(1251,58337681405931763667304593),(1252,12349513901),(1253,67623992074260),(1254,563009333223923732),(1255,8633945525140149616802),(1256,105565801324718),(1257,68725651431484),(1258,563000536661000252),(1259,382843355278901268),(1260,828761849185280148),(1261,382835108740366361),(1262,8117414157133011886213),(1263,1148557009039884481),(1264,1139538264241578148),(1265,108307600261140),(1266,69825297104947),(1267,1108016365720846534),(1268,74356280566222827522080855),(1269,1139534415213011092),(1270,53327991848968),(1271,1126004373065261210),(1272,9445881522749001547966),(1273,1071984270166507591),(1274,47830903496724),(1275,8707908162161353261224),(1276,139652338819167),(1277,1044959372659425413),(1278,238708374114467845),(1279,53332153073696),(1280,563000534983155732),(1281,120960776315013),(1282,14430150804),(1283,123709823819986),(1284,66498779337643682792120370),(1285,9371909852130196578344),(1286,1126035161941188755),(1287,127006479278120),(1288,62870046267194771252543621),(1289,999917878962200729),(1290,8301863588420205617300),(1291,828761849185075333),(1292,3468402264857574121497),(1293,67625669918740),(1294,127558517104804),(1295,68010194893611054185111712),(1296,8560262142083107954821),(1297,117658684162199),(1298,495453140528291910),(1299,4058752127208035762198),(1300,139101174407337),(1301,423386199231766547),(1302,69827176489054),(1304,117657945956485),(1305,9408915964908889538722),(1306,633897540553135672388972970128),(1307,74357239914028594649227462),(1308,8560118005452407775367),(1309,1040455223679320279),(1310,66498779337645340180627590),(1311,118761685827731),(1312,42373889006622803336390581270682534036),(1313,1148555359034204353),(1314,1107989974085869718),(1315,1053948428361777314),(1316,1107994922089595015),(1317,756688860172288040),(1318,8117414164280978440340),(1319,7969862722541807911060),(1320,810732055700734004),(1321,1139534415213011140),(1322,77379886400858658216100000),(1323,554003234286264390),(1324,9445746396616225038496),(1325,9445872500154570481824),(1326,118209849352345),(1327,9445746396066469306528),(1328,609136019573626444637395026073),(1329,972878685320454277),(1330,9076870067985174544455),(1331,9408839397120100843670),(1332,105011884302430),(1333,1144052858179518559),(1334,1107986675349635095),(1335,7969822190145161576581),(1336,972894630654935133),(1337,77380513828852892930793632),(1338,1040435979876712623),(1339,1139548159779283132),(1340,633896029395852146902847193233),(1341,1148524020201046182),(1342,9076811516241478590614),(1343,124257968619629),(1344,1035944471051493460),(1345,69827377684542),(1346,9076843046387410083975),(1347,633901771793477300343650123924),(1348,69824827531286),(1349,1022420481855627428),(1350,1148545463831830663),(1351,30830486412040401280090116),(1352,1022418282630906004),(1353,8781690634858913120422),(1354,77380070868302694383476896),(1355,144295509982560145065731078566757397610516),(1356,9408852906269715513494),(1357,130857387704518),(1358,1143993478645424169),(1359,76775866208405513366061204),(1360,1108016912322150575),(1361,9445881522744840306863),(1362,1040435979876737174),(1363,8560329700476370092167),(1364,9408852906269715611798),(1365,101165136601127),(1366,572016533284118576),(1367,105562780344361),(1368,9408965512753543889007),(1369,15973802199),(1370,9445602261634188050582),(1371,77077654905420954740211862),(1372,8117414159882596286597),(1373,626464157735029013051152777296),(1374,684626311486185496),(1375,549493036447842323),(1376,20771337580031890127038055711911231492),(1377,563017029335531597),(1378,9335106449725394895010),(1379,468396903651024913),(1380,19949194593124084025966596),(1381,9445602261634255282336),(1382,138004548583588),(1383,9445872506202152796324),(1384,9408947469215023177878),(1385,846777897163571333),(1386,9445881522749001416894),(1387,752191854459879465),(1388,8633945523490613641361),(1389,7121289990348714803263),(1390,15053020599039849799746),(1391,53332488708128),(1392,7181500464),(1393,68009936535594184767242373),(1394,76171071275208273185276037),(1395,50583642480660),(1396,81919321194564),(1397,53332421550148),(1398,572010485097603104),(1399,727940178934465571109608914950),(1400,53332421550112),(1401,46731391868947),(1402,106115490029732),(1403,617050326775963684),(1404,1153060607593251003),(1405,7969930302377627287687),(1406,1139529467276443853),(1407,119860593524928),(1408,1144034165945630846),(1409,936845490254913669),(1410,9408979023552426025150),(1411,557140121031340012155456602132),(1412,310765968152494085),(1413,130299510718544),(1414,69825968529475),(1415,1107991623957389462),(1416,53332488593440),(1417,69827176415291),(1418,14647097636780345917465),(1419,7181500496),(1420,572016533284118608),(1421,16912310332),(1422,1747430194417139756),(1423,76170591646364754410602656),(1424,123315045840711638001000514),(1425,65289853400911829846261893),(1426,8389484636),(1427,120960709206164),(1428,68725651243067),(1429,9408965508355497582782),(1430,69827176046639),(1431,69825296998447),(1432,1148557009039663292),(1433,563017031013433421),(1434,12433582936723997425730),(1435,127008492937429),(1436,106115490029716),(1437,1108007568553975958),(1438,1135025313731870844),(1439,9408884439712303276198),(1440,68725651152941),(1441,468430992672219143),(1442,382828510462550021),(1443,3837386691975785865248),(1444,139101174407316),(1445,1182067456647239044499895981469228862462279684),(1446,139101174407332),(1447,168797668150216573936684183442075429158916),(1448,1153060607593250995),(1449,968391024383344665),(1450,8523702366),(1451,69825297277007),(1452,1153060609606778989),(1453,572024229395554336),(1454,563017030878765101),(1455,108312969494662),(1456,220702222412103702),(1457,9076838520244573429910),(1458,127008023158934),(1459,69827377766462),(1460,968380035508904086),(1461,990909030104334517),(1462,105011884277854),(1463,69826370846779),(1464,70730204196258027511496836),(1465,981902380337037398),(1466,118761551470739),(1467,118761685926023),(1468,752158315127275528),(1469,14295769269),(1470,131400163344478),(1471,69825901289497),(1472,8560329700476840444040),(1473,1144052852139499615),(1474,122408425186410819356295234),(1475,119688342092277903713206338),(1476,631423777755100336306609701014),(1477,563003286044188704),(1478,103366442524835),(1479,106115221594275),(1480,9335065929974877429893),(1481,68726725247067),(1482,1040453574210543766),(1483,77380661420849021262217422),(1484,972890232742617221),(1485,1144052860663341242),(1486,122060287959175),(1487,69823657410009289765077124),(1488,69827377872990),(1489,122604070322279),(1490,1468220762757849127),(1491,468430992672694351),(1492,98414478770258),(1493,7674638256168252850309),(1494,53331683303456),(1495,9076653869361316356265),(1496,1107989974488645798),(1497,38884482953724090928020864300525830295),(1498,119859250946199),(1499,9445746397715736682656),(1500,113261375840399),(1501,6198795139782940852264),(1502,4381456091033309995744568806506536),(1503,7969822201690503454853),(1504,77380661434355422365843618),(1505,572014334193565744),(1506,122601385640006),(1507,9335065929974743072916),(1508,8275485590897981956027835883208736),(1509,9076798002144061571225),(1510,131404995559591),(1511,17614238568165740802326436309092384812),(1512,74356907868122320655925398),(1513,1148544911525953705),(1514,486445940870610961),(1515,7785255666367503343748),(1516,6678527591384127406120),(1517,69825901346878),(1518,7969822190145161560199),(1519,1044943978355105801),(1520,135805256892580),(1522,53332488675408),(1523,806236701269721128),(1524,7121298997547969650848),(1525,103912372674652),(1526,307042379040141845761037533250),(1527,6789122479188201316485),(1528,968389931314954393),(1529,815243901531111464),(1530,120960776315028),(1531,140204712829121),(1532,609123930094042342363931639848),(1533,999917878961578119),(1534,633902378470036933849577357485),(1535,7969952820925654245509),(1536,69826371084375),(1537,101167217918085),(1538,1144006670839177256),(1539,123709823819924),(1540,120960574963860),(1541,69824827531289),(1542,9445872506202488479932),(1543,563003285842878496),(1544,69827377872958),(1545,69826371051545),(1546,1013402835629580436),(1547,990910679573217413),(1548,7969822195093433688197),(1549,6510329873),(1550,53332018831392),(1551,50033618206745),(1552,7969822195093433688214),(1553,66498963782546636447826053),(1554,589329282504707858800415850583),(1555,9445746397716004733073),(1556,9445881514501254799550),(1557,8560329682881567031432),(1558,972891882010124421),(1559,8523368657784919343254),(1560,8560239617486827618436),(1561,1153060608667254977),(1562,1153060609606779073),(1563,631424986976067842365201383504),(1564,8301863588420205617302),(1565,1148557009979408577),(1566,869298094323605652),(1567,108307734503444),(1568,2576128491667288936085707345477676),(1569,77379554490087314904318097),(1570,1153060607593390268),(1571,53332622934041),(1572,9076798002144061571207),(1573,9076770979996205637767),(1574,9445746396616224137297),(1575,32039744336098752479805460),(1576,81917643235378),(1577,139102651064525),(1578,53332622385169),(1579,1139529467276443801),(1580,121506840191070),(1581,1139516820744904852),(1582,8634089656273022886021),(1583,15101239444),(1584,8302034753247350726816),(1585,534838459649385091711076327509),(1586,69827377815614),(1587,106115020169364),(1588,81919455436868),(1589,120960574726297),(1590,1153060609606779053),(1591,1022438075987951764),(1592,127558852575396),(1593,1153061706366836926),(1594,4990022473165680938140083596443780),(1595,1139538264241610925),(1596,53332622811168),(1597,118761685950612),(1598,9076798003793396162710),(1599,7969714099905612644487),(1600,53332488675360),(1601,1777731),(1602,5839020054),(1603,968378385436033174),(1604,1148557008301646017),(1605,6510272579),(1606,7969822190145161576583),(1607,972878685320454279),(1608,8302007711854148894856),(1609,32039854985043497856811029),(1611,1108001519562064022),(1612,9335065929974743187652),(1613,1148557009039925461),(1614,1040432680939102358),(1615,3911101603527679746068),(1616,9297848144166145523836),(1617,98410317651988),(1618,810740302977540228),(1619,12148088980),(1620,1139510223473770644),(1621,1008928926910300366),(1622,12953493525),(1623,981901280825409620),(1624,954847243642388564),(1625,139654017433777),(1626,1040435979876712614),(1627,47834460635158),(1628,8560118009301034016903),(1629,887308094182588581),(1630,88859885128367218314510342),(1631,15503769769),(1632,1135008822265348120),(1633,563003285440069692),(1634,981897982155882520),(1635,1053966022494265479),(1636,633901773896631326170330546338),(1637,6789194545579406041221),(1638,563017029805056045),(1639,7859141725702904250504),(1640,7859141730651176378516),(1641,51682885648409),(1642,51682885672985),(1643,6789122479188201341073),(1644,563000534513369133),(1645,16040902799),(1646,1468229559052197894),(1647,12876304794493026664514),(1648,572017632124526614),(1649,9076667380160198467753),(1650,2251609936497372893390938420232236),(1651,9076770979996205891737),(1652,8560118009301033877637),(1653,53327991848980),(1654,262463237744553761983627837444),(1656,1148541614467629209),(1657,37479504623934621553623044),(1658,6789163015433339715732),(1659,572025879535558743),(1660,563003285574426644),(1661,1067474069577007252),(1662,117112082473108),(1663,135255904018601),(1664,4612176961917619044372),(1665,53332488675353),(1666,626473528607488220476518711446),(1667,19948161548430509430849540),(1668,9445602264933327044669),(1669,1153060609606721724),(1670,1130524467044843668),(1671,32038674249289998237229062),(1672,572017632325853246),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,6789122479188201242757),(1677,122060287959187),(1678,262472305979671137239970709570),(1679,38883833842328280688153713251624009861),(1680,7969862734087149789317),(1681,572024230133956687),(1682,14647012045846229434372),(1683,119687567288493311217205314),(1684,99517748945029),(1685,631424986976139924156146090146),(1686,120960574496901),(1687,69824827506713),(1689,5963303277597003422898418415337478),(1690,9445746397715535364256),(1691,15973802153),(1692,563003285440184340),(1693,8560257638483614703761),(1694,12148088853),(1695,1139548160517701825),(1696,2150190453584401461496005454520324),(1697,2150158272886700134584117446836249),(1698,2150158270771006118243477641109550),(1699,486445940602413104),(1700,13745237663752),(1701,53332488167441),(1702,8302034753247350358161),(1703,13745371881480),(1704,262472305868950137102397882384),(1705,382835107062530056),(1706,1044949476047913093),(1707,1139534415682609300),(1708,3837161484502867968005),(1709,968378385838686361),(1710,8301994206005149507717),(1711,2251609940426824538008949281472556),(1712,69827377856572),(1713,1328598175166021636),(1714,427876601364160532),(1715,15089828501747556081668),(1716,572010485164728400),(1718,129757540286501),(1719,810742502202318997),(1720,32989308690468),(1722,382843355748802585),(1723,572008835561693263),(1724,69827377815646),(1725,81919455002649),(1726,1010192321428087877940015546413),(1728,77077323039681759478480920),(1729,9408654726992101580950),(1730,1237835655523813617473594171880101592713723910),(1731,572025879065780257),(1732,101553310987325458780397609),(1733,831924723608170158328480210953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612076,get4 s2612076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c517c6a31875 0x1cec496873d10a2 0x129c46281cd113a 0x150429c84430a6e) (w 0x21344a088b48e77 0x32c2a0873b0fde 0x73425384c70992 0x261c5558bda8197)) (q (w 0x1cd639a87e08e77 0xe8a44ec1fd0bf9 0xbfa4d3c6d1134e 0x2f8e339869516da) (w 0xdc41ba81bf0499 0x30ee02282ff0602 0x325601180290425 0x1cd2677c30b0fe5))) (q (q (w 0x361268cc1cd0d62 0x10b423580230052 0x21942a2853d1742 0x7340d988611a32) (w 0x129c271804d0196 0xa45bc4d19918a 0xafc2168d830046 0x219c3f088c5022a)) (q (w 0x187430d867096f3 0x73468c8b789a63 0x25043fa4b798196 0xb2c65680ca9283) (w 0x19725bcc2cb16f2 0x55a656c46108d6 0x244c6314d198a26 0xa6c3a54c6380c6)))) (q (q (q (w 0x185c4d588b49ad7 0x138c01583fc9ae7 0x6cc25388c5098a 0x35fe06581cd07fb) (w 0x1f825bccb790596 0x2de441f4d83839a 0x71c12982da9b0b 0x2c4e34f8b129b1b)) (q (w 0x363e6c68b2f0e95 0x1b7c235869d0849 0x218c1094d918dc2 0x36441b6874b038e) (w 0x13242218b131b1e 0x13438a870b098e 0x6cc46284a709c6 0x23140908b551b1f))) (q (q (w 0x1d0451687489b27 0xae412982750e96 0xb6c109820f0cd2 0x364c0e4802705b2) (w 0x129c271804d0992 0x36565aa8d93918a 0x1d2c1b686410dc1 0x27926ccc1c71b2f)) (q (w 0xd143a582d506da 0xa846994d9b8ebe 0x25fc2a44d338452 0x25fe6cd8d331802) (w 0x138c0268b131b32 0x2d5435888c5094e 0x366c15082129a67 0x34cc6318b131b32))))) (q (q (q (q (w 0x1c2c5aa86b1129a 0x1c2439f80050f3a 0x129c271804d01ca 0x6cc6ca80ed118a) (w 0x318e0e68d831b0a 0x45468cc30f1a31 0x251446280df0fbe 0x73406587df1092)) (q (w 0x26ea699cc6316f2 0x2db44dd4b5196a2 0x1bf4368867f0d2a 0x158c1ae81ab0fb6) (w 0x26ee4628115039a 0x19cc33f830f1875 0x1bf436a86310da2 0xaec16b8d83867a))) (q (q (w 0x14dc46281151b1e 0x36565aa84a7098e 0x36540e48d8305b5 0x131c29b88c5022a) (w 0x2c645474d83894e 0xf0420d843d088a 0x143bb80e501da 0x71c5898d969633)) (q (w 0x3940768b550e16 0x231425384e3009a 0x138c0268b189b2b 0x25fa58cc8c5094e) (w 0x365458c84c51626 0x1e7438586b116aa 0x3b4384873f000a 0x231425384e3009a)))) (q (q (q (w 0x26ec0d98d8301ca 0x25fe6998c63039a 0x23140e481211b1d 0x2aac4f249bb914a) (w 0xb6415d8863041e 0x4540d9830f1376 0x1fac46284e3009a 0x129c26384c90886)) (q (w 0x8443cf80a29377 0x1f3c1518b130426 0xc3c0a98cd700c6 0x229446281150366) (w 0x253407280ed01be 0x34cc4bf87eb1376 0x34623cfc1cd18c6 0x21246c281af01be))) (q (q (w 0x2de40e680cb0fbe 0x22d24bfc8c5022a 0xd124ddc6191742 0x1d6c3a485e71742) (w 0x36343a5870f0e82 0x83c10982b904ea 0x72401382d905b6 0x132446284e3009a)) (q (w 0x26ec6c94aab894e 0x1e1429e85229633 0x2e84561818908d6 0x21940c4c6971186) (w 0x3b4072870b1376 0x34625bcc1b3009a 0x62445487f3035e 0x3b4072870b16f2)))))) (q (q (q (q (q (w 0x4540d98b1901be 0x231425384e3009a 0x7343cf897f1376 0x1cd639a883e8313) (w 0x1e023cfcb490fbd 0x279436d832708d6 0x1d22193cb550cd2 0x83c3a587610e82)) (q (w 0x11840c185b28ec3 0xa843b049bb9b22 0x2bac597853f1626 0xac0148c95098a) (w 0x2d540d9842d0046 0x231425384e3009a 0x2c660c481cd0196 0x1b7a5bcc8bf1345))) (q (q (w 0x33cc631c69f063e 0x71c6c782bb05ae 0x150429f84c90392 0x32565aa84a7098e) (w 0xb6415d8aab1b1d 0x238a555cb55192a 0x26ee5aa853f1376 0x32560c1843d1b21)) (q (w 0x26ec26285af0b5a 0x2d540d98aab000a 0x231425384e3009a 0x6260c481cd1632) (w 0x1c12555c24710a1 0x2c6622181b30392 0x1c12679c68d15a1 0x346626384c90886)))) (q (q (q (w 0x231425384e3009a 0x1d6c29e83449a67 0x363413a870f0ec2 0x34cc013820f0426) (w 0x2c6416c82db0572 0x131c26484430366 0x231425384e3009a 0x1e643b983c08eb7)) (q (w 0x7e23b9c4430a92 0xf044d1876f07b2 0x110c3b986b50ce2 0x2314090875a8ee7) (w 0xadc56888608eb7 0x1fbc45c8d310d1a 0x32c46281150eb6 0x1d6e0c481cd094e))) (q (q (w 0x200258cc68d0609 0x20041bd4d3386ee 0x1d2a6c1c04506ee 0x18b26c2c2a1053a) (w 0x14f43c24d8f8892 0x360c58c4d918a8a 0xa7e14f8d6a9b27 0x229445c881110c1)) (q (w 0x35ae022881b0fde 0x21726cac30f02a5 0x67c04f4d978ac6 0x9d4683820e9b33) (w 0x6cc385874b053e 0x35c619f8d709b37 0x1f7a6cecd070e91 0x360c35782fb061e))))) (q (q (q (q (w 0x107e20d841e9b3f 0x368613e827f0321 0x83413c82770321 0xdbc04f4da39b42) (w 0x6426d2cda3013f 0xa7c13c8277033e 0x197c6c4865c84f3 0x18b428e86710bc6)) (q (w 0x13420f8a8f0a92 0x60c05b4d898366 0x844683809d050a 0x178c13c809d8366) (w 0x26143a5815f0ce2 0x1c2c398872b0d42 0x2d213cc1b3009a 0x366205ac19f0302))) (q (q (w 0x19c419583290546 0x178c32e41818462 0x60613c86630302 0x10742258449087e) (w 0x1e4c0e382d11b12 0x1c2c398871f0f5e 0x1343ce841f151e 0x83213cc0c70366)) (q (w 0xa160d989851b36 0x1982057c0af0cc1 0x179c05781910156 0x6cc109820d1a0e) (w 0xa7c0cf8da4815f 0x8a41b780af0bcf 0x1c7c3b482b9050a 0x2a3c6b5870b0e62)))) (q (q (q (w 0xc7c0c840af8366 0x83405680a9053e 0x19c40dc85e51a0e 0x147428f80af05aa) (w 0x2a3c6b5870b0a92 0x972057c1b3083e 0xb3c0af82850bce 0x1cac38f87690572)) (q (w 0x35ac0d9870b0e62 0x19c42f2820c84bb 0x14761a286a104a6 0x83405680a90321) (w 0x19c40dc85e51a0e 0x2a6192831f0646 0x112412e82d50a3a 0x9e4057841d0896))) (q (q (w 0x1d7c3ce841f151e 0x6cc02680c70e16 0x2d46d040ad9ad6 0x1c2c398809d040a) (w 0x67c5a5409d8366 0x1d2c04e829f04ee 0x234338869b02be 0x1cac38d81c705a2)) (q (w 0x6cc063870b0e62 0x1c2c14f80a2811b 0x1cfc3a48d071ad6 0x129c271804d0e12) (w 0x2346b881b3118a 0x118423583d9036a 0x2b42a2853d1b22 0x3b4388870b000a))))))) (q (q (q (q (q (q (w 0x35ac02681b3018e 0x23646284a709c6 0xb4416986c10301 0x1c2c398871f038e) (w 0x31c0d9804d151e 0xa141a0851c813b 0x2a40d9870b0ebe 0x2a3c04e825d05aa)) (q (w 0x107421e8445088e 0x23426287050836 0x31c02680ed000a 0x129c2718d6b0366) (w 0x1d6c0c481cd118a 0x10f42228662811b 0x236046897e813b 0x1f6c3f98ac511d9))) (q (q (w 0x111436040a3808a 0x218451788b48153 0x218c6ac40ad9172 0x2de40da40af8e0a) (w 0xd141928d310ce2 0x1ddc3ba81c70eca 0xaec1e082d705b2 0xddc58c40b58006)) (q (w 0x9d43b088b910c2 0x83c15b82b903c6 0x2bc0e48d8d05b2 0x130c05a870510c6) (w 0x138c02681150366 0x14fc29c88c5094e 0x8346d181ea815f 0x2d615c82d102be)))) (q (q (q (w 0x1a8419583290321 0x1e5205ac0b50ce2 0x84c0f582d10462 0x60c0cd8d070422) (w 0x1c2c395800b016a 0x6cc06387090e7e 0x22fc235846d036a 0x138c02680c70e22)) (q (w 0xa7c6ce40b58366 0x1cfc38582b905a2 0x19720c0c1b30e12 0x19c4350822d1b1e) (w 0x1c440da87af0302 0x11ac05a81b3018e 0x2b447188bf08c2 0x2bc26480ed000a))) (q (q (w 0x1340d985370a72 0x2b646284a709c6 0x3b4382843d0b59 0x2b426384c5018e) (w 0x129c271804d0366 0x7340c4808d118a 0x118421e8614815b 0x2c942d680ed000a)) (q (w 0x2b42a084c7098a 0x129c46284e3009a 0x2b604681cd0366 0x367a057c8f11281) (w 0x2aac05788530b9e 0xa410781e30e6a 0x231421681150046 0x2b406580df039a))))) (q (q (q (q (w 0x62404685410a6e 0x2340568d7e811b 0x2b62b188a4811b 0x48c2738047109d) (w 0x16142128005015f 0x268a05ac4a70b16 0x1614076839d013a 0x188c2248d46813b)) (q (w 0x60601b8ca48197 0x146406541898bb6 0xddc58240cb873a 0x162c31141b98d1a) (w 0x1bf4455422d8886 0x1324290822c84bb 0x360c6cb8c6c845b 0x1a8c3468ad506ee))) (q (q (w 0x6bc2b185c084f3 0x1fd443388ab122a 0xbf213cc56f04f2 0x204414fc1c1037e) (w 0x22a41bb830f0d1a 0x11445e88650fe6 0x1be437b885c8647 0xc9412e8866864b)) (q (w 0x9e6191827904bb 0x9e2191c0630421 0x9e604681cd0af6 0x9e2192cd570fd5) (w 0x35aa13cc08d0b1a 0x162c21243298b1a 0xaec38a83290657 0x48438a43298366)))) (q (q (q (w 0x1dcc273858b084a 0x15041948d3105ae 0x132429084c70a8a 0x2c6a194c4a70366) (w 0x1dc46c2441d8d62 0x10c02582110782 0x10744d1846909ce 0x2bc0d982b9059a)) (q (w 0xf043ba81b4883b 0x139c237804b0bde 0x1ad43b989a30ce2 0xca420e8d3105ae) (w 0x148426385450a82 0x6d625381b30992 0x6bc608830f15b5 0x1fbc45288611ad6))) (q (q (w 0x1d8419043298c32 0xd0414c82750652 0x84c33682b9067a 0x9c16c82db041e) (w 0x15140da80010392 0x131c26485210a82 0x2d20dac4a70366 0x130c35f8617088a)) (q (w 0x6cc16882cf0cd2 0x15140d980b48643 0xc842628b1b016b 0x129c35882d1059e) (w 0xddc37742cf836a 0xb4c36042d18d1a 0x9fc0c280b68643 0xf84106806f09ce)))))) (q (q (q (q (q (w 0x1d3c1428d9b0e92 0xc8416a833f0682 0x1cfc38387190e22 0x111422381b30e12) (w 0x1dfc1e0841b087a 0x3b40d980050eee 0x129c1678d3101ca 0x268a037c1b50986)) (q (w 0x1a6c6c240b781da 0x1dbc3b881f90ce2 0x12c10885ef0782 0x11a423784e70086) (w 0x34c407681b3016e 0xb4c36c80a9094e 0xb3c261806f015e 0x23413c81b5094e))) (q (q (w 0x14195406f839a 0x67c0c640a98366 0x239c0af829b04ee 0x8440db86710d36) (w 0x11c02783dd0092 0x1ccc397812309ce 0x364469881b3084a 0x15042538d310366)) (q (w 0x2a42c585450a32 0x14642a280b5038e 0xb3c698806f098a 0x2340e681b501ca) (w 0x29ea037c4a704f2 0x4ac3dc40a9861e 0x49c09587aa816b 0x16142c58c92816f)))) (q (q (q (w 0x26440e280ae831b 0x34c418580c9057a 0x37c0d982370fde 0x6d633d85d4833f) (w 0xe8a0dbc02b151d 0x11418a81af1482 0x9de31881e083f3 0xdca13fc6271ad9)) (q (w 0x1141264285808a 0xa6e022895c849b 0xd4215ec0450f81 0x1144c442cf808a) (w 0xca602289ce8643 0x200a195c045148d 0x11452a4351808a 0x106e02288ce86e7))) (q (q (w 0x2b121bdc04506f5 0x1144c6441d808a 0x10b60228ab6883f 0x4a223c0451105) (w 0x11453c4013808a 0x11b602289348897 0x62237c04515b1 0x11400e4019808a)) (q (w 0x14760228a40803b 0x1f2228fc0451765 0x1145b84549808a 0x1856022881e8bcf) (w 0x2032311c0450ff5 0x11440846a1808a 0x1c1e0228cc88d7f 0x247a38cc0451781))))) (q (q (q (q (w 0x114663471b808a 0x1cc60228c5c8e3f 0x347a399c0451a55 0x1140f8473f808a) (w 0x1d6e02289a883e3 0x22d2022c0451a09 0x95c577475f964a 0x1d141a182291682)) (q (w 0xf843bc877f0eba 0xd0e0d98ac909ce 0x1d76100857b0119 0x213205ac1270169) (w 0x10c21b419f833e 0x3ba3b0c4e70096 0x13c21b87390e4e 0x1c09184e7008e))) (q (q (w 0x1c9e0d98ac8886f 0x19c434d83430d81 0xf8406487790736 0x10dc39384e7036e) (w 0x67c2c5818d088a 0x6cc25384c30056 0x9040378279011a 0x11a43b040c98402)) (q (w 0x1c84392874d0e6e 0x1c00080ef033e 0x300c41640078366 0x1f8415f830b115e) (w 0x2b2410d84e681df 0x1d220c6c1b31ad6 0x1d040c680230052 0x16342c58d6b1b22)))) (q (q (q (w 0x131428c8545000e 0x1bc25382790192 0x80404682410366 0xa3419440078eba) (w 0xc540d781f9074e 0xa6410640298df6 0x147401486f08193 0x3ba014c6fb0346)) (q (w 0x19fc530418d848e 0x1a341bb82d1074e 0x251442986fb061e 0x63442487df107e) (w 0x15bc03782410b1a 0x177c06f8201011a 0x572003c75d000e 0x904077419f9226))) (q (q (w 0x1634100806f107e 0x2122077c201011a 0x1bc12087eb0e7a 0x1c67c80ef0402) (w 0xafc4e48614836f 0x2e3c08087f50df6 0x29420c6c307031a 0x214c3c686bf0022)) (q (w 0x9040db818d0fbe 0x804046856f00de 0x1e0038cf901de 0x1eea037c299073d) (w 0x1c13c40ef8026 0x804046858d0402 0x2363878b1c800f 0xafc185810105d1)))))))) (q (q (q (q (q (q (q (w 0x1ed20c6c7eb1092 0x6de009801d0032 0x73600381cd0fb9 0x18540e7835315e9) (w 0xc4c3578a23057e 0x9060df8a7a83f3 0x1f8413cc0eb098d 0x9e43fa4343907e)) (q (w 0x904195439b90a6 0xe8c37782a70cfe 0x1a341bb86fb074e 0x3ac42481ab061a) (w 0xea41a982848483 0xa141d14437874e 0x10dc15382ab0652 0xeb460e89a2886f))) (q (q (w 0x73406f8c668987 0x11141c8451d91c2 0x1af436082730d36 0xe92222c33d0656) (w 0x274222829906ee 0x6ac262858b0b0a 0x1fcc3f587df0df6 0xe6c2bd81b30fb6)) (q (w 0x3ba222c51d094e 0xa12077c01d0032 0x1c861d183a90556 0x15bc2bd82410889) (w 0x129c28e839b039a 0x1afc419424191c2 0x1c3fc883d0af6 0x6f4174439b8482)))) (q (q (q (w 0x189c61b44458382 0x176c1c286790cfe 0x75c61e8a9105d2 0x130c0ca85a9086e) (w 0x15c426283bd0056 0x11142b784a70aee 0x210a174c31901be 0xcf42628385877a)) (q (w 0x22a40eb8c3d1522 0x111401484a705d2 0xa62b7831901be 0xcf435e869505a1) (w 0x1ff442486fb0e42 0xba618c856f10a2 0xcf421bc377073d 0x2743f282990d82))) (q (q (w 0x162c07684a7098a 0x2854454409d8b0a 0xc6409b81b3013a 0xa42bd81a305d2) (w 0xa6120839b01be 0x285204ec4df13f1 0xa42bd88ab035e 0x9041cd831901be)) (q (w 0x7040df80a88053 0xa601488e08153 0xd0c0038d3d1051 0x9064708029094e) (w 0x37c4a68a1510b9 0xa42bd80071052 0x4dc00389010482 0xc92014c8e10482))))) (q (q (q (q (w 0x355c424424181be 0x316c174c0eb01be 0x15ec26380df0482 0x734014856f094e) (w 0x4c00e87a48483 0xa1438d83a6864b 0x1c841ad834b0737 0x158c47644c38df2)) (q (w 0x1c419851d86ba 0x130c28e88128b0b 0x15ec2c283190346 0x1c6a28ec2410052) (w 0x25941d181750666 0x209406f835d0ac6 0x22ac0d7825d0632 0xe8c1b8871a8b0b))) (q (q (w 0x1c6c56547258752 0x1c9e392834b083a 0x20f404e8585098d 0x1c25382410a3a) (w 0x23e420a42418052 0x16160ec82228a3b 0x1cde3468d830ddd 0x15bc6cb88ef06ca)) (q (w 0xa412e88670d46 0xbf2014c2410af6 0x934162833b069a 0x102120c68d0eb6) (w 0x19a416a434d811e 0xc2c18481cc8e7b 0x1d263078c708e83 0x21223aec1a51429)))) (q (q (q (w 0x1af23b0c7eb01d6 0x18bc662473d8e7a 0x1dbe34185fc8ed3 0x1ffa3b9c2cf11dd) (w 0x75c4e2478d887a 0x1e7604187a48f2b 0x7cc09a80cf18cd 0xafc42e86af14f6)) (q (w 0x1c419874109be 0x2d421647c18af6 0x63440981cf03aa 0x1c41987c1026e) (w 0x55a05ac7410af6 0x144c5df818d9496 0x10b46018a4a839f 0x1c3fc81cd1392))) (q (q (w 0x32da0eac741057e 0xdec5d747c1822a 0x1a3415f835f13a2 0x27246c147c99002) (w 0x3e43d481f305fa 0x1f2446088dd0ff7 0xc02401c68d057e 0x200a406c1bf1446)) (q (w 0x2d40d581d50e82 0x7e637d81f89007 0x35417e81f30f51 0xbb4133842d06f6) (w 0x1a3415f817902ea 0x1f2446087fb1182 0xafc3a0868d101a 0x2d40ea81f91006)))))) (q (q (q (q (q (w 0x137c2b780290a6e 0x1d04080875c83f3 0x2d605a81d503f2 0x1c841a483590735) (w 0x1bdc3b941d58df6 0xe6e032814483f3 0x752216c1ab107d 0x10b441f8741861a)) (q (w 0x21243fe8007104e 0x7e205ac0b50af6 0x1bdc35186ef06fa 0x1fac3b08c9e885b) (w 0x150443880b50596 0x18443b7475d8052 0xf744518bd303ea 0x1a3409184e707ae))) (q (q (w 0x1ee401089a28edf 0x21c43f18153024e 0x24c23b9c8330116 0x3fc3dc47c98256) (w 0x1f243b987e381e6 0xddc3b780050992 0xc6443884a7084a 0x2d42a2875d129a)) (q (w 0x150400388330a32 0x228a3aec58b0052 0x1d7442e476f997e 0x8b23aec0290a82) (w 0x15ec3b08871094e 0x1d7405a82cb0052 0x8b605485488053 0x204c42e894d0a91)))) (q (q (q (w 0x22a400388330622 0xa6014857b0eba 0x1a34186829f0e81 0x6ac3a0475d86ee) (w 0x313a3a0c7db0fc2 0x2d4075811d190a 0x2d601481cd0e82 0x1dce3fc86bf1051)) (q (w 0x168c04080ff033d 0x1fee4898c20833f 0x67e2d1819f105a 0x67a401c1150ff5) (w 0x1c3b988ff0eba 0xa601480b5034a 0x20a205ac5131a99 0x1e520cfc83b0372))) (q (q (w 0x20f4429881186aa 0xa44338029000e 0x22140758c9e903f 0x258c0ad481f903e) (w 0xc4448a8c190116 0xc340d587269087 0xa440f87f49107 0x276014809c903f)) (q (w 0x207c04e81a51155 0x27442148af8052 0x1c41e881f115e 0x45446240298052) (w 0x207e49687e0813b 0x33e45c58a1907f9 0x210e66a881e87fb 0x150442148af87fa))))) (q (q (q (q (w 0x2fa2421c029115e 0xddc3ad88af8556 0x65408a87db1202 0x33e45c588c501d6) (w 0x902460c1cd000e 0xddc1d082a70556 0xd6c04e875a8483 0xddc35186f90482)) (q (w 0x240426f87db0fe6 0x129c1a188c104f2 0xd0e16581cd000e 0x1a8c37c835d0481) (w 0x33543ed87e10fe6 0xd0c2a081cd09be 0x1f1a1a1c0291086 0x18c0448147033a))) (q (q (w 0xf5c18688f9082a 0x3ac26484e3077a 0x1c25383431202 0x137c28a81cd0052) (w 0xd0e42185a30982 0x68c0a980530f39 0xbec16384c701be 0x20a4346837715a2)) (q (w 0x4dc0038901094e 0x16bc0ca8cf48f3b 0x167a421c8e101be 0x167e56a89f108fe) (w 0x2bfa3adc37b0eb5 0x210c3ce48c18aae 0x1c48088c5022a 0x68c2a4479d826e)))) (q (q (q (w 0x24043fc88291076 0x68c4574549826e 0x45405483770eb6 0x152409b8901118a) (w 0x12443e348af800e 0x233e0ca81a10b66 0x1b4c13482630439 0x3fc07987a903e6)) (q (w 0x233c045836502a6 0x200446281150eb6 0x152445788650d46 0x24043ce85370a82) (w 0xa41a18137000e 0x231408a88428687 0x1e760168d188a93 0x1faa421c2650da9))) (q (q (w 0x1f823a0c11d0e82 0x18bc57f48af823a 0x23be08e87ea91c7 0x247e0e081bf12ad) (w 0x1fca496c8ef1189 0x1a642914931823a 0x250616387ba926b 0x24b61a180291259)) (q (w 0xc640d187e319e9 0x217418c83770f92 0x255e04e80071066 0xb6c26482bb0f39) (w 0x13243ce82d892bb 0xd0c4ab892c8f3b 0xd0c3a0492d8052 0x1d060e68029118a))))))) (q (q (q (q (q (q (w 0xe9a4abc2c71939 0x1fec37d83770556 0x1dcc04e891f0eb6 0xa400388ff034a) (w 0xd0e3a0892d0686 0x56a192c0190649 0x1d0604585130622 0x1fd23b9c3710499)) (q (w 0x1fee1a1802919aa 0x308248fc5410a91 0x24564628115122a 0x32e2496c1a310cd) (w 0x1ec43e4838d0c26 0xd7407f80f30e4a 0x33d448f88bd104a 0x22ac4628115125a))) (q (q (w 0x1c41e83190052 0x24b63fd834310ce 0x168c0d780291229 0x1fec4338319125a) (w 0xa61a18007107a 0xd0e3928ab50839 0x21f23fdc63d0cc1 0x24563088c9d0d06)) (q (w 0xff62bc854107f9 0xff441981af039d 0x209c0e68b491076 0x2f620e7c0df000e) (w 0x54c46a808300ee 0x231408a81010346 0xff600381cd0af2 0xbb40bc81db0135)))) (q (q (q (w 0x2d424d810106aa 0x129c2638537160e 0x7340d78513177e 0x231408a8bbc8137) (w 0x144c5df809b0ade 0x73c1fe8833035e 0x26e0038827039a 0x26a05ac58d0051)) (q (w 0x1c0e688290e52 0x1e7c3f9409b8052 0x7d465a41cf8fc2 0x6f45a6882087fb) (w 0x7b4194891c8f3f 0x4743ed82fb148a 0x230c1b480df0626 0x247601488c5022a))) (q (q (w 0x247406f8cd5039d 0x86a0e7c09b016a 0x48419386710bc6 0x1b6c23583ad009a) (w 0x14f426484a709c6 0x1a5c47088c50a8a 0x1fca193c029094e 0xc9c04d8cd51452)) (q (w 0x9320e7c0b5039e 0x302c3f045e38676 0x220a0e7c029039e 0x302c3ef48838dfa) (w 0x1dca0e7c029039e 0x68c0e7477386ea 0x231408a8316923b 0x26c0e780b5123a))))) (q (q (q (q (w 0x26c48f894c862f 0x2d400381cf0e52 0x23761b188dc923b 0x7bc10e82891285) (w 0x1ea43ca82e3083e 0x3d4082814f0292 0x26c48e886511ba 0x200400381cf0e52)) (q (w 0x247c39a4149862e 0x1c394813710ba 0x168c40188c483df 0x26c18b814903de) (w 0x2d400381cf0e52 0x7be0d1883e8293 0x1ca4171c09d19e9 0x73c05a81ef000e))) (q (q (w 0x212a18bc1490136 0x1f2448a836917b6 0x3cc3dd899307ae 0x2124462811501fe) (w 0x73c0038729094e 0x2d418b80290136 0x4541a147358292 0x1cd437e8a890ffa)) (q (w 0xc5c06f832710a2 0x2d40a4883f03de 0x1c04d81cf0e52 0x144c647409b8052) (w 0x73e2898c7e8293 0x7be07180e90e29 0x1b7218bc3ad1345 0x24f467f43278c82)))) (q (q (q (w 0xb521a1c691197e 0x1d84264473584b2 0xda43e448038596 0x2476320865e91bb) (w 0x36443bd8d7907c1 0x138c0268ba108d6 0x33b248fc4a70b96 0x333463180e501da)) (q (w 0xa0c48f89ad098e 0x23142718ba1009a 0x129c34b88c30b96 0x247e05a809b0052) (w 0x24b60e08c9d102d 0x33d438a89bb1299 0x37c07280ed009a 0x231408a84c909c6))) (q (q (w 0x2d404d8029094e 0x259618881370366 0x1fcc3ed88830fc1 0x129c264897f81d6) (w 0x26264b2891f0136 0x3b402687151375 0x231426484e301ca 0x26c01484a70b96)) (q (w 0x2624401498d816a 0x26c2538965131a 0x244c045851c9007 0x138c1eb8741035e) (w 0x1c25388c5022a 0x168c40183bd016a 0x7045f18c348a3b 0xc3449886fd1106)))))) (q (q (q (q (q (w 0x14dc0148115115e 0x22bc4624741918a 0x2d43a04913816a 0x220a28ec51d123e) (w 0x24523a0c7f30fb6 0x23743da4931927e 0x11ac07f80f30dc2 0x14e40d1821b19ea)) (q (w 0xc4448a885f1146 0x138c026873b07ae 0xa425388c5022a 0x200c22183ad016a) (w 0x1bfa46ec3110a3a 0x250c1d3839f083a 0x19840ca83690532 0x118423585b30dc2))) (q (q (w 0xc3439d821b125a 0x1b5c47785391226 0x13408a8443075a 0x237446284a709c6) (w 0xa405a88030a3a 0x37c4a68cf48a3b 0x23144708549022a 0x152628e80b50622)) (q (w 0x16b4480873b19b9 0x143bf897f0fd6 0x238408a84e3009a 0x2d40148007118a) (w 0x147413c81b3123e 0x9e62a484a70136 0x55c53780f30f49 0x20a447f81af0292)))) (q (q (q (w 0x231408a81cd0a26 0x147605a800704f2 0x72e16b82570395 0x1b84330836900dd) (w 0x1cec10d846108d6 0x20a447f81a306ba 0x150429f85391076 0x4540e6882b0052)) (q (w 0x2d446284e3009a 0x9e4253851d1066 0x1464a41cd800e 0x131426385af0b5a) (w 0xa428e8833039a 0x138c026882b0136 0x1c13c88c5094e 0x1bc5704029816a))) (q (q (w 0x7d42f588ac80df 0x26e30d861903c6 0x20dc46281150602 0x1ba05ac0070052) (w 0x6ac45c86dd06d2 0x150443088a514f6 0x185c35d86b9067a 0x2182037c6190c3a)) (q (w 0x206c2bd88a51106 0x20dc04d806f116a 0x187433882b7000e 0x1be01484a70c36) (w 0x1b6c05a868d1171 0x19c415b861900de 0xa430d84a70c3a 0x1bc186886080df))))) (q (q (q (q (w 0x1e0038029106e 0x1c941b982a70655 0x17ea037c1a30053 0x177204dc5fd127a) (w 0xa5449e40b595ca 0x245464e895b05f6 0x104213cc1f5039b 0x2a7a1e3c49b078e)) (q (w 0x147615f89d91876 0x236141825b0119 0x250a2a4c56f1561 0x8438846718ee6) (w 0x23760e989e09007 0x932470c63914ad 0x278412648ef8c62 0xa1c20f82c11516))) (q (q (w 0x184c160c223044e 0xe7a489c1d70116 0x115431a4915834e 0xb0222ac5d90bae) (w 0x932160c1d7129e 0x18a41c8491f84e6 0x15442b0801c8723 0x24fe1ae883e925b)) (q (w 0x256e53183870f75 0x198c32f84651aa1 0x25fe0d5802892cb 0x624c4c79f1001) (w 0xf5c271498d87ce 0xfda4d4c4151347 0x26ee20a841908e2 0x184c0ec83cd0bb9)))) (q (q (q (w 0x7641e68ae5138b 0x273e01689589393 0x34da4e8ca49076d 0x183c6154a158c6e) (w 0x272604289c89433 0x288e2a2853d11cd 0x2ec2520cadd0b59 0x16b2522c71b071a)) (q (w 0xc344bf46258c4a 0x7560d581d492ff 0x1c860d1832b0e41 0x1c841bc82a7074d) (w 0xf6468a43798346 0x1244330472187ba 0x1f241c68cb8948f 0xb1451988d88f93))) (q (q (w 0x184c5464a33996a 0x7e62b181f89493 0x18bc1e281b50d99 0xc7c12b8238836b) (w 0xc34351824094ab 0x47c1ee8a268483 0x23062b588c0944f 0x11b252bc53f098d)) (q (w 0x45439d4a618512 0x173c142473b89ca 0x2b52544c6ef14f3 0x2a2e35186ed08fe) (w 0x26f2546c70b1b09 0x224436849bd833a 0x2a4623783a49123 0xb6a10bc19d042d))))))))) (q (q (q (q (q (q (q (q (w 0xa4c17d4aab867a 0x2ad615d89da9563 0x78255bc4970825 0x1b1c0bc4ac584ca) (w 0x2b262ec85d5006e 0x2a1a565cc770ee5 0xea2543c1a30202 0x3c2565c3a31596)) (q (w 0xd6c20e8773152a 0x345a54ac5cd1596 0x3fc5644acb8106 0x1dc0a94ac9879a) (w 0x175413b85d895a3 0xf340ef85d884ef 0x2b6e30587dc95b3 0x2b6c572c2011201))) (q (q (w 0xa9c1d04aef800e 0x1f6c582c3430ee6 0xb1c65a4b078dae 0x1c6c0f889270ee6) (w 0x23745778b070696 0x2b6c3ed86030b9a 0x245a577c0070fda 0x28c20e85250ed2)) (q (w 0x2b542fa8a8b0c92 0x1fd434485cf050a 0x1ac43ed87ed15de 0x1894002877e8147) (w 0x2242142c4a7098e 0x14fc29c821b08d6 0x231402682850a6e 0xa1625385791326)))) (q (q (q (w 0x1fe441981af1529 0x6cc142830f0c16 0xd7400380a30c06 0x22c4a78724850b) (w 0x21ca2e7c3190c06 0x9e4615814d03b2 0x180c045894f0b9e 0xa140a6c3190dae)) (q (w 0x8922e7c0070146 0x1896045894f0e36 0xd6c1a5872583e2 0x180c14283190b9e) (w 0x20d2142c0a3000e 0xc6403745cf8c16 0xa1440b85cf00df 0x20f2142c0a3000e))) (q (q (w 0x182c3fc47698c16 0x4c1da82769123 0x2a2c2928019003a 0x11644488a7915aa) (w 0x1da434488ed122e 0x17d254ac6030b9a 0x17d653c841d0c92 0x2a5654a87691122)) (q (w 0x23b456a85250b3d 0x130c0d7868914f2 0x22c4a744c38632 0x253e32485fa8b3f) (w 0x1c6c0f8808b0449 0x1ba577c35b0696 0x180c54a83190b3e 0xc641bc406f8596))))) (q (q (q (q (w 0x22cc40b860b106a 0x1c051828500de 0x28e305882680df 0xc545c68315150d) (w 0x1bc0038adb0146 0xa141ab80a2850b 0xd0a142c06f000e 0xc645824379854e)) (q (w 0x180c3ef85cd11ba 0x7c410f4a878dae 0xd1c0eb88dd0e36 0x2a1c48783478b9a) (w 0x167a487c2010c06 0x243a2cfc7db0632 0x180c142859f00de 0xc64312490f800e))) (q (q (w 0xd2c1ab81f10fbe 0x180c142890f06b6 0x20d2142c06f000e 0x212c18a860b1226) (w 0x1c14287ed102e 0x6bc655428580de 0x23c41a88ad51516 0x2e343b48a790d12)) (q (w 0x2a541ab8a95062a 0x130c42943518b9e 0xc6430184df068e 0xc64489884a8c4b) (w 0x243c5778624921f 0x207c1a8859f0632 0x1ac426f806f050a 0xaf2037c0070c06)))) (q (q (q (w 0x1022142c773024e 0x2b2413b83bd15d2 0x15e446281150346 0xb2c187860b1066) (w 0x1da437e8603094e 0x2b443d243518df2 0x68c0808929022a 0xc544198579118a)) (q (w 0xd440518ad90c16 0x1da437e86030b9a 0x1b244fb43518df2 0x17341a8835b06ae) (w 0x1c3018adb0b9e 0x1896572835180de 0xbf452280d7124d 0x1a440fa82790ee6))) (q (q (w 0xf340ec8748921f 0x167c312890e9227 0x180c2e688dd0df2 0x18961a8800700de) (w 0x32fa171c0f305c5 0x15e417187c9076e 0x243e0d189130632 0xc643e482850f71)) (q (w 0x237437e8913121e 0x9e2142c6030b9a 0x1f243d8490f822a 0x137c0d189f905c6) (w 0x97448983190df2 0x1bc3128603050a 0x1c30183510b3e 0x3cc0938cf4850b)))))) (q (q (q (q (q (w 0x1ed404e87d285c7 0x15e40d187c905c6 0x1fb445188b30632 0x1c1a882850c06) (w 0x1be03786f90dfa 0x20dc261814d1171 0x1fbc40d84df0c16 0x5360378007115a)) (q (w 0x229445c857916a9 0x1bc0a686fd0df2 0xa1618c8724829b 0xa14171c60b106d) (w 0x1fbc0a6835b0696 0x1bc0038603115a 0x536146864e80df 0x1bc1a5c605000d))) (q (q (w 0xd46317891680df 0x130e2e582bb1a31 0xefc29c88bb0db5 0x346426386691326) (w 0x129c2e589510f3a 0x18963058006877f 0x47c08c80210e09 0x131c46282770886)) (q (w 0x3ac2e68951077a 0x129c41588270b9e 0x2fe2382c0070c06 0xafc56c85f30ee6) (w 0x173434883071692 0x22ca392c6030b9e 0xc4e1898603068e 0x180c1748c3f0bb1)))) (q (q (q (w 0x6f42bc856f000e 0x67c41e42e98386 0x33542b786250d62 0xe820cfc06f1816) (w 0x90418688b306f2 0xdd41a188b2868f 0x137c30283470482 0x1bc6058007026e)) (q (w 0x6e4412419f833e 0x302c66a856f033e 0x1814189419f80de 0x67e1ae819e8627) (w 0x1c121a3c30d14f5 0x1c41986050af2 0xb1c17e43798c4a 0x7d41ba83ed076e))) (q (q (w 0x244c1a18cbf0d22 0x1c16302830d1096 0xefc3b747c981d6 0x1e7433486db0bc2) (w 0x2d5408f811907ae 0x1c25388c509c6 0x9e445143bf8b96 0x2a5c1868605022a)) (q (w 0xefc2bc8583114a 0x172c4a884c70886 0x1f243828007094e 0xefa2c1c379000e) (w 0x160c17487fd01d6 0x1be437e806f06f2 0x181439242e9833e 0xba431287950ff2))))) (q (q (q (q (w 0x4546274379800e 0x214c075830d04f2 0x221430283131166 0x1bc3b488251172) (w 0x1be0cf86f9000e 0x1bc174835706f1 0x9340f8894e80df 0xf144cb419f8d12)) (q (w 0x1a1c25e8aff05d3 0x237402242c98592 0x1f0418240458cf6 0xfb414a87a9058e) (w 0x34dc1a1869107ae 0x244c36b8a0f197e 0x182c414860510be 0xb243d44313800e))) (q (q (w 0x1a2452483e5033e 0x237418988670d46 0x20a442f85cd1226 0x180c400860b0c0a) (w 0x175a037c06f000e 0x1b4a164c9f704be 0x1c62189c6a50aae 0x193c4f843798c92)) (q (w 0x12f635388ee877f 0x160e317856b0d99 0x7aa2f0c0670289 0x12f436a47059ac6) (w 0xefa25ec2cf0da2 0x2a2c6c043bf9516 0x18c442189e08e33 0x1cc63988baa8e4b)))) (q (q (q (w 0x3c225ec5630979 0x18ec6af476f8c92 0x127404a845c8f3b 0x1f0631783c50ad6) (w 0x27723e4c1c705a9 0x14c40b147d381fe 0x36c29984be9087 0xb144cf833b01b7)) (q (w 0x86614382188a67 0x28ea143c1031961 0x166c53348bb8a0e 0x245e2828a1291df) (w 0x2e42493c2bf1a51 0xc4451c49298a02 0xe562828394929f 0x260a3aec1ab0eb9))) (q (q (w 0x12b460f49838762 0x27763028aac932f 0x341a399c68d0e65 0xebc54749e18366) (w 0x218e1d7886293e3 0xa2406c1c11019 0xc343934029861a 0xa1630882848e4f)) (q (w 0x1cfa4fbc5811835 0xebc10d473f8022 0x283e1cc8a448437 0x1c821c8c6170721) (w 0x18643ce4721875e 0x284e33f8be28f3b 0x35da120c6f90481 0x233c4a64a3988c6))))))) (q (q (q (q (q (q (w 0x32e57080ca919f 0x218a51dc9831581 0xc3c1164863808e 0x1cfe0d6873e845b) (w 0xc12467c1a3119d 0x197a522c6730cfe 0x12540094a6784b6 0x72416c4a878936)) (q (w 0x2a5603d8154951f 0x213254bc7f111b5 0x1bcc0bc4aad81d6 0x2b2630588329583) (w 0x19d633a868305fd 0x32da568c3ed076d 0xc443ad4ad587ae 0xc141b486e08eb7))) (q (q (w 0x17f42ff86830c6e 0x264c27283d7022a 0x932572c5790d22 0x1b42574c41f15f2) (w 0xb140cf4aef8cf6 0x7d41bd8cb50d06 0x2be614a8342833f 0x1fb24bdc3d712f5)) (q (w 0x18144254b0581d6 0x2c7630288a2960f 0x2ba40f688e905f9 0x2f840e186c90d96) (w 0xafc0eb85d90bba 0xd863ca83610612 0x1e0466e851b09c5 0xec5e3451b8efa)))) (q (q (q (w 0xf244ba850d04ee 0x24e2365c5cd0c1a 0x2a2a474c0fb096e 0x6e43fa4ae986ee) (w 0x112a5a0c56f0af2 0x6540cd87bd06ba 0x17d44764b4b8fb6 0x9dc01d8ab896e3)) (q (w 0x15a430683c912ea 0xec26e4ab98b9a 0xe94154846c96f3 0x237a5c7c37508db) (w 0x2b7243fc6a310fe 0x264c1d884ad0e2a 0x2d542d9848713e2 0x15a43d34b918af2))) (q (q (w 0x2eae00d8011002e 0xc025d9c19913e9 0x16ca5dec1c1037e 0xadc1824235846a) (w 0x107416b877303f6 0x2efe348833d06b6 0xc1431881fb0499 0x1a5435386df06d2)) (q (w 0x1f6c36886d50cfe 0x2bc5c84bc18d22 0xb64010866f0576 0xf24306897704ee) (w 0x2dc43fa8adb0b9a 0x2d043f385af0a6e 0x1bc2ef87dd0fc2 0x2f02057c7df0fb6))))) (q (q (q (q (w 0x1f6c5df8b410ad2 0x33124bbc06f0fce 0x2f0657485530aca 0x1a444bb87f511da) (w 0x1f6c5df806f0fce 0x1bc55c87e692ef 0x1f7c3ed8115177e 0x2ecc3f080af032a)) (q (w 0x232c6318ce4815f 0x11845b887f519c2 0x16bc63c85b30a6e 0x12b43f787db0366) (w 0x18342fe4bd389ca 0x2d2c4bb82f317b3 0x279a4bbc5cd0d22 0x1be43fa8ce10c6e))) (q (q (w 0x71c2e68bd312ee 0xcbc1eb82d905ae 0x1f845a080af09d2 0x2ecc3ef87dd0d22) (w 0x25de365885c815f 0x216249dc50d1275 0x4340bc4b4b80de 0x11a44f84bd3811e)) (q (w 0x19bc15d832f09ce 0x2bc4bb8b4a97c3 0x17e41fd829a9697 0x1764313865f0c6e) (w 0x8242e6860d0bae 0xb6425081c50416 0x1b40358be10f96 0x27d40ca811d0286)))) (q (q (q (w 0x20bc44581110dfa 0x1a4403785df108a 0x173430689748417 0x18bc1e785da8537) (w 0x2fa60e2829a97c7 0x50c0358be105b2 0x212408e81110bbe 0x2bc5a5820b1066)) (q (w 0x2d2c057820b0d96 0xe8c53083a88417 0x1f9c36587ea8753 0x2be03780af0416) (w 0x87a105ccb30441 0xe2c3b986cf04d2 0xc3464e82fb0cfe 0x340a110c72703ea))) (q (q (w 0x7644fd438b8a6e 0x23644f44a618b9a 0x1b6c1b486370bfe 0x15e457286671196) (w 0x2ecc42e49e98d22 0x71423d820a95cb 0x1a0c46c82d910fa 0x1c1a105c1f5056e)) (q (w 0xeda383c67b0386 0x82c43e8a85010a 0x1a440e08683058e 0xeec1db887c8417) (w 0x2be657c8d3690fb 0x1bdc0fc887f06f1 0x27cc27441f98ab6 0x219c609858d0c6e)))))) (q (q (q (q (q (w 0x2164400811d03f2 0x2b9405781f500de 0x8820fcc0af0c1e 0x6540a08115177e) (w 0x6544fa42218e4e 0x50a1bcc6fd0e4e 0x894031820b14da 0x1a4411086f9141e)) (q (w 0x902105c30d03ea 0x1a44186880d0bea 0x21244f488528443 0x82e1bc81f50416) (w 0xbec65a805d1281 0x32fc46e8a610ee6 0x90618681f50b9a 0x203430782210415))) (q (q (w 0x137c34881f9061a 0x12dc43e41f9815e 0xfb43088a61140e 0x1f9c2ad87db197e) (w 0x82e05781f900de 0x27a2110c2c50609 0xb5a1bcc1f50c1e 0x28343db480d8572)) (q (w 0x1a442e68a611492 0xde43fa86a30c22 0x82c3f5806f0fce 0x32d2057c1f9015e) (w 0x18dc1b486010d06 0x13a467088cb07ae 0x138a0fcc69109ca 0x1b84465863714ca)))) (q (q (q (w 0x281c33e8c348417 0x1eea4a0c6fd0ab6 0x126465749f381f6 0x1a545be8c248933) (w 0x1a545b6867b0cfe 0xf5c31b890c9493 0x281a486ccbf1a6e 0x301a532c55b0cfa)) (q (w 0x156c0578a6d81be 0x24362c6890c95cb 0xed25a5c11503f1 0xf3c21c8019003a) (w 0x24344bb43cf87aa 0x86a486c06f10b2 0x51463c846b008e 0x66446889971826))) (q (q (w 0x15e45aa85df023a 0xec4271490d921a 0x11c4f843af875e 0x13a4670846b12ef) (w 0x15e407080e70276 0x1b4433e8c0888d7 0x2bc06f835d0ad2 0x12946044b6d921a)) (q (w 0x47c09c8b9096fb 0x11ac4f680e101ce 0x11e423f89e688d7 0x5e4298845b195e) (w 0x21ec6ab8aef02ea 0x116e1ae85630356 0x1a4422d846b1115 0x37c2ef806f16da))))) (q (q (q (q (w 0x11b2298c90d015e 0x33ec37989e78ee6 0x1392379c35d02f2 0x15a408e858d16fa) (w 0x2bc06f806f1116 0x11ac48685310dfa 0x2ae2235c0af0bbe 0x47c2f04531834e)) (q (w 0x27b6235883e921b 0x1bc42286110481 0x1bcc68642418ffa 0x1bf40d5887b0da2) (w 0x2ae2379c56906ba 0x1bc422835d032a 0x29260fd8a489573 0x2ae44d985310f89))) (q (q (w 0x90437988490af6 0x211405780df06ba 0x27b4235806f0ffa 0x22ac41286f28483) (w 0x2b9442e446b97ee 0x2bc12080df08d6 0x1bdc22d885888d7 0x11ac44a888b0d12)) (q (w 0x2bc12080df00de 0x11ae24389f088b7 0x1394273857712ed 0x16cc023846a92ef) (w 0x6642bd88d1028a 0x384073811d0bbe 0x3ba22dc0af08b6 0x1a04174446b8aca)))) (q (q (q (w 0x21142ad8a6c93db 0x2be22d80af00de 0x214c3fe8b71107d 0x21241c5845b0482) (w 0x11aa057c45b015e 0x12b427242418aa6 0x2bc57287e688b7 0x11ae05787eb00de)) (q (w 0x2bc3f3835d0a61 0x27dc3de87e100de 0x1fd423580af06f2 0x2f045b84379815e) (w 0x1f8434487db0df2 0x2bc03787e706f2 0xc4403a8c90815f 0x40c057446b8256))) (q (q (w 0xc4409389568a63 0x23cc2b48bf492af 0x14c6057806f0a62 0x113622684750031) (w 0x10e41dc83b51931 0xaf63b982bc9573 0x1352572c68d15d1 0x2a2a574c553096a)) (q (w 0x167c3fc4aef94f2 0x19dc34282fc8b3f 0x2df633584e296db 0x13525c8c5691869) (w 0x35bc26d4bbf8cfa 0x144457e4bc18bb6 0x22ac5fb885c95fb 0x143c25a8c5697c3)))))))) (q (q (q (q (q (q (w 0x143c0d7800897eb 0x143c0d2800897f3 0x7040df83469817 0x37c16b883e868f) (w 0x139419784a509b6 0x1a8c39b811d0ade 0x12542de473790fe 0xc8a610c50d183f)) (q (w 0x166447143238532 0x10e41dc48e39936 0x19f42c18019184b 0xf3c64c88e91406) (w 0x12dc5eb4c2b8ab6 0x144469684d702aa 0x30dc696882c986f 0x6643f085690206))) (q (q (w 0x1042416c801032a 0x144404384a51346 0xd7441449a395fa 0x30f61ae8860986f) (w 0x2a2a61fcbf715fd 0x145c61f868d1b06 0x1bc3588c3d0376 0x16cc2438c790b5e)) (q (w 0x237c317887f075e 0x21fc1ae886690ff 0x237e1b1893e90ff 0x320243fc57b10fd) (w 0x20b243fc87f0a6e 0x20f243fc87f06ba 0x104249fc82917ee 0x1a8c6854a8b810e)))) (q (q (q (w 0x27d43fa4c3d90fe 0x136c26a80df0a22 0x14dc1e486d10cfa 0x1f5a4fac57b0b5e) (w 0x18c44f38a9d17aa 0x15a441286d50c4e 0x1da443389f5032a 0x1da643f893f187a)) (q (w 0x2bfa43fc69516b1 0x2ba420887a907ce 0x21c3c189a31a5a 0x23ee1e4806f11f6) (w 0x1cee51686670e75 0xb2c1bc831b10be 0x23ec46f860b0dae 0x26cc29b84850f8e))) (q (q (w 0x20b42bc85af0b66 0xc6e3b48c3706ba 0x20b61e4851109a9 0x302249fc6d10cfa) (w 0x1b4433e87ed1af6 0x240c05749e7927e 0x1a54516893f13ce 0x15e42d785370da2)) (q (w 0xea249fc31b0ed2 0xea60ca830f0ad2 0x269a4f3cbbf0da1 0x1bc18783a91756) (w 0x1f421d4c1950af2 0x205c1b4819d08da 0x1a5451686df0fda 0xde42b481950da2))))) (q (q (q (q (w 0xea448185790dae 0xea649f831b0ed2 0x28b41268a4910bd 0x1b4431886950d4e) (w 0x15a440085790daa 0xc6e3b4831b0752 0x1e9420883e70649 0x34b404389a315d2)) (q (w 0x12141e485110f06 0xea62d785b30a6e 0x27723b4c31b17c1 0x217243fca2d10fe) (w 0x28b249fc31b06ba 0x1a5429888a30b1a 0x1da449f831b0da2 0x6ea18dc5691206))) (q (q (w 0x337c2a54531932e 0x1da60fd8b3e8a97 0x27f2481c06b1acd 0x2d5445c493f80d6) (w 0x31ac6968276934f 0x2dec05742778792 0xea434e8a2d106a 0x16bc2d987c30376)) (q (w 0x1bc35882351366 0x282c41e88371056 0x168c18d84df0df2 0x1be45058c791052) (w 0x168c18d84df1052 0x26364c684108753 0x21c4d18ae90f62 0xf242888d2d0f06)))) (q (q (q (w 0x23ec3e349a38fae 0x218437c88b891f7 0x23ec37c89a293eb 0x1be408e87f491f7) (w 0x12b427288fb115e 0x27d424384910376 0x14dc1d7806f0d62 0x40c26e48af890a)) (q (w 0xf244d1c51111f7 0x71457b84129493 0x2a761e4829b0c1a 0x359c0f5806b0421) (w 0x1dfc5248a9d0fda 0x196428d83e10e86 0xa0c1eb804d145a 0x254c60084e309ca))) (q (q (w 0x8d40dd84ad0d3a 0x14dc24288af16aa 0x1ac41d785af0b66 0x168c18d83a900de) (w 0x15ec63c41eb8af6 0x7ae1d4860b03d6 0xf24288856911f5 0x1be40cc87f48753)) (q (w 0x338228dc5a30636 0x1fb431c8bdb0306 0x146c0cc8b7b06f2 0xea42d1831b0df2) (w 0x137c37c89f903d6 0x1f8228dc5a30636 0xea428d88af8332 0x182c41441eb83d6)))))) (q (q (q (q (q (w 0x1a1c16e8c088a37 0xf5c2e68a9a85bb 0x2a6e31c8c0091f7 0x106254ec36d0dc1) (w 0xf24288808b0c26 0x14dc2d684850833 0x2cfe0e9877295ef 0x2bde0f58af71491)) (q (w 0x2bda5acc5370b69 0x38438a4af78af6 0x2fdc3f04bab81ce 0xde439d87ec977f) (w 0x1fd43f08b410596 0x7ac1008901177e 0x28a43ef437995ee 0xde457b81eb0fc2))) (q (q (w 0x17945d48b1886f3 0x184c1604b4183c6 0x39c03842c18112 0x13940a08145095e) (w 0x47427483dd075e 0x7ac10085b30922 0x2fdc41f4ba986f2 0xf640dd4ba99752)) (q (w 0x16bc63c899711a2 0x1ac41d789a70b66 0xebe5d4837900de 0x14c25d4cbf710bd) (w 0x31e45d488b3046a 0x22b443a85b30b5e 0xde403786b1075e 0x218211acaf7015e)))) (q (q (q (w 0x15ec11a43af8372 0x14c60f58a29046b 0x124429882c10f8d 0x8d40f583090b66) (w 0xb063098974846b 0xde40cc857b0469 0xf245688414846b 0x2984288808b0f06)) (q (w 0x1fb21bcc29b037a 0x27b457e45318c0a 0x105423883f70032 0x1444045841915d2) (w 0x180c29883f78792 0x27b600983b88833 0x31bc36980df1555 0x181442f4a298cf6))) (q (q (w 0x19dc0b28c089557 0xb141cf8c3b0676 0x114160824d042a 0xc3433a894305f6) (w 0x1161ae85690ee6 0x302425289f909c9 0x33aa0b2c11509be 0x4540b2833b81be)) (q (w 0x2fdc3188569008a 0x7ac11a86030832 0x15a4514404589be 0x2c1c2ea85dd038a) (w 0x59630183c906c2 0xd860de81c30581 0x8d41b0804502c9 0x11611a8aab03d6))))) (q (q (q (q (w 0xa6c1bc81d7015d 0x8d4301804502cb 0x2fd457f404583d6 0x156c64d862f1816) (w 0x8d60838c3083d7 0x292201bc03703c1 0xd8602288330ab6 0x20a45fb8b7f1079)) (q (w 0x1faa1b0c3610fba 0x84a1bcc0450752 0x1d5c12c878f1b16 0x19842208a390ffe) (w 0xea631c8c0113ba 0x1143c7cb7f04b9 0x24ea1bcc3790636 0x3134330493b8362))) (q (q (w 0x1f8243fc63910fe 0x2c020f5cbf703d6 0x28a643387f517f2 0xb5c336820310fd) (w 0x80e46f863905b6 0xcf431781eb1452 0x2ba430289e70d9a 0x281c33e850d0792)) (q (w 0x7ae2ad8c0701be 0x7ac37e89a30fc1 0x2bfa0f5c55b0792 0x2ba45fb88e31842) (w 0x1b34317850d0792 0x1b362ad8a070cfa 0x1b341018b9110cd 0x143430289e7067a)))) (q (q (q (w 0x37c503867d0792 0x7ac3c7855b180e 0x2b1436941eb808a 0xf9c00c862f17c6) (w 0x1eec03b871f0822 0xf245748d2d18d6 0x12dc340867d0a1a 0xde2101c55b140e)) (q (w 0x228a0f5c36103d6 0x217c02281eb1282 0xe0c5d741eb83d6 0xd863428677083a) (w 0x246c19e82cb0e6d 0xde6022885d0ab6 0x6944748c190f61 0xe0e188850f08d6))) (w 0x11ae08f83dd09d1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6980034645),(4,9445746396616225054880),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,1153027618821652640),(26,1044953874766020741),(27,810742502202318989),(28,8117454704923626340485),(34,139102515896407),(44,13825794191),(48,119989023840511190087385094),(55,16979255381),(56,19948751844240868136501252),(62,8560068465856640852101),(70,33551713361930227492012084),(77,76775866388575340004229286),(78,83019436843093),(79,432884034724107832799812641031524328800262),(81,98967321649204),(84,140200685887641),(86,139103052849248),(87,1139537711398584407),(90,76170886807767536089759877),(91,1134991228871409788),(94,7674638250120938897544),(100,797194311400996900),(101,37480537763218633274179632),(109,117661972979867),(119,981897982156111924),(120,130857454854319),(136,391835709247488007),(164,1013411081966788743),(166,131407076245681),(178,9335097463418471653463),(182,69827176489057),(185,8117549265121833009292),(192,98967322140813),(196,8707881124070914588813),(198,534845713757813220527819489320),(207,77077581330115491655917730),(217,548888),(218,1153060608398819533),(219,1035947774888738918),(220,140204712902849),(221,2515281262251981731508037960171586),(229,88253540411941717050294276),(230,9371986422124787318934),(231,8301755493232384573575),(234,9408852893623251181730),(240,810742502202318980),(244,1324083581899038726),(245,1139537163857494103),(247,15089819494548301324294),(248,1040433780048076967),(251,8560329705974398263431),(252,69822255232231323395088406),(255,1035923583082487942),(257,9335065928322455380020),(261,609136323133165828765366542398),(267,436871705521192977),(268,126455716831369),(269,32040297760945562395926534),(272,1107989974488498326),(277,122609573044256),(278,1148557006153711769),(282,574468561313719730156464185493),(284,4575269945379467411500),(288,9335047913926496256052),(291,12953493652),(293,7969822193993922060423),(294,102266259734690),(302,141304223744096),(315,76473118397809972892467353),(316,1144041311294529686),(319,124257968168997),(320,57179973738535),(322,8523265059048020844697),(323,84122639843412),(327,123706870472837),(328,1144052860663316666),(333,15503892644),(335,135252682408099),(342,1013431976379072665),(345,864788446912544809),(350,8523265057948509159574),(352,124259109511332),(356,8707908162161353302184),(359,139100905914530),(360,1153061709118423233),(366,619044376919515667490628083877),(369,11275165801),(372,139103792021709),(380,65289927187891973176606855),(381,104465954029718),(385,1107989974287294614),(393,139104060399804),(395,3911115110478942609412),(397,9445872499604613038167),(400,1135034664614461636),(401,797212457570738214),(402,981897982156013608),(403,69827176153135),(404,869298644079460514),(405,106115557081250),(407,51682885394454),(411,1108009767241474203),(412,68727664451629),(413,81920126033942),(417,139653480300713),(419,140200685936803),(421,6912925781),(422,7231862348606625349765),(424,1153061709319610556),(432,626461437836681584735795036321),(441,9445602261634255175840),(444,5192928284427280458882476371517465),(445,140200551743650),(448,8265123243004034801759),(449,76776124611457275116331134),(450,8338666980381257408572),(451,7969822190145161552008),(453,121502545141785),(456,37782953658532082238308398),(457,7969961819876021706900),(458,7933059319581075726472),(459,129757540425892),(461,144128933447737351),(462,57180980633648),(468,172884047579964346284054755408668420022297),(469,80273342496835),(471,140204712902763),(473,16913375373),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(479,77380661434359820144066734),(480,178125984538628),(483,8302007723402040770693),(487,119861063303365),(495,1468220762757849094),(496,1468229558850871302),(498,1148545463832297679),(504,8302007728900203028615),(507,76473118415821072867074201),(510,1040435979876712617),(514,129755728085129),(516,7268845915344198615188),(524,76473044556786631281811480),(525,105015844151461),(526,1139516821281816738),(527,1139514621721690274),(530,15053020595190753755202),(532,923326993851793540),(534,77078356160943125211873442),(535,932334193106534532),(537,1012666085185398941849200246788),(538,986377388634980484),(539,9408708775686396313760),(540,119860593524899),(546,101167217795220),(547,9408668237791386419350),(549,77378373745326614956474513),(550,1076480171736342663),(553,1153060606586691772),(554,1135034664614199460),(557,51683154124822),(563,436900846203305999),(565,463922444504342535),(566,5192923322692747408753945948192913),(567,869296994543485073),(582,563003284902903825),(588,68010121088617062100770900),(600,14499546213186808733714),(606,1153060607928680610),(607,981902380739747986),(609,25692699171557777468342276),(614,105011884302423),(624,140204713033921),(635,999917878962077846),(638,123709488226454),(653,12886278249),(654,9372053976120003051668),(655,4564077015301645584507787325751447),(656,52232909922324),(664,126454038601752),(665,619039843447665090482360778939),(666,1139534415481462938),(676,9408965512751395758175),(677,307041169708493863709275947074),(705,140754468946125),(706,8560118005452541853829),(719,1044941227361107992),(741,5704802357),(743,126455112343654),(744,69827377815649),(745,83019638169685),(752,184665178586136583),(753,619027450555899340452879679642),(755,8043748802220791185540),(758,7932928706946014584982),(761,1139538264241643693),(762,9408979015304142626978),(767,1071984270166769830),(778,77380661294714143345311906),(783,572025878461669447),(784,572025877991931983),(785,123709487784071),(786,5839167529),(790,1639378441399271468),(794,138554371571884),(801,314470321470415540720478142508),(805,139654017630414),(806,139654017630382),(807,131407076245678),(808,139654017433774),(811,68726725271643),(813,14430150749),(824,58337459986449486927118486),(826,124807321944214),(848,9335065917328412917905),(855,140200686035094),(857,14765711573),(863,1148541612990939289),(869,9335092956520309489832),(876,68725584339004),(888,1153061708313116862),(889,9335065928324133175444),(898,30830043577577798159613956),(899,9445872501254350430382),(900,1769950938648330244),(901,1787965337157812228),(902,3837138962656239230993),(903,1751958533056086060),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,7748447747163028619411),(908,42540468506038256227227899320390058008),(909,869296994543542434),(911,123709689569415),(912,262474421489161483201370275844),(913,69822476674246443893792855),(914,9445872504003532390573),(915,9445872482559229968544),(916,101715093651496),(919,3350811),(920,68010120926460533521105029),(921,9408965508355497230498),(922,490925348289396781),(925,6788973833459308675159),(926,563000534983155748),(927,58337533764408135539343493),(928,8301904120816314843160),(930,3350823),(931,1769972931565568044),(932,127006747730084),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(939,14499618272979467206722),(940,14794766178158820032578),(941,9408614189647384486038),(942,140202833617065),(943,16912310364),(944,8264952076524132671509),(946,3350845),(948,1148545463832068271),(950,123709890871488),(951,140203303690415),(952,3252549),(953,106115691282594),(954,3318085),(957,3252551),(958,3318087),(960,14942340130748496445506),(961,14295441555),(962,14610298737421724516418),(963,127008022667411),(964,1013430876867518624),(965,972895731307823239),(966,307042076292137574543114387500),(970,12617949353),(973,15503909033),(974,33551491928950896100589612),(975,106115020120188),(976,1148524018992881814),(977,80273342496875),(978,756685010740740136),(979,954843394345042004),(980,105562915258500),(981,1134987379439861884),(982,200665972908036),(984,1143994578694602878),(985,963850593599782998),(986,1035908187637710950),(987,684627416702812184),(988,1008886589873487968),(989,810728206269186100),(991,15503532103),(992,16980222097),(996,270245118056177705),(1001,8117414157133347430533),(1004,15053034108739421585474),(1009,1008890439170834528),(1010,4612176960270029594628),(1016,554003234286264358),(1019,7969961822626411495577),(1021,468430991464464431),(1023,37480722203628425615786028),(1025,1824030971037630470),(1027,569517707998579925212902785177),(1028,9445881510650816430255),(1030,32989308690452),(1032,12953493673),(1034,105563384938548),(1036,138554371711148),(1038,54429382639636),(1039,684616420914790424),(1041,68725181653069),(1046,120960574963865),(1052,68726724976693),(1057,122608030015634),(1063,3837242545447534395399),(1067,2150098844208105591415719610859524),(1073,342312608973602825),(1077,2150098844208105591415721020260358),(1079,129757941899301),(1081,70125667260755597067354244),(1083,1044962122311188646),(1085,139104060448961),(1086,70126220694607953212260484),(1089,1139534413736255650),(1091,7859069664260307075112),(1096,11275624553),(1102,9076843046387410583687),(1107,4685968447862754492454),(1111,105563317608481),(1115,342311506039324676),(1117,127008694296791),(1119,463924093772251215),(1120,139103053660352),(1121,69827377741886),(1122,51682885672982),(1123,779213455983067284),(1124,9076770979995400183955),(1125,69825297276990),(1126,77077323026176458423279776),(1127,10805780574),(1128,53332152991769),(1129,382838957635182617),(1130,106115020243097),(1131,1148536666665402575),(1132,1071984270166614182),(1133,69827176489022),(1134,1139538264241578153),(1135,16980090932),(1136,572024779621326918),(1138,118211795656837),(1139,262470492037476332793191841836),(1141,977380085454241844),(1142,1148557007965921468),(1143,1148538315932745878),(1144,1148557007965921461),(1145,119307280056404),(1146,60480052396080),(1147,119307280056406),(1148,15637938216),(1149,15973802055),(1150,129757540286633),(1151,12416393256),(1152,12415467544),(1153,123615875086324775648419849),(1154,1017919075747807272),(1155,9076843046387410722982),(1156,1040449725516685462),(1157,69826371108947),(1158,391835709717291015),(1159,1144041311294529559),(1160,1013428677710069965),(1161,15503532165),(1162,7121298999747529801873),(1163,122060220833945),(1164,3837386660635610390535),(1166,572016533283668015),(1167,102266125434927),(1168,990910679573176468),(1169,9482765992150951502020),(1170,16980304085),(1171,12147957893),(1172,1139534415213011077),(1173,968383332164452484),(1174,123709890871443),(1175,1148522370933604502),(1176,8523224517304854429828),(1177,534850247008244319655849689222),(1178,4612109407376003186714),(1179,84122639433780),(1180,1139529467276443796),(1181,9445746396616023613585),(1182,139654017376430),(1183,238713322386694149),(1184,139103322153153),(1185,855785096015585430),(1186,810736453881167924),(1187,954851641957023828),(1188,963858841211764822),(1189,9076770979995400429718),(1190,10805780576),(1191,1044928033289609351),(1192,47834460618772),(1193,69825498669118),(1194,116010826121366),(1195,127004935659667),(1196,382843355748802580),(1197,534845714200535078296043438132),(1198,210474592093057209478716489734),(1199,968375086901149846),(1200,118209849352342),(1201,1143998428126150782),(1202,2190762711918322396612844864274448),(1203,118761551708308),(1204,7932820611758193541265),(1205,6493974569610265034885),(1206,7969822190145161576593),(1207,1044959372391325892),(1208,7121289990348647751840),(1209,7969822190145161461893),(1210,127558517170340),(1211,252569087675446006927650267140),(1212,45633759518740),(1213,109407917236306),(1214,743151116342337574),(1215,1153045212618367138),(1216,9445881522749001547998),(1217,32039670540121858879045636),(1218,2150190453584585897409895756611588),(1219,572014334193680422),(1220,12148039804),(1221,76171071437359852419358856),(1222,65894427099298018381332615),(1223,959382182504931349),(1224,101167217803412),(1225,572010484829143110),(1226,69825498578969),(1227,6107619353),(1228,9335160511064610136211),(1229,869295895300423853),(1230,1157564757244911805),(1231,1126026915603955899),(1232,7121298997546894991409),(1233,120960574849177),(1234,137997232881726),(1235,17046528094),(1236,70125667413868634723508306),(1237,69827377856604),(1238,69827377725500),(1239,1148557008368713906),(1240,1148555905367113890),(1241,53332622442513),(1242,114905475416096),(1243,9445602263833815408807),(1244,414377898519330836),(1245,70126184012817578937352326),(1246,436871705521209361),(1247,88520819679252),(1248,563017029805252677),(1249,1035926878865449012),(1250,15839076485),(1251,58337681405931763667304593),(1252,138549807710341),(1253,67623992074260),(1254,563009333223923732),(1255,3136216737647807332357),(1256,74356280539201229489848452),(1257,68725651431484),(1258,563000536661000252),(1259,382843355278901268),(1260,828761849185280148),(1261,382835108740366361),(1262,69826236964912),(1263,1148557009039884481),(1264,885524789128048197636),(1265,108307600261140),(1266,69825297104947),(1268,8560329672983143260247),(1269,1139534415213011092),(1270,65894242622850079749456006),(1271,1126004373065261210),(1272,3763487110841554223108),(1273,7859123705255805616180),(1274,141304223744107),(1275,8523620369),(1276,139652338819167),(1277,1044959372659425413),(1278,238708374114467845),(1279,53332153073696),(1280,563000534983155732),(1281,120960776315013),(1282,14430150804),(1283,123709823819986),(1284,66498779337643682792120370),(1285,9371909852130196578344),(1286,1126035161941188755),(1287,77682560577616235778588834),(1288,62870046267194771252543621),(1289,1130504671607119966),(1290,15503532143),(1291,828761849185075333),(1292,1040432680335081608),(1293,67625669918740),(1294,127558517104804),(1295,68010194893611054185111712),(1296,8560262142083107954821),(1297,2535563671855448907461402672087084),(1298,495453140528291910),(1299,4058752127208035393543),(1301,423386199231766547),(1302,69827176489054),(1303,140204712886465),(1304,117657945956485),(1305,631419546256333135840313393314),(1306,633897540553135672388972970128),(1307,74357239914028594649227462),(1309,2535563669437339004807910449528836),(1310,66498779337645340180627590),(1311,118761685827731),(1312,123314344747336649321168962),(1313,1148555359034204353),(1314,138001461330070),(1315,495453140125351953),(1317,756688860172288040),(1318,8117414164280978440340),(1319,7969862722541807911060),(1320,810732055700734004),(1321,1139534415213011140),(1322,4575269946479180365861),(1323,436895898602676244),(1324,9445746396616225038496),(1325,9445872500154570481824),(1326,118209849352345),(1327,9445746396066469306528),(1328,1044962121438535813),(1329,972878685320454277),(1330,139105067081941),(1331,495453137709432877),(1332,105011884302430),(1333,1144052858179518559),(1334,123709823819797),(1335,7969822190145161576581),(1336,972894630654935133),(1337,77380513828852892930793632),(1338,1040435979876712623),(1339,1139548159779283132),(1340,1148557006153965730),(1341,1148524020201046182),(1342,9076811516241478590614),(1343,124257968619629),(1344,1035944471051493460),(1345,69827377684542),(1346,9076843046387410083975),(1347,123709689569413),(1348,633902378470293669816944828578),(1349,7969930297429825101969),(1350,262463237744567271133242507268),(1351,238718270792957957),(1352,633883637795520633611060773009),(1353,8781690634858913120422),(1354,65287897906426778783719557),(1355,4685968447862754230310),(1356,9408852906269715513494),(1357,69825901322327),(1358,69826371108911),(1359,76775866208405513366061204),(1360,1108016912322150575),(1361,9445881522744840306863),(1362,1040435979876737174),(1363,8560329700476370092167),(1364,9408852906269715611798),(1365,15436611689),(1366,810706762503233557),(1367,105562780344361),(1368,1076464776895651990),(1369,15973802199),(1370,382835107800752147),(1371,8560221604188903317640),(1372,42041399448665933088354105327849881732),(1373,626464157735029013051152777296),(1374,684626311486185496),(1375,549493036447842323),(1376,66498188942740944856449168),(1377,563017029335531597),(1378,851279296895164548),(1379,468396903651024913),(1380,123156577460320),(1381,828750302635278469),(1382,138004548583588),(1383,9445872506202152796324),(1385,846777897163571333),(1386,109407246131222),(1387,752191854459879465),(1388,127558516908165),(1389,92369178140696),(1390,15053020599039849799746),(1391,53332488708128),(1392,7181500464),(1393,68009936535594184767242373),(1394,1153061709319626945),(1395,50583642480660),(1396,1139531116745236676),(1397,53332421550148),(1398,572010485097603104),(1399,77380661434359818600587426),(1400,53332421550112),(1401,46731391868947),(1402,106115490029732),(1404,139653480439977),(1405,7969930302377627287687),(1407,119860593524928),(1409,936845490254913669),(1410,8486186877130551762965),(1411,126455917649972),(1412,310765968152494085),(1413,130299510718544),(1414,69825968529475),(1415,1107991623957389462),(1416,53332488593440),(1417,8523595835),(1418,14647097636780345917465),(1419,7181500496),(1420,1148522370530853014),(1421,16912310332),(1422,126458870440032),(1423,76170591646364754410602656),(1424,123315045840711638001000514),(1425,65289853400911829846261893),(1426,8389484636),(1427,120960709206164),(1428,68725651243067),(1429,9408965508355497582782),(1430,69827176046639),(1431,69825296998447),(1432,1148557009039663292),(1433,563017031013433421),(1434,12433582936723997425730),(1435,127008492937429),(1436,106115490029716),(1437,1108007568553975958),(1438,1135025313731870844),(1439,869299742785708194),(1440,631406849546548352982108921895),(1441,468430992672219143),(1442,382828510462550021),(1443,3837386691975785865248),(1444,139101174407316),(1445,69822255232244519749271639),(1446,139101174407332),(1447,168797668150216573936684183442075429158916),(1448,42540427871886547525338012638814404758),(1449,968391024383344665),(1450,8523702366),(1451,69825297277007),(1452,121502545084448),(1453,572024229395554336),(1454,563017030878765101),(1455,108312969494662),(1456,220702222412103702),(1457,9076838520244573429910),(1458,127008023158934),(1459,69827377766462),(1460,968380035508904086),(1461,990909030104334517),(1462,116011228922022),(1463,69826370846779),(1464,9408979015305954599074),(1465,981902380337037398),(1466,118761551470739),(1467,118761685926023),(1468,8117540287062857785477),(1469,14295769269),(1470,54432134520902),(1471,69825901289497),(1472,8560329700476840444040),(1473,1144052852139499615),(1474,122408425186410819356295234),(1475,119688342092277903713206338),(1476,631423777755100336306609701014),(1477,563003286044188704),(1478,103366442524835),(1479,5192923322692747399739599867871377),(1481,68726725247067),(1482,1040453574210543766),(1483,77380661420849021262217422),(1484,972890232742617221),(1485,1144052860663341242),(1486,122060287959175),(1487,69823657410009289765077124),(1488,69827377872990),(1489,122604070322279),(1490,1468220762757849127),(1491,468430992672694351),(1493,15089733919008555704326),(1494,53331683303456),(1496,1107989974488645798),(1497,53332152623124),(1498,119859250946199),(1499,9445746397715736682656),(1500,113261375840399),(1501,6198795139782940852264),(1502,135252279582870),(1504,4787208281858330549579496553808040),(1505,572014334193565744),(1506,122601385640006),(1507,9335065929974743072916),(1508,8275485590897981956027835883208736),(1509,9076798002144061571225),(1510,131404995559591),(1511,17614238568165740802326436309092384812),(1512,74356907868122320655925398),(1513,8117526762517664243845),(1515,7785255666367503343748),(1516,1108012517094375590),(1517,69825901346878),(1518,7969822190145161560199),(1519,1044943978355105801),(1520,1139533865322266720),(1522,53332488675408),(1523,806236701269721128),(1524,15503892517),(1525,103912372674652),(1526,307042379040141845761037533250),(1527,6789122479188201316485),(1528,968389931314954393),(1529,815243901531111464),(1530,1139534415481446553),(1531,140204712829121),(1533,999917878961578119),(1534,633902378470036933849577357485),(1535,7969952820925654245509),(1537,101167217918085),(1538,1144006670839177256),(1539,123709823819924),(1540,120960574963860),(1541,9445746396616023728281),(1542,9445872506202488479932),(1543,563003285842878496),(1544,69827377872958),(1545,69826371051545),(1546,1013402835629580436),(1547,990910679573217413),(1549,6510329873),(1550,53332018831392),(1551,9445746397716005191887),(1553,66498963782546636447826053),(1554,65894242622850078675615876),(1555,9445746397716004733073),(1556,9445881514501254799550),(1557,77380587521267341637361870),(1558,972891882010124421),(1559,8523368657784919343254),(1560,8560239617486827618436),(1561,1153060608667254977),(1562,1153060609606779073),(1564,8301863588420205617302),(1565,9076667380160198443158),(1568,2576128491667288936085707345477676),(1569,77379554490087314904318097),(1570,1153060607593390268),(1571,53332622934041),(1572,9076798002144061571207),(1573,9076770979996205637767),(1576,81917643235378),(1577,139102651064525),(1578,53332622385169),(1580,121506840191070),(1583,15101239444),(1584,8302034753247350726816),(1585,69825297096763),(1586,69827377815614),(1588,81919455436868),(1589,120960574726297),(1591,1022438075987951764),(1593,1153061706366836926),(1594,4990022473165680938140083596443780),(1596,53332622811168),(1597,118761685950612),(1598,9076798003793396162710),(1601,1777731),(1602,5839020054),(1603,968378385436033174),(1604,1148557008301646017),(1605,6510272579),(1606,7969822190145161576583),(1608,8302007711854148894856),(1611,1108001519562064022),(1612,9335065929974743187652),(1613,1148557009039925461),(1614,1040432680939102358),(1616,9297848144166145523836),(1617,98410317651988),(1619,12148088980),(1620,1139510223473770644),(1622,59380607868999),(1623,981901280825409620),(1625,139654017433777),(1626,1040435979876712614),(1627,47834460635158),(1629,887308094182588581),(1630,88859885128367218314510342),(1631,15503769769),(1632,1135008822265348120),(1633,563003285440069692),(1634,981897982155882520),(1637,6789194545579406041221),(1638,563017029805056045),(1639,7859141725702904250504),(1640,7859141730651176378516),(1641,51682885648409),(1643,6789122479188201341073),(1644,563000534513369133),(1645,16040902799),(1646,1468229559052197894),(1648,572017632124526614),(1649,9076667380160198467753),(1651,9076770979996205891737),(1652,8560118009301033877637),(1655,1135008823070654488),(1656,1148541614467629209),(1657,1148524019798188182),(1659,572025879535558743),(1660,563003285574426644),(1661,1067474069577007252),(1662,117112082473108),(1664,4612176961917619044372),(1665,53332488675353),(1668,9445602264933327044669),(1671,32038674249289998237229062),(1672,572017632325853246),(1673,1008926177124515936),(1677,122060287959187),(1678,262472305979671137239970709570),(1680,7969862734087149789317),(1681,572024230133956687),(1682,14647012045846229434372),(1683,119687567288493311217205314),(1686,120960574496901),(1687,69824827506713),(1688,7181320242),(1689,17114325155),(1690,9445746397715535364256),(1691,15973802153),(1692,563003285440184340),(1693,8560257638483614703761),(1694,12148088853),(1695,1139548160517701825),(1696,2150190453584401461496005454520324),(1697,2150158272886700134584117446836249),(1698,2150158270771006118243477641109550),(1700,13745237663752),(1701,53332488167441),(1702,8302034753247350358161),(1703,13745371881480),(1705,382835107062530056),(1706,1044949476047913093),(1709,968378385838686361),(1710,8301994206005149507717),(1712,69827377856572),(1714,427876601364160532),(1715,15089828501747556081668),(1716,572010485164728400),(1720,68723436593188),(1721,138546988802140),(1722,382843355748802585),(1724,69827377815646),(1726,1010192321428087877940015546413),(1729,17114325164),(1730,1783483730447704105),(1731,572025879065780257),(1736,119688268305299409180672066),(1737,1148515773058433174),(1738,7121163872514973270152),(1739,139103053545568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3532366c4af1455 0x1145f047378352 0x1fac30983f68f1f 0xfde0f5804509be) (w 0x302c5fa83cf178d 0x21fe2ad86f70a1e 0x3dc08380191571 0x143c43f8c0b17ea)) (q (w 0x326c317855b0dee 0x1a3438c86ee90ff 0x326c37b862f10fe 0x18c43ed837b0d46) (w 0x1fd238ccc9b10fe 0x7ac1fb87190706 0xfde2c6873a8707 0x7ac1c182011202))) (q (q (w 0xe0e26f81eb0832 0x75c50386810581 0x1c665bf878e8833 0xde65fb83c906f1) (w 0x9741bc894110cd 0xde638c8b7f008a 0xde44a08419107d 0x7ac1c187190ab6)) (q (w 0x228c40b888286f3 0x217c0f5804506f2 0xdc44f741eb86f2 0xe0e188819e86f3) (w 0x9de13b86c70635 0xf242ea80af0d96 0x7ac30681650b9a 0x175410182768833)))) (q (q (q (w 0x18340b285cd0792 0x80e20c82cb03d6 0x2a1468983ed156d 0x19dc25b84b50772) (w 0x9dc34882dc84ef 0x1b1c3618ac70f9e 0xc6c4198ac90fd6 0x5940e281bd008a)) (q (w 0x18341e485d505d2 0xa6c20c81df0b9a 0x103a022c20303d6 0x3f41dc871f07da) (w 0x14346038a0715d2 0x10640ef80450ab6 0xa6c1e4860d037a 0x1c3c3a9404583d6))) (q (q (w 0x7ae49b815c82cb 0x17dc101c47b0c9d 0x19f452284ff0526 0x9de34686ef0de2) (w 0x13d216ec12f1211 0xb8a18dc5970a0e 0x19f418d44198f36 0x223a361c6931486)) (q (w 0x1d7c29b85410d66 0x316447646c7916a 0xebc2fa856f074a 0x1b0c45286c713ea) (w 0xa641bb881b07d2 0x226c45c841915c2 0x17f21d7c861115a 0x1e8a20cc3e90c22))))) (q (q (q (q (w 0xafc09881331806 0x1c3e0418b228d97 0x186c30c86050bd1 0x165c34984f507ae) (w 0x1d4e550864e8e33 0x1c6433e8a4310c1 0x13ae27589548e33 0x223a38cc5070e31)) (q (w 0x6640a080eb0a06 0x1b2e365884c8f1f 0x1c6445281150f1e 0x1e3e44d88b9075e) (w 0x1b9431882cf0d9d 0xbec27f837b06fa 0x17ac1eb81e309d6 0x1b1c35186050bd2))) (q (q (w 0x1a4c30d86191036 0x1c64452878f1172 0x13ae44d88b9075e 0x17ac1eb81e317a1) (w 0x186c30c86050bd2 0x14dc3af46c78d26 0x223c50184b31272 0x6640a080df01d6)) (q (w 0x4cc3d181150d96 0x229427586c70262 0xebc45c889b0e32 0x4c00e87a289d7) (w 0x12c45a046c78032 0xddc0f78115018e 0x81c4308147028a 0x1de43bf874503d2)))) (q (q (q (w 0x17a42f5804f07be 0x108430e860515c2 0x186c30c84230466 0x1fbc1d788b910f2) (w 0xc6a063c7ef0332 0x19f430485e907ae 0x18641868a43106e 0x17a2103c6930c36)) (q (w 0x81c43044b18c12 0x140427a4207914a 0x31c10346cb8966 0x22e444d87ef09d6) (w 0xc3c43040c7875e 0x1e8c0d18a6e840f 0xbec5f882c71896 0x1a4c430837719e6))) (q (q (w 0x31c103850b025e 0x13e2063c89b1172 0x160445243af992e 0x1a142b784f90a12) (w 0x269c097869305fe 0xda436e44eb8dae 0x81c30c861d09d6 0x3ac4f5888e840f)) (q (w 0x2b43c444eb81be 0x6ac43040ad8b46 0x1e22056c89b015a 0x21846b985370356) (w 0x2b644d80c7015a 0x17c4372c3e91159 0xf5c342830503c6 0x186c30c84f709f2)))))) (q (q (q (q (q (w 0x37c0bc45f18d26 0x25c43081410356 0x45409987a3030e 0x17c61b48d1b0be2) (w 0x21840a083071559 0x1b1a38cc115030e 0x14dc38c8c7d0be2 0x1aec6b98ba1067a)) (q (w 0x186430e86171822 0x1b922f8c8b50d26 0x218418688370962 0x1b2c1eb861b0c32) (w 0x17c634985f1111e 0x4340d5803909b9 0xafc6014039867a 0x223c0a080eb109a))) (q (q (w 0x1e8c0c388610072 0xebc29b81150266 0x35cc5d086dd06d2 0x186430e86170d76) (w 0x17c468d88b50d26 0xebe0c38d648073 0x141c01c45f181d6 0x226c06382070fde)) (q (w 0x2c3c4304039815a 0x186430e86dd06d2 0xc1c43040ad8d26 0xafc09887a315a6) (w 0x2b6056813306c6 0x13ac36e83af134d 0x186430e80ad109a 0x31c10387ef0dae)))) (q (q (q (w 0x2d5201cc0391136 0xe606380390ade 0x229436b8581134d 0x131a01cc0c70072) (w 0x3ac0a040ad92f2 0x137411a84d4840f 0x2e9c2318b7c846b 0x59e0b386d086c7)) (q (w 0x13ae25a854f140d 0x153c2e081ab10b5 0x59c2e046c780de 0x153c35286c70a6a) (w 0x2164022885a82cf 0x17040d588588a6b 0x59e0b3854f09d6 0x109408b811b0e29))) (q (q (w 0x1b1e186894289d7 0x1a1a372c66f12b9 0x1f1a38cc1c10386 0x17c182475f832e) (w 0x1dcc5b1824c80bf 0x164428381668f1f 0x1bc423487f8dfa 0x164c16848e3908a)) (q (w 0x11403787a691d3 0x1a942a78c349213 0x158c61a454f8dfa 0x1dcc1d1491b8dfa) (w 0x2d34183835703b6 0xa6430483a89273 0x223c43486b1074a 0xda41ae8727105e))))) (q (q (q (q (w 0x22544468a810dba 0x24e40578a650fce 0x1a8c34a86fd0b46 0x11440543a99236) (w 0x24e638d83a09237 0xea648d81ab0751 0x26dc17e867314ed 0x76c3b983a1056a)) (q (w 0x2d3415f83570dfa 0x1ac43cf83070d42 0x1a861f184f48ce7 0x6ac22980090871) (w 0x1404529855b06ba 0x114e37e880f1016 0xda379c0df0de5 0x117436a8acf06b6))) (q (q (w 0x1bf424d83c50c5e 0x1e7e2ca8c1e806f 0x141c37e8037195e 0x19cc444854f0ac6) (w 0x346c63a491b8752 0x24a461585950d96 0x24a634984b30a02 0x1f341ae8b8f0979)) (q (w 0x12f637e8147032e 0x156c25e8195028d 0x153c49487e90de6 0x24ec3e644bd8dfa) (w 0x1fa441884bd00da 0x1bf42ad854f1252 0xea42a784531236 0xc341b08a06897b)))) (q (q (q (w 0xd8637e855b0e4e 0x18c435387731271 0x114c1b08c0d0da2 0xc341d4854f0dfa) (w 0x25fa1b0c55b097a 0x12f41b086fd1016 0x874031814286c3 0x5021d4c1bf037a)) (q (w 0xea4158801f032e 0x1ff44b080eb022a 0x6c00880171312 0xc341b086b11106) (w 0x25fa1d4c6b10e82 0x1bc37e83a9101e 0x2d2442343a986c2 0x114e03780df01d6))) (q (q (w 0x198c265843d0925 0xe9423682990a6e 0x117c58a879106ba 0x18c4317877316e6) (w 0x153c2d1887b0c4e 0x182c40781b110da 0x114c0a3806d0f9a 0x1bc1d488310fd2)) (q (w 0x50a25ec6fd06c2 0x2d443e6811500da 0x1dcc2b1835d08da 0x654418880f0c62) (w 0x1fa4229887b097a 0x1bf41b083a900de 0x165428386a086c3 0x12f626384a508a7))))))) (q (q (q (q (q (q (w 0x2e7468d80350771 0x141c24a83e308a6 0xc9a350c5950d26 0x157c01b46d186da) (w 0x141c2ca8bb6806f 0x1bce0368d4e8abf 0x7c25085630b8d 0xee427d81150de6)) (q (w 0x6400e80130bce 0x296c2af83250872 0xea42a786fd0356 0x1c9e1b085070d26) (w 0xde1d48673006d 0xcc2ed862713b9 0xf343f68abd0822 0x1a041dc81b10c1a))) (q (q (w 0x157c3508b9d1a36 0x165424a83e308a6 0x1fd43ee8037198a 0x322428387270fb6) (w 0x1bf41d483610d26 0x1a4c67340378a9e 0x32bc0378b7306c3 0xed41db83b91932)) (q (w 0x2421c801d0026 0x144c0a48a5b0ac6 0xc3c0d7854f0dfa 0x1a043004009806e) (w 0x310a1d4c68f09ea 0x16440b3454f8b2a 0xc6e345831a82cf 0x157e2af89bf09f9)))) (q (q (q (w 0x13dc27d852d0b41 0x15f431f86e08a5b 0x4cc09883b48ce7 0x51401181408e4f) (w 0xb1438d837e8047 0xa2617d83010512 0x13521bfc0870f89 0x1f223a0c3cf0ab2)) (q (w 0x14ec21247918682 0x10c01389828f93 0x5040a384cb098e 0xb1c09880dc90f7) (w 0x1c42d40dd8976 0x1d443d7862c9107 0x1a6c34c83908f5f 0x246e2b78ba08d37))) (q (q (w 0x88c4a7808110f9 0x24a64ab831103ea 0x24e603780451115 0x24ee0df81c30bf9) (w 0x2506407868f07d2 0x250e2ce859b01dd 0x238e423804511c5 0x2a4a4a7c5510871)) (q (w 0x253a4aec1c3037e 0x112468e494f8ac2 0x1c14d87a68893 0x4400d860d1282) (w 0x25024b0c1bd002e 0xfa44ae49418c1a 0x4400d87a892bb 0x18bc2ed4979802e))))) (q (q (q (q (w 0x25fe0e181bd078a 0x2e224c1c56118c1 0x11f6345847d0906 0x131a030c0e500c1) (w 0x269e07289898956 0x1c30186090b3d 0x125421c459f92f2 0x17042e2854d0ab2)) (q (w 0x26fe2ac8a58936f 0x26dc2cc85930872 0x133414f49b78df6 0x242441080a9104a) (w 0x25e41878a5d101e 0x4400d87db002e 0x20b440c85da8153 0x8f405486770792))) (q (q (w 0x1e9c48481c3037a 0xc3c52e880f0b3e 0x6c00887db12f2 0x274c26340a9802e) (w 0x1ff408782ea853f 0x70c0de8a1c8b3f 0x297240cc5d70c6a 0x20624f3c7db061e)) (q (w 0x20660e181bd047a 0x167a0b2c1650549 0xcf42a188e71072 0x6f40e086bb0d72) (w 0x2cda2cfc81b100a 0x2d4a4aec95d08fe 0x25743da80a90ade 0x257600b80110036)))) (q (q (q (w 0xf8c4ae869309e9 0x24243d984b30a06 0x257600b801b0022 0x257421c85530d65) (w 0x4448487b318a6 0x1c624aec0170036 0x1ecc25c86a50d26 0x5c00d80111212)) (q (w 0x1e140f78a5693d7 0x117c1ef877b0efe 0x17a4027897f0872 0x261c33286670d3a) (w 0x242440d88050db6 0x2a4008801b002e 0x16044f586390c0a 0x32a43fe41ef904a))) (q (q (w 0x6f40e080df01d6 0x169429f8bec93d7 0x117c4f584c70a42 0x1c6425284b90872) (w 0x1ecc358880512fe 0x2a400b801b0022 0xc5c2d58b0893df 0x10e429f845f17da)) (q (w 0x129425c84c70992 0x206c402897f0e32 0x1a2c30280a90d62 0x6c00889090f66) (w 0x10e60f786a3002e 0x25fe2f58ba50bd1 0x14e405489eb0871 0x1a2c30289ef0b5e)))))) (q (q (q (q (q (w 0x2a40f781990d46 0x6c00889090f66 0x9c18b4439802e 0x1a2c38c84a50992) (w 0x21ec0a385390d46 0x7bc0cc8c1d13d6 0x4448487b30152 0x18ec40d80170036)) (q (w 0x250440b41ef8872 0x24244ae880b03de 0x7be00b801b0022 0xa143d2860b12c1) (w 0x1f6c4bc80a9102e 0x44124823d050b 0x2e4a21cc0170036 0x22fc21984250a76))) (q (q (w 0x10ec22c8c09094a 0x1ed42ed86270c6a 0x281414d83c9101e 0x3ac07380e10f4e) (w 0x5c008801b047a 0x206c40281c3037a 0x1bb245fc0df1042 0x19dc1aa8d330e06)) (q (w 0x1a5c3278c09104a 0x1aec21384590d2a 0xf242ed86270c6a 0x168c12181c3047a) (w 0xcf440c860d1042 0x25060de81c105d6 0x202c2a0838513a9 0x1ff4175833d1282)))) (q (q (q (w 0x70406f8439117e 0x7bc41081c3037a 0xef453f86b8870b 0x150426384cb0cce) (w 0x250221cc1c3037a 0x208421c87a7021e 0x5c00d801103de 0x1ad416b4439870a)) (q (w 0xa742cf46b58cd2 0x1e7432e865f090e 0x340c29d86b50672 0x11643598839101e) (w 0x176c31386350876 0xf243da87a50c06 0x8f414d82c112ea 0x208440281c3037a))) (q (q (w 0x10e43dd838503de 0xb0600b801b0022 0x1e942d68d850739 0x180c30984870ee2) (w 0xb42ee83170782 0x131c26584a9077a 0xcfc40d81bd1372 0x273431486271402)) (q (w 0x1eec160880b0a82 0x6c00883850872 0xa140f78821002e 0x6c0088249047a) (w 0x157426e402d802e 0x8f6301881883df 0x20041aa83071719 0x1fe43478418850b))))) (q (q (q (q (w 0x6fc302860b102e 0x189c1cb42c18386 0x1a5c0e181bd0d76 0x1c3d38821104a) (w 0x6c0088909047a 0xc3c09a41bd802e 0x13343488cb5060a 0x209426f81bf0382)) (q (w 0x44484882112f2 0x4d640b80170036 0x12140e0c50d0b7d 0x15bc6208b2d11ea) (w 0x4d431c8d791666 0xd0419f81ab0aba 0x8f400387a7037a 0x206c40288250d2e))) (q (q (w 0xa143dd802d1026 0x6c00889091042 0x26da09ac979002e 0x25e409a81ab0a1a) (w 0x22420dec02d1026 0x6f44058007068e 0x258209ac979026a 0x4409a87b30582)) (q (w 0x193a0dec0170036 0x3ac1bb86f10abe 0x90c0de87b50152 0x4d43d986fb0b2e) (w 0xb440982850f76 0x1ea400d8011002e 0x5c00d80111016 0x193c1bb86f08153)))) (q (q (q (w 0x12cc1218b3708a6 0x2a437d868b0b2e 0x6c00881350f66 0xb44098979002e) (w 0x4d44f387b28153 0x6f600b801b0022 0xa440e1c54d140d 0x8f612484b30e32)) (q (w 0x1ed463283af1af1 0x8f440580eb12c2 0xa143dd80a9104a 0xdc41086930582) (w 0x6f409b802d1026 0x6c00b81350f66 0x1042008c9790022 0x13ea00bc4f50456))) (q (q (w 0x441dc83b70a06 0xde29b86bc805b 0x10d421785090b41 0x13ea054c6d70022) (w 0x441dc83b70d26 0x2a60548135825e 0x4bc054869309fd 0x2a600883b9076e)) (q (w 0x6f607180e90e21 0x1942115c2470f75 0x8f62fe85f90526 0x10bc1db83bb0c1a) (w 0x90e34986d70022 0x141c3d5891b09e9 0x2bfc1dc83b70012 0x442148435085e)))))))) (q (q (q (q (q (q (q (w 0x90c3da86390d26 0x160434a8a2c850b 0xee41dd82bf0d0e 0x344c12187b50d26) (w 0x10d4214842f050a 0x17443da42c18022 0x1dec4bf43478486 0x17c43d343858f0a)) (q (w 0x2e84689856f0d96 0x10d421783b7068e 0x18e434980110852 0xb043dd80a90f6e) (w 0x2bfa1a3c2430f6a 0x10a421a842f0012 0xe5e1a387ab0022 0x10d4214842f0702))) (q (q (w 0x8c5a743818022 0x5042d78c79168e 0x1a742f4804f0332 0xe044c38a2d0cca) (w 0xeac3d184ff022a 0x18e434983b9076e 0x1ed430280a90f6e 0xe5c68983470486)) (q (w 0x4421a8429085e 0x10bc21a83970b42 0x13fa054c6d70022 0x18d42ed42438b42) (w 0x95e12b8bce868f 0x4541c0c199040d 0x1a4c1dc83b709fe 0xa1468982c10f76)))) (q (q (q (w 0x4421a8429085e 0x276c12b82d6872f 0x279434f84c70c82 0x15bc36f88cb0dc2) (w 0xeac3d180eb072e 0x254c33982c10f76 0x10a421782851a26 0x95e0548011086a)) (q (w 0xee41db812f0485 0x4421a842f0dae 0x10d41428257198a 0x1a4c0088429085e) (w 0x168452987aa8487 0x10bc1da856f1186 0x90c3d386d7086a 0x13d2054c0110152))) (q (q (w 0x1e9c05482578a06 0xee41db86930486 0x142c54540a98022 0xed42428491003e) (w 0x1eaa121c011076e 0x16b429b8541145e 0x344c121856f15fe 0x10bc05487b10b2e)) (q (w 0xa1600884350852 0x16b429b828709b9 0x344c121856f076a 0x10bc05487b10b2e) (w 0x141400884350852 0x5a121c2850f4e 0x5e08a814500c6 0xedc1da802d0a06))))) (q (q (q (q (w 0x1edc0cc868b0772 0x1ec42cb8d130486 0x10a421784350152 0x5c27d402d8022) (w 0x1eac29b8a2e802f 0xb43d38b8b0b5e 0x344c12187b70332 0x10bc57f856f0b2e)) (q (w 0x1ec40088429086a 0x81c115402d8152 0xb412b422b81be 0x1a2c00883b9076e) (w 0x1e9a121c0a90f62 0x2bfc0a082430456 0x4542148435085e 0xee41db802d09fe))) (q (q (w 0x2a43d8868b0022 0x4bc662422b8332 0x10a421a842f0456 0xee41db802d09fe) (w 0x2a43d8868b0022 0xb418d8d12805b 0xedc2148435085e 0x2a43d880110772)) (q (w 0x1e9c1438966805b 0x8ae06f8a708153 0xee430580070151 0x10a4217802d16e6) (w 0x281a054c011086a 0x182c00387a70aba 0x10bc0168b730772 0x90e00884350852)))) (q (q (q (w 0x1c3d385110151 0x10bc0168b730c16 0x2a600884350852 0x1e9c1dc83b509a9) (w 0xb45b9860b000e 0x4421a8429085e 0x2dcc05487b70716 0x10bc1218d13005a)) (q (w 0x95e00884350852 0x344c1dc838b1811 0x2dcc00387a70486 0x2a43db860b005a) (w 0x44214842f086a 0x2f605280bc850b 0x2f042ed823b04be 0x98c11d80bc8583))) (q (q (w 0x102c20682c10c6a 0x134c10b801f0642 0x1edc12b828501be 0x182c00387a70152) (w 0x8041218d131212 0x2dcc1dc83b50776 0x10a42178435005a 0xc8200fc2cb0022)) (q (w 0xed41dd86131212 0x10bc21a802d16e6 0x1e94054c0110852 0x14dc5b5401f803e) (w 0xed408784d8817b 0x85e00387a70772 0x14446898d030f6d 0x10d40168b730a1a)))))) (q (q (q (q (q (w 0x85c0088429085e 0x1c3d3801f0f76 0x10a4217802d16e6 0x1e9a10bc011086a) (w 0xed410b8007017a 0x10d40168b730772 0x1eec0088429085e 0x2a43d2860b003e)) (q (w 0x176c1328a4c803f 0x143c0f740a999f6 0x7be2c88c48817b 0xc8210bc49d0825) (w 0x95e207824392de 0x784142c0330825 0xc842ea826908a2 0xe7431f8ba08583))) (q (q (w 0xe5e08384d88717 0xc1c357805b14f5 0x4143d9439d857e 0x4ac3d943ab81ea) (w 0x2043d943af824e 0x38438443bb80ea 0x1036009801e8817 0x10d624d871f003a)) (q (w 0x2de221cc5430b69 0x11dc05c403f807e 0xc82269c1a70186 0xaa4195455f8b9a) (w 0x2ddc07d87b08553 0x281401d85030966 0x11e41e7459f912a 0x12cc5cf84fb0a4a)))) (q (q (q (w 0x11fc27a45a18d1e 0x4a2f8c68f0bf2 0x28da35ac5670aaa 0x4a38cc68f07de) (w 0xfe01f85590a9a 0x22523b8c9f90b5d 0x340c45547a396f6 0x20062e688768f53)) (q (w 0x1741fe80d70f61 0x74c1868cbf0ee6 0x3540b843fd904a 0x15c05c40d5819e) (w 0x69c06a87b100a2 0x1bcc12f82670fae 0x4541fe883d03c2 0xff609b8a3080af))) (q (q (w 0x99c05c84d31771 0x271a269c23b04be 0x134c3b981e1061a 0x18c1fe81970fae) (w 0x20940a08143032a 0x2b0426d43fd822a 0x283c37f86770aba 0xa41cf82b1042a)) (q (w 0x234210ac30d0ee6 0x22ac3eb848d0e42 0x8540ca81ab034e 0x20940f080571166) (w 0x265c02288bd1172 0x16cc230878480af 0x27e424688d10e16 0x51445587d700ca))))) (q (q (q (q (w 0x22e40ca81ab034e 0x12364508997110a 0x134e0bc852b02c5 0x99c24688c701aa) (w 0x22f408a8057047e 0x38406f88a1008a 0x28c442983fd01ce 0x1f6435d4057826e)) (q (w 0x9cc1c843fd8e7a 0x1aec27384690a32 0x19bc15c832f0656 0x209439e82d50cd2) (w 0x11445e81c5110a 0xcf442981151142 0x22542cf87a300ae 0x10cc23483fc80af))) (q (q (w 0xaec19780e709ce 0xb5416d86690cde 0x27e44d987d687fb 0x1bfc0148195034e) (w 0x852014c8250b46 0xbea10ac17904ce 0x3ec3d881f3167e 0x15740d582150076)) (q (w 0x11441280291156 0xcaa014c30d1142 0xc3401482650ce2 0x4ec1fe4029904a) (w 0x180c0f188b3041e 0x19dc2ea83050f1e 0x31bc35d84db0c4e 0x14dc15b866901be)))) (q (q (q (w 0xb5416d87731976 0xcf413283490e7a 0x22f44298885104a 0x4ee41e81c5008a) (w 0x1f5c107c11d0de5 0x15743d44215834e 0xec16ac1790a6e 0xb5201dc18103c2)) (q (w 0x1b46a442d5842a 0x30a246c83d0693 0x27e403188ab0942 0x1f5c08e832f0286) (w 0xb5406f82d9091a 0x4ec10a803b04be 0x214c014883d0302 0x15c5bd88a1038a))) (q (q (w 0xa6433859f112a 0xc6408181a319a1 0x219c01487f5112a 0x14ac3c181628077) (w 0x8fc13288c702f2 0x15e165818103c2 0x214c18a851102ad 0xa43fa886700ae)) (q (w 0x365201dc8950076 0xa43fa803b0066 0x40c44a403b90ce 0x1fd202bc0290fea) (w 0x333a09dc02912c6 0x1fd409d8033061e 0x225402b88670052 0x1fd40d180570076))))))) (q (q (q (q (q (q (w 0xbe2014c8670052 0x164463e403b861e 0x4ee1e5839680af 0x2f210ac55509ad) (w 0x15740e040bd8206 0x94c12882da8383 0x150441185b484a3 0x179c1f1801284cb)) (q (w 0x1eec4cc81f085ab 0x7dc34788dd0832 0x28c58385cd1226 0x113c07741f18c06) (w 0x28120fbc52508e6 0x158461142f9819e 0xa5c05243158856 0xe5e51a86ec852f))) (q (q (w 0x28b220cc63f1445 0x1d5c5c3848d8d3a 0xc12273c7790ef6 0x17a40f183d71296) (w 0x2d1c1c2452b8bd6 0x4c43dd4385983a 0xd43dd45918266 0x1f7c10787c48b3f)) (q (w 0x35e2107c1af0362 0x214442585e78b1a 0x1ae2338c4df11c6 0xdb41b583910a8e) (w 0x161c34b87590f32 0x2d744ee47598b1e 0x161c2c7839111ce 0x2ccc6bc836d06d6)))) (q (q (q (w 0x213442086971822 0x270c42588270c12 0x1e3c00488508f1f 0x1e663cf80ee8f1f) (w 0x1e2a3d1c36b1445 0x5341d0478b87ea 0x31cc2e2414d8dda 0x1c36151870c8743)) (q (w 0x112a3d4c4e712fd 0x1bba154c3730552 0x66c2da43738cfa 0x30440c58ba08ddf) (w 0x1d063a080ee8317 0x34427c852f0d0d 0x35c34340d1819e 0x135c26c85290b42))) (q (q (w 0x173434784b301a2 0x149459b40d1801e 0x3443c587bb182e 0x1752068c4b30ffa) (w 0xf3c26a84590c1a 0x173425980d101de 0xfbc30685f081a3 0x140c2e684b301a2)) (q (w 0xa5e241829681a3 0xfbe42380071089 0x2d62241c5090a1e 0x125c42487c50336) (w 0x3ba26bc485092a 0x135e26b844f0aae 0x238a26cc6931795 0x14dc4da41f183e2))))) (q (q (q (q (w 0x6643ef44f99092 0x13e642484f90a53 0x28a2d0c50b09b1 0x1f425145f1997e) (w 0x7d44ab838310fa 0x1ff42f883ed0146 0x1f6583844f0c06 0x214c6b485a1108d)) (q (w 0x7dc29b848500fa 0x10c429384f91092 0x1f626b844f0ada 0xe0e24a855101dd) (w 0x3ba03ec07d089e 0x157a251c4951176 0x135c22786030792 0x16d203ecb0700fa))) (q (q (w 0x12145f244d78332 0xb5429385a089f3 0x149e22781f70ffa 0x142c293812f09ed) (w 0x121426b41f783ee 0x7de0fb87df0a6e 0x113c0fb83831091 0x2e623780b883ef)) (q (w 0x14dc0fb84f9108d 0xe0c2ae88488707 0x7dc4238007108a 0x2c54413407d80fa) (w 0xe0e503884883ef 0x135e2b78d7910a5 0x1b4a27cc02b062d 0x1f4352852791be)))) (q (q (q (w 0x2fb44e188528abf 0x14fc29c89df0adb 0x1f14424819b0b6a 0x11d424b84951566) (w 0x7c442080ef08be 0x1f43598845090a 0x149a2f8c6b111c6 0x157c2f882e90cf6)) (q (w 0x15b2293c07d107e 0x16d429f8539145e 0x2acc3e288490336 0x117c23a8497092a) (w 0x12140f8884101de 0x238c03e86b3108a 0x2acc4e1455f8d62 0x160455d856d8c6e))) (q (q (w 0x7c446f8a2f10a6 0x21222f8c8e3107e 0x11442af85f110fe 0x238c242807d0a4e) (w 0x6d43cc4527907e 0x238c28386fd02ce 0x157e3458aee836b 0x1c923c5c7fd0ee5)) (q (w 0x1c1e3c5823b0e0e 0x1c9658588df0da9 0x1f1446f81a708d9 0x1ff438387250922) (w 0x20fc0f881b51092 0x157c42988e30ada 0x11b641f88e30ffa 0x197c3cd82a1104d)))))) (q (q (q (q (q (w 0xe1447386271096 0x19941b688df0da6 0x2c4c36d86e10d2a 0x210460e8aed0b02) (w 0x214c2b684df109a 0x7c422f846d0df2 0x211441f81b51092 0x1f7c0cc88e30d66)) (q (w 0x214c4fb87c51a76 0x3bc16a846d0df2 0x6d442485270ffa 0x34fa236c83f11c6) (w 0x1c1e31782e90cf6 0xa84425879b104d 0x2cbc33288e712fe 0x137c2c086db1626))) (q (q (w 0x210442687570ef2 0x17c432f848b090e 0x1b4c42986270ada 0x20fc0f888df11da) (w 0x11b435288e30a2e 0x20fc0da88490e0e 0x1be43458a88836b 0x17c62ab81b488db)) (q (w 0x1f7c383c581188d 0xb544fb87c51a76 0x1ff447185370ad6 0x131427c84c68e4b) (w 0x11b42b5894289f3 0x17c439288530d46 0x149c41f88e30ffa 0x2442441b5836a)))) (q (q (q (w 0x20fa0dac83f036a 0x122c3d445278012 0x17c636d8abb0cca 0x13142d6843d09cd) (w 0x1994333853712fe 0xd742c086db0be2 0x7c426f884d1082 0x21240da860d1096)) (q (w 0x15b441f845f0a4e 0x249442244c591c6 0x157a262c8e3098a 0x1314429855f8df2) (w 0x131641f88e30ffa 0x1a8c23685831285 0x20fc47187fd0df2 0x14ac09785288be3))) (q (q (w 0x1a741b48693070a 0x211451686e10cca 0x238c26f884d1082 0x904359452983e2) (w 0x169427c424191c6 0x30741c28bed0cd6 0x9042c0852889f3 0x6d4306884b098a)) (q (w 0x214c2b685271092 0x13e2120c8e30be2 0x199436d85730b52 0x122c24384e712fe) (w 0x142c42287df132a 0x214c2b682410a06 0x212c29388490be2 0x213442081b50c1a))))) (q (q (q (q (w 0x7c435888e309be 0x1a1417a84fe836b 0x13d41eb85e883e3 0x17f2120c4a50cd6) (w 0xfa42e6860d0526 0xbd632586510d1e 0xe12262c08317ad 0x21040fb438595da)) (q (w 0x2e820fbc7df0332 0x26b418f86b9011a 0x3342046c6971186 0x170227cc845126e) (w 0x30ba03ec5c500fa 0x4c4180452787ea 0x3022294c693058e 0x1612295c4b701f6))) (q (q (w 0x140c5bb456d810a 0x159c16a45738966 0x2c9c48b8a3f0a4a 0x15cc04187bb01ee) (w 0x1f2292c5050ffa 0xeda2c2c5970df6 0xe540ac81070ae6 0x14943fe883f061e)) (q (w 0x4bc282869309f6 0x6d442843958966 0x149608689f28a0b 0x14922d4c55901dd) (w 0x14962818c7b0ae6 0x2e5a2b9c32b073d 0x15342d445f18d52 0x13b427886f48b53)))) (q (q (q (w 0x13c614a865089db 0xf2e1e5872716c9 0x69400780ff0629 0x27744d08d60862b) (w 0x102e073840a8c97 0x33c01880510f4d 0x1bd433f82fc8e4b 0x11841b147278d1a)) (q (w 0x4ac09387a686c7 0x6260c4845c8f17 0x22da3ccc1171a49 0x1ea626484c70886) (w 0x1ec634883ed1139 0xbbc1bd84f10bf5 0xafc348853305ce 0xb9c1798716900b))) (q (q (w 0xa541824717857e 0x3c634881fb01e2 0xc1423d832d1009 0xafc2e6869110ee) (w 0x12dc33e823f0036 0xa5606c80d30976 0xafc19682ef05cd 0xd3c16f845485df)) (q (w 0x8fc2e68533154a 0x36425d84b70cfa 0xbbc14a85fa85bf 0x173434880d305be) (w 0x1a1c4d8809a852b 0x1a442e682bf052a 0xb7e11f82450036 0x33c55282e108a9))))))))) (q (q (q (q (q (q (q (q (w 0xcc419a82df0e2e 0xa5434383370d4e 0xafc2e68691047e 0x9b407c82ea852b) (w 0x7ec12681db0bae 0xa5400d82bf0b9a 0x1a1c37384f085bf 0xafc06780d3060a)) (q (w 0xb7c2fd887708f6 0xbaa067c6910b9a 0x34e0ed85d704da 0x9b617486a50039) (w 0x27e45d084e91141 0x32dc44f42e190ba 0xfec2de82e11126 0x14bc51e832107f2))) (q (q (w 0x1c041488b9b0856 0x4c406c868704da 0x2a840788307022a 0x33c069824d0ede) (w 0x17ec1eb847b0c6e 0x6c14a82df10ee 0xafc2e68691002a 0xfcc07886508037)) (q (w 0x7f443b85fb00ba 0x33e2e682bf0d22 0x33c3d3806f0f65 0x33e2e68ad90036) (w 0x7f406ccad9076d 0x1a442fd85f9037e 0x178a0dfc01b0b9a 0x19241bd80db083e)))) (q (q (q (w 0x17cc06789af0d46 0x33e0df82bf0b9a 0xc842eb87b116bd 0x1a1c25f842b0c6a) (w 0xafc2e686911362 0xed206dc0cf0036 0x34c2ec803d0f62 0x6c15f85cd03b6)) (q (w 0x7f449e887684db 0x8f20dfc1bf0b9a 0x1a440df83b7085e 0x9b406d801b0b9a) (w 0x175c1e9863481b7 0x173406d81df0bb2 0x362067c26d019e 0x7ec078887700ba))) (q (q (w 0x6c15f85cd019e 0x27ec1da40cf8022 0xedc0ef80d98bb2 0x17342fd85f903fa) (w 0x1a4406780110036 0x3640ef801e81b7 0x34c26885d881b3 0x1b9c1bd868703b6)) (q (w 0x1740788305127a 0x173406c81fd10ee 0x33c008801b057e 0x2272067c0db0d22) (w 0x18d2069c69107ea 0xf4c17585d7069e 0x17341da803d16be 0x17640ef802c81b3))))) (q (q (q (q (w 0x7ec136824d01b2 0xafc34885fd1276 0x173406780d30036 0xb200dc0cf07d2) (w 0x1594369402d8a52 0xca40ed8af4819f 0x111c54f40d98ee6 0x7a06dc2bf13b2)) (q (w 0x1fa2078c0f90216 0x20c20dfc7e700de 0xc120edc82f00de 0x6a136c6010dd2) (w 0xc3c21b401b8c1a 0x17343488bd8852b 0xa4216fc01f03fa 0x24d2148c93d048a))) (q (q (w 0x10ba170c4a90a7a 0xc92177c0f7020e 0x106a198c54d0ab2 0xbec1128335858a) (w 0x24a4188808b193a 0x144438743118c22 0xc460fa8310866f 0x77c17382c3003d)) (q (w 0xc3467142c385da 0xbb62b1842c85cf 0xd3e46182831741 0x2b921dac6050b9d) (w 0x183c53043f38df2 0xebe09783ae87f3 0x1cfa1fdc3750d8d 0x6843e9441b847e)))) (q (q (q (w 0x10b62868910883f 0x1e7a21bc6a911d1 0x120423e44558a0e 0x7be25c81ee88fb) (w 0x1eba06cc37501b1 0x4ac01d44818c2e 0x128e24d84a28077 0x6ea06dc44501b5)) (q (w 0x2ef414441bb887e 0x111607d89208513 0x30c05d828b0149 0xf456a8414897f) (w 0x4540ae80070c06 0x21cc28981af02b6 0x144c008860302b6 0x20ea01ec007035e))) (q (q (w 0x3cc0ab44d18c16 0x20c03b801f024e 0xc3c0d78513007a 0x13c630288b0807b) (w 0x126c6b38ad50825 0x27141e0898b0eee 0x180c0378021010a 0xeb61d683bd000e)) (q (w 0x110c0a18863196d 0x14be4a884a7098e 0x14ba299c3270e9d 0xeb408980c5023a) (w 0x254425384c70886 0xf440884c101be 0x1c4878530818b 0xc5c000821a8227)))))) (q (q (q (q (q (w 0x44c65b88c508d2 0x1fcc298853d0bbe 0x131c22180c50fde 0x1bc00381d512a2) (w 0xf406f8011094e 0x11a418b40c5861a 0x32dc29788c50006 0x32d210dc11d0227)) (q (w 0x2be43d883b701ae 0x173465f827903ea 0x2c1458342798022 0x1d7430289c904f2) (w 0xc5a1d6c30d0c06 0xaec23485211a62 0x32dc29788c50006 0x13242638443023a))) (q (q (w 0x14be0038b07094e 0x1ec41db80d714f5 0x32fc49881f504f2 0x35e18680110b9a) (w 0x180c06b852f0a61 0xf440880c5075a 0x1bc4e4800700de 0x14f410d40c5818a)) (q (w 0x3ac4a884c70886 0x134456d801b0146 0xf406282e3076a 0xf600384a700de) (w 0x31601e851b000d 0xfb455540d7982a 0x254400f83bd082a 0x35c06f80f301fe)))) (q (q (q (w 0x144c01e80070c06 0x35e0d280c50116 0x1f820d2c06f10c9 0x110c29e88610436) (w 0x86e2538951098e 0x69410d80eb0fc1 0x32da01ec03d01ae 0x44a0d2c0c50f7e)) (q (w 0x254426385210886 0x23140d28b071a7a 0xf406284a7000e 0x6c3ef4113823a) (w 0xf406b80070a62 0xbac1de8c6881af 0xcf415b88ad0e92 0x2c6c698860503ae))) (q (q (w 0xf406b8113109a 0x129c0378007018a 0xcac0b08378807b 0xdec5d840c58d5a) (w 0x44e1298d6081af 0x1e5c1c885471355 0xee41b041618e9a 0x146435e41a5876e)) (q (w 0x193c399421b8d32 0xbf2122c23f048a 0x216a171c3070ee6 0x16b21b0c859007a) (w 0x17621bccba10caa 0x241a1d6c60d079a 0x144e34785cd0c1a 0x146603580e90285))))) (q (q (q (q (w 0x226403780451119 0x6de22a81b68a37 0x217a290c5631889 0x59c0db852106ba) (w 0x217a0dbc51b0ac6 0x146c28381b70dfa 0x11a6234861e836f 0x118e23284631741)) (q (w 0x321a290cc6f0bb1 0x66c4ff452f8266 0x1d9421245478922 0x20ec022882e8b9f) (w 0x9f414185ee8bc7 0x114c17883728507 0x280a178c59709fa 0x260c16a43738aba))) (q (q (w 0x70e25a81c28bdf 0x26a22f9c50b1729 0x9c29f870b1a4e 0x131c08c811f00c6) (w 0x25441de8141028e 0x180c2538881116a 0x137c26081370a2a 0x46601e88a9000e)) (q (w 0x1342308539169d 0x31e42d988c50b5e 0x129c44088b509c6 0x47e074803d1152) (w 0x359c21989770289 0x15dc2b88bc9094e 0x46407480e3023e 0x22a42538881116a)))) (q (q (q (w 0xf44548199007a 0x7d42b6827881c7 0x180c27884d11982 0x1eaa08cc0e3000e) (w 0x13c208fc10501ea 0x74c30188211252 0x9e404e875a84f3 0xf445488210af6)) (q (w 0x46407187f3000e 0x85a04ec00709a2 0x20c65040e3878a 0xe5c53982b48233) (w 0xddc1d383a304c2 0xa6c1e482c0842f 0x2dd408c42798b9a 0x4dc677810902b2))) (q (q (w 0x46449380b68233 0x3d44e840b78a22 0x323208cc2bf020a 0x257a15ac12d0a16) (w 0xad444f42c1857e 0x33bc05b8893013a 0x1a4c28e4397826e 0xe5c08f8cef025e)) (q (w 0x224c04e889f026e 0x1abc432411f816e 0x224c04e889f025e 0x2aa205bc11f016e) (w 0x47e28481290976 0x2de05b81a310c9 0x13b21adc35b17f9 0x240c0a34397979a))))))) (q (q (q (q (q (q (w 0x2b7421c44338282 0x129e2bc834e8873 0x1bba268c56f188d 0x152433044ed8922) (w 0xad44ad45158b5a 0x1f7c28ec37f0a16 0x17ea29fc1950332 0x18342e6829b15ae)) (q (w 0x15b60d6896c8a93 0x14dc2a089a31089 0x18f40f285ea8c03 0xfbc21680ee8c2f) (w 0x1bc433e85970b32 0x1a3437d84370dda 0xf4426e461f86ee 0xfac043893287a3))) (q (q (w 0x63c0248cdc87d7 0x1e14397877b02be 0x23445ad8995084a 0xdac08e85790d9a) (w 0x213442086970bbe 0x2bc42885430a76 0x15e434b86df026e 0x16bc09b80af10a2)) (q (w 0x12642981990af2 0x109c216803f1861 0xa6c1e4860d0642 0x1eea01fc50d0b9a) (w 0x70c3d88291141a 0x173469b83f9197e 0x211401f86110d22 0x2bc0248849007a)))) (q (q (q (w 0x1e6c4234049826e 0x61c6a1418f8092 0x30445998ba10b0e 0x209c420884d0d2e) (w 0x117c29288450146 0x18dc0fd86510a0a 0x214c0248847031e 0x2acc02488470a26)) (q (w 0x167a024c049108e 0x63e28384a3147e 0xb1c2b78a6905fd 0xec53787bb173e) (w 0x1ff441f8945061e 0x142409788530d22 0x214442480490fbe 0x7f43dd442d836a))) (q (q (w 0x3dc0a487ba8947 0xc3c2878a51149e 0xc3c6ae80490fbe 0xf4422883f128a) (w 0x1243ef842d108e 0xda45f8442d9092 0x214c1f788c305ba 0x6d442880490fbe)) (q (w 0x80442980a30b02 0x1eea2cfc83f085a 0x283417d81fd066e 0x1a444618a1306d2) (w 0x214c21688470af2 0x1f7c1ca88e310a2 0xc3c2cf85cd0092 0x232308c0490fbe))))) (q (q (q (q (w 0x139425284db0a6e 0x211c1ea8579109a 0x41c1ca88e310a2 0x10b4308811514a2) (w 0x1243ef859f10a6 0x29a43914395907e 0x285436e442d8af2 0x211c09782fb06d2)) (q (w 0x1f7c3948697085a 0xe5441381f50092 0x4bc0e6442d90a6 0x1ca4216885111c6) (w 0x209c0fa80490fbe 0x332c0ac442d872a 0xa241fa87bb0102 0x1ca4348812f0fee))) (q (q (w 0xe5441381f512ae 0x1f7c21688490906 0x1ca40e642898092 0x209c0fa80490fbe) (w 0xfe452841cd872a 0x209c14483ef039a 0x73602487df072a 0x180c49481d914a1)) (q (w 0x1ff402487df039a 0x209c1888395104e 0x1ff402487df072a 0x286413184048093) (w 0x183c0cf81d3043e 0x1243fe81f5197e 0x67c186883e833f 0x12945e286f4833f)))) (q (q (q (w 0x234442441cd8cfa 0x238c13c803f07ae 0xfe42387df07de 0xfa144c6fb086d) (w 0x67c051860d033e 0x9344d8899e807f 0x175422c83208623 0xfbc28883c9046a)) (q (w 0x67c30688e30146 0x14fa01fc03f0b9a 0x121447785b505e6 0x1fc071841301de) (w 0x144c3ef8d4b0f8a 0x1242e683e5079a 0x34306818f1092 0x142c12b40a387d2))) (q (q (w 0x28c30685cd07d2 0xf340c788490a82 0x6d41f488510c1a 0x1bd2051c845001a) (w 0x28a0c7c4ff0bee 0x128a051c03f01a2 0x12467987a1058e 0x34601f80a30b22)) (q (w 0x165c424854109a1 0x13fc25d82de833f 0x3443ef819f07d2 0x1a4441f81b510a2) (w 0xfc05185910092 0x28e29288448093 0x2a5201fc03f0092 0x14dc503404981fe)))))) (q (q (q (q (q (w 0x67e08e84e881a3 0x1f7a0dac0230e41 0xf241f7423599a6 0x137c01f884b0c12) (w 0x16b422086b884af 0xdfc0f542df8a86 0x6540cd830f11d6 0x20fc68185af0fbe)) (q (w 0x2ecc3ef41eb8af6 0x129426d882d01be 0x14dc12b84df07de 0x212c304800703d6) (w 0x180411a42f3807e 0x15ec12b81eb05e6 0x1c26f88e310a2 0x8d601f884b0c12))) (q (q (w 0x95e26f860507dd 0x234408e86cd0369 0x13e20dac57b0332 0x14ec0da87df0346) (w 0x95c26081eb0a86 0x213411a8827061a 0x214441f803f1096 0x13b20f5c4df11c6)) (q (w 0x95e28282358a82 0x7ac4238525108a 0xac3f286c085e7 0x2c7c19e89d5053e) (w 0x1f142d1830d0562 0x21142a086b105e6 0x15fc0f588470a4a 0x1e12015c83f0aea)))) (q (q (q (w 0x1f7c0fb819904ca 0xe5a0fbc841109a 0x1e8427f84d90cfe 0x1a4c0978bf119e6) (w 0x214c01581f706ee 0x15bc2bf85750b02 0x7ac4238525108a 0xc3c28e402b907e)) (q (w 0xbcc2d781990fbe 0x211c29288450a82 0x1414015883f03d6 0xac0d387c48057) (w 0x14944228257107e 0x1682015c1eb108e 0x25405f41eb97e2 0x21467441f7893a))) (q (q (w 0xa7e609884684af 0x1bec0ea82a9042d 0xfbc283858485e7 0xac42484c10356) (w 0xdfe41f803f160e 0x3bc2d4849b1199 0x143437d807d0b32 0x12cc178874080fb)) (q (w 0x143403e820f108e 0x1bec21b837f108a 0x209c01588490d1a 0xa7a178c83f061a) (w 0x270c18787df0a4a 0x20fc01f82f110a6 0x61c2c78d42853f 0xa7c422837f8b0e))))) (q (q (q (q (w 0x270c6bc8c651666 0x1f7c17888530d2e 0x2134186830f104e 0x24428884b1082) (w 0x2c1c41f802b1092 0x1e3c429429f807e 0x141c10081ab0b0a 0xfc58384c107de)) (q (w 0xbc641f802b1092 0xe4447381130cbd 0x161c2c7836b06da 0x1a5c4e18c651666) (w 0x21444258841109a 0xfc583883f0012 0x214a089c02b1092 0x1ff408981d583aa))) (q (q (w 0x20fc0158849053e 0x752089c2f1104e 0xbc441381131af2 0x24428884b0ffa) (w 0x212401f829f107e 0x28e05181138056 0x25146ae8a511871 0x2114015838283ab)) (q (w 0x75441f42f18226 0x211414f802b1092 0x19c442941d58226 0xb9c327861f0707) (w 0x211c01f8b07107e 0x16a417886850146 0x44c422802b1092 0x1f4325885285cf)))) (q (q (q (w 0x189c319820f0ee6 0x212c3fe88270312 0xfc41f800910a2 0x1a040518847053e) (w 0x12d407783c30936 0xac42485a905e2 0xb9a077c113108a 0x16a417880ef0cee)) (q (w 0x44c422802b1092 0x1f426b85be81df 0x24428803f1096 0x44c422850d107e) (w 0x212407784950862 0x1bec42941898056 0x13942b7858d0b7a 0x143417884a5023a))) (q (q (w 0x3bc24a8113108a 0xac42480a3108e 0x1c6c68442e7907e 0xb4434a86ab0d7a) (w 0x179c42942f186ee 0x1ff42dc85bb05e2 0x212c0518847053e 0x21240048851007e)) (q (w 0xb9c29b883f0056 0xe0a0eac1d50fbe 0xac42481d500fa 0x44c422803f107e) (w 0x3bc21880a3108e 0x83c2ae8188807f 0x28c423803f104e 0xac4248113108a)))))))) (q (q (q (q (q (q (w 0x183413c402b907e 0x1f621885f0807f 0x1974330825502c9 0x3be30680348147) (w 0xaa089c3290055 0x110c4e0416586ae 0x164c2cc8b728313 0x83e29b870683ab)) (q (w 0x95633b830b01b5 0xaa13cc3cb0829 0x149c00f429f8036 0xbc64708a2c85cf) (w 0x224a194c55907a1 0x1f21abc89f013a 0x3ec00f43838b36 0x66400b40fb821a))) (q (q (w 0x43619f8b28802f 0x31f21cac4a51a71 0x7a1cbc68b0b36 0x201c5bb83c3858e) (w 0x4bc2598b65066e 0x6d44f843378a16 0x16cc63c8461008e 0x5142bd8c0f11a2)) (q (w 0x21ea1e8c1990046 0x15045c582650afe 0x201a132c19901d6 0x7c16387870976) (w 0x142c15a85ed14de 0xed400343ef825e 0xfe6183802a87eb 0x7a202c2bb157d)))) (q (q (q (w 0x2252216c1330262 0x1fa2220c7f51aa6 0x1f2a230c7e7007a 0xf408e882f0de6) (w 0x128e07589b88907 0x1346450803d1129 0x32ba26bc62710dd 0xb5227ccb73007a)) (q (w 0x141c0988a3f00ae 0x13f400c45058d26 0x1a4c283813303de 0x226401e888c83df) (w 0x20c437987cc8a3b 0x16041bc44838906 0x5c21bcc5411356 0x14961ac84d389a6))) (q (q (w 0xb6a293cb7b0055 0x14fe1a08d6104b2 0x16161b5836d11cd 0x1fca2c8cb7b06ad) (w 0xb5427f40b7816e 0x10be018842e8b3f 0x225a2d4cc790a95 0x242c26345b99272)) (q (w 0x16f60758cf88b77 0xbca2f6c49f0b8d 0x10b417342f38356 0x7c0fe895485cf) (w 0xddc1ad42e785ce 0x49c03d801e86b7 0x17c60ab815d17ba 0x17de2b085510025))))) (q (q (q (q (w 0x18060378cf90139 0x105a22dc57108b5 0x105e20a85ff089a 0x852226c6471851) (w 0x2a145534215896a 0x17dc49683b68ae3 0x17fe54380348bef 0x126c24a871f13d9)) (q (w 0x187e0098c248c23 0x16e028805b082d 0x1544206c0190819 0x103220bc561125a) (w 0x6a42f6440d803a 0x297c2a7840c8bdb 0x153c3b681a90bda 0x2164037885a8a9f))) (q (q (w 0x191c2ce89808c97 0x6600c861e8ca3 0x103230fc63f0721 0x10322abc5570ad6) (w 0x10322a9c5530aca 0x170424f85658b26 0x1aea2b5c1b10b8e 0x1e7232ac3410e6a)) (q (w 0x10fe32f8663087e 0x1f22f6c5610bd9 0xd54015407d8d16 0x1a6629b8c328ce3) (w 0x2812352c57b1065 0x140c22246a7910e 0x40c67e44458ace 0x20c402281da8d5b)))) (q (q (q (w 0xc9431786988d8f 0x6e436386f90b36 0x40c2f8469987e6 0x17c63ee89010a22) (w 0xf46366811d07a1 0x306c3e181a70be2 0x292c20445f1906e 0x68c69681031346)) (q (w 0xf42204c7dd1202 0x15044178409106e 0x15ec29b86991076 0x11141cb82d48813) (w 0x280c3d28131147e 0x1116259850316ee 0x150441784091062 0x1fe429b86991076))) (q (q (w 0x11163fc84448813 0x2fc43ee80eb1a71 0x1abc0158377094a 0x1b1e13287dc8d33) (w 0x20dc34c8b770a16 0x1b1a34cc6af0056 0x1a643d282c719e6 0x20bc41b86af0056)) (q (w 0x4c43d24699888a 0xb0a34cc6990266 0xac1aa8bf3060e 0xd5641b8264860f) (w 0x68c097850b14dd 0xd54363c7dd1202 0x20bc34c800d060e 0xe741834445888a)))))) (q (q (q (q (w 0xad45f343078056 0x1b1c0d1812f19e6 0xc1a15ac7dd1202 0x235c192435586aa) (w 0x12cc28185670aaa 0x111415a8355105e 0x166c2c18324856b 0x1be435183f30372)) (q (w 0xaa15ac2b51076 0x2fdc0ed435595a6 0x2b2c1638bba888b 0x54e0d18cf302a6) (w 0x16f43ee89010ba6 0x20c430080df060e 0xc1e15a84451076 0x66c3e1807b199d))) (q (q (w 0x54c525857b0b5e 0x1f7448081a30206 0x20bc15a88310812 0xad44188d03060e) (w 0xc920a9c83d0812 0x1bec21b8c730936 0x54c419883d06ee 0xf4286882e856b)) (q (w 0x165c20b8831119a 0x20cc0d5883d0b32 0x1b0c418430782a6 0x20bc20b803d08f6) (w 0xc1c3788d350b86 0x20f437d8377056a 0x54e0a988330356 0xad62598331140d)))) (q (q (q (w 0x5f423182e111cd 0x16b416f825b06da 0x26ac46186bd0b5e 0x160458985410d2e) (w 0x17c419b883082fb 0x4dc0a985811202 0xfa41e5801685c3 0x5e34984b30ff2)) (q (w 0x54c00b816d1069 0x20c450583d0802f 0x1b5c41b801702db 0x54c17087dd0d2e) (w 0x5c281816c802f 0x1b5c41b82e10fba 0x3444d5401782a6 0x2c4c2728391094a))) (w 0x4744cb86410c7e 0x20cc4158c130b1a 0x68c153002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,6980034645),(4,16980385985),(5,1805979735667294212),(8,163),(9,119860593524869),(11,7859182262495717629992),(12,981900731069595794),(13,1892533),(14,119860593524883),(15,9798992004),(17,17593863946245),(20,139649050722388),(21,1474612),(22,968375086095581316),(26,1044953874766020741),(27,121504424476732),(28,876630),(29,7969961819876021706887),(30,15100207189),(31,9298199461774813986984),(34,16980287575),(36,7969714099905612619909),(43,9076811514592278274198),(44,13825794191),(45,70126220915314025257164935),(47,9076694405056497369223),(48,14647097636781151133702),(55,16979255381),(56,19948751844240868136501252),(62,9445881510103007060183),(70,4686036002956072681524),(77,76775866388575340004229286),(78,138546787311701),(79,432884034724107832799812641031524328800262),(81,272378849014286535341637959696),(84,8338919220998489505940),(86,414377898989232148),(87,1139537711398584407),(90,76170886807767536089759877),(91,138550612819992),(92,477901076192234601914083410056),(94,123709353918617),(98,986394433817002146),(99,8456593494),(100,797194311400996900),(101,37480537763218633274179632),(103,9335178530960543686844),(104,64382421094364918153805849),(105,1044962122311327879),(106,846764701010518156),(107,77078097640791171919036578),(108,106115691356322),(109,9076662876560772219028),(110,118207835963539),(113,1044947826780545160),(119,1040450275138650245),(120,12147925126),(125,14295408774),(134,68725651234869),(136,391835709247488007),(137,869298643609600052),(140,74356280539202878757347477),(143,1148541614467260563),(154,7969961797884849471620),(157,972894631594500229),(164,1013411081966788743),(166,42540468498610616175906491167111872696),(169,106114147401768),(176,172884213733444008428458626167940841947182),(178,139101174472756),(179,9445872500154771898583),(185,8117549265121833009292),(190,4686036002956273950786),(192,98967322140813),(196,68727664648261),(197,69827377872919),(198,534845713757813220527819489320),(199,42374213577181429352227435052864430230),(207,51682885550105),(210,65289927088808932613865604),(217,548888),(218,32040334685965505014628377),(219,139103657795686),(220,140204712902849),(221,307041169708493863709477290050),(222,14942245541958624911366),(223,1139528367697231896),(224,1013431976244936864),(225,15101288661),(229,88253540411941717050294276),(230,77078097870489597529219142),(231,8301755493232384573575),(234,9408852910117939150934),(237,1139528367697362984),(240,810742502202318980),(244,1324083581899038726),(245,999917327729803417),(247,123709488201863),(248,9076798001593164652711),(251,923334691372802190),(252,69822255232231323395088406),(255,1035923583082487942),(257,131407076188334),(259,382835107532316694),(261,609136323133165828765366542398),(263,121504558489625),(266,120411020501140),(267,633902378211782513517766377616),(268,126455716831369),(269,68725852823612),(272,1107989974488498326),(277,972894630654484501),(278,1148557006153711769),(282,68725986992145),(284,4575269945379467411500),(286,76775866388575340004491462),(288,609133602681357481412095959123),(289,1135034664614502596),(290,77078245408419438575181986),(291,12953493652),(293,7969822193993922060423),(294,102266259734690),(296,29140346839060),(298,7785390789749957116052),(299,1044936280432255109),(302,141304223744096),(306,4612163453319907811353),(310,5172623585254309380679531505172630),(315,9445881505704490549398),(316,574474001664461023261721116808),(319,124257968168997),(320,57179973738535),(321,468430990793498671),(322,8560226107788530851973),(323,84122639843412),(324,140202833830081),(327,123706870472837),(328,9372081034555299676359),(330,9408708775685859311769),(331,16040190086),(333,15503892644),(335,1892404),(340,9445602261633315635345),(342,1013431976379072665),(345,864788446912544809),(346,8302003224200997044264),(350,8523265057948509159574),(352,968375087102476438),(353,846777897163325574),(356,8707908162161353302184),(359,139100905914530),(360,1153061709118423233),(362,981902929958592674),(366,127008023134361),(367,563017030140936269),(369,74356059164761546764370082),(371,69823436044559762387517572),(372,139103792021709),(374,9408979023552627589282),(375,7859245309593845407878),(376,572014334193680454),(377,9408947486808216109218),(378,139654017507534),(380,118211795411091),(381,104465954029718),(385,1107989974287294614),(392,77077544414123639885365410),(393,139104060399804),(394,123708816695429),(395,3911115110478942609412),(397,1148541614467727558),(400,1135034664614461636),(401,797212457570738214),(402,981897982156013608),(403,69827176153135),(404,8302007727800557142149),(405,106115557081250),(407,51682885394454),(410,105015374389413),(412,68727664451629),(413,81920126033942),(417,139653480300713),(419,9298176938828740526244),(420,22541666254865),(421,6912925781),(422,7231862348606625349765),(423,69827377741871),(424,1153061709319610556),(426,846777896961876020),(427,138552828133500),(429,9445881522745444335789),(432,123709421158592),(433,468430991934496847),(441,123709555384453),(444,69827377766485),(445,140200551743650),(447,2576128491667215149109412842774553),(448,436895896656093206),(449,9445881518899636953303),(450,172881721430971722681351005769601640841248),(451,7969822190145161552008),(453,572025879132758064),(456,37782953658532082238308398),(457,7969961819876021706900),(458,950328247362166804),(459,1148538315999994006),(461,144128933447737351),(462,140200686035079),(464,633902377437149884405962490016),(468,71939609662750368669941926),(469,7896021699202881994838),(470,127008760955013),(471,84122774044758),(473,16913375373),(474,15436415081),(475,896305396087570564),(476,950348591616016516),(477,7895967656007152246870),(479,77380661434359820144066734),(480,178125984538628),(481,12013584516),(483,8302007723402040770693),(485,1040449725718372514),(487,119861063303365),(488,4612163453320512069657),(495,1468220762757849094),(496,1468229558850871302),(498,1148545463832297679),(501,65289927255447067098792081),(503,118209849327769),(504,8302007728900203028615),(505,140204712779969),(506,126455112196181),(507,828732157404700759),(508,12953526324),(509,106114617516182),(510,2535556242401123408411066957504534),(514,549493036447866899),(517,14499438108649850052614),(518,14631420108),(523,15101305038),(524,21104030009140724628202379155176013868),(525,7121222419309793493125),(526,1139516821281816738),(527,990895282383364229),(530,15053020595190753755202),(532,923326993851793540),(534,14429642884),(535,7637681711578803675270),(537,123615875086324776118198292),(538,123709689569486),(539,1153061707440677057),(540,1010196854899879903752865988640),(543,2190757759855823119718147621781548),(544,76774611649632621593542664),(547,9408668237791386419350),(548,269902968640626434002379194434),(549,77378373745326614956474513),(550,9445881510652964102334),(553,1108009217821393103),(554,1153045214430683343),(557,53332421566486),(560,1013427578130858008),(563,436900846203305999),(564,69827377619015),(565,463922444504342535),(566,77078356178955873983930530),(567,869296994543485073),(574,9408807865323961368719),(576,4575283464424686731308),(577,68009973514641928408473622),(582,69825901346907),(588,68010121088617062100770900),(593,414377898519330841),(595,572025878663061551),(600,495452590436827177),(606,74357239909520589055500308),(607,62871743399174749788635270),(609,25692699171557777468342276),(610,950348592085876873),(614,105011884302423),(616,1144038014773264510),(617,6936813529216345849996),(619,127550664253477),(620,999917878962176153),(624,140204713033921),(627,809651172998585131979917328450),(629,262470492037476332790977060868),(630,6510313489),(632,138553901154409),(635,999917878962077846),(636,8302016735550037934284),(638,123709488226454),(642,1013428127349883027),(649,15503909030),(650,5172633493306766785719396249239600),(652,382828509992763397),(653,139103657705574),(654,1035951623716372582),(655,4564077015301645584507787325751447),(656,8560280159230396498068),(658,58337533764411984031400076),(659,14295769140),(660,118209849376915),(661,14765695123),(662,628947897159993720095716720790),(663,968378385436033159),(664,126454038601752),(665,122106193803569701688131628),(666,139102583783508),(671,572025875709927444),(675,6510272529),(676,74357719596927398881656873),(677,307041169708493863709275947074),(679,77379554463065166377648273),(681,139103053717710),(683,16980353230),(687,9408979006508989161634),(690,1148541615004565708),(693,633902377437140877206640664721),(694,7969862735735947444369),(696,74357498236005668710121607),(697,58337681387912967446872224),(705,140754468946125),(706,314468809833471633322033012780),(712,1135024766795030652),(719,609133602755144512689226924182),(720,122060220809369),(724,20605184110272963916698432820180697120),(732,139103255052384),(733,4685968442364458082324),(734,4612122915425703338009),(741,5704802357),(743,11695713173775615361090),(744,69827377815649),(752,184665178586136583),(753,756672912958324776),(755,69827377815639),(758,1153045214162165905),(759,557140121105163047491534602400),(761,1040453574142926998),(762,9408979015304142626978),(763,8302030241950000758918),(767,8560302679978654875781),(776,8302016733900568805522),(778,77380661294714143345311906),(779,468430992672415785),(783,314474553006017673191443873838),(784,572025877991931983),(785,123709487784071),(786,5839167529),(790,1639378441399271468),(794,138554371571884),(801,314470321470415540720478142508),(805,139102583947456),(806,139654017630382),(807,131407076245678),(808,77380661434359820211380431),(810,563017027187785773),(811,68726725271643),(813,14430150749),(824,12953559092),(825,69825498570814),(826,124807321944214),(845,4612240021110173220910),(848,1044958823038181538),(850,1008898681883779112),(851,7933059310784982597672),(854,14295908505),(855,140200686035094),(857,14765711573),(858,121510330744965),(863,1148541612990939289),(865,1148541614467629249),(869,9076811516241478590662),(870,51682885181459),(872,8523825199),(876,68725584339004),(882,25692108907273717746401286),(888,1153061708313116862),(889,22541666271249),(898,30830043577577798159613956),(899,69825498677273),(900,1769950938648330244),(901,1787965337157812228),(902,468396903785242641),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(908,8523409190731657134287),(911,123709689569415),(912,262474421489161483201370275844),(914,954846144130785364),(915,9408911456361728376998),(920,68010120926460533521105029),(921,9408965508355497230498),(923,1013431976714764433),(925,6788973833459308675159),(926,563000534983155748),(930,3350823),(931,1769972931565568044),(933,1783483730447679532),(935,1819512527466643500),(936,1842030525603495980),(937,9076874571033704071346),(939,14499618272979467206722),(940,2576175536713659911448000247382079),(941,9408614189647384486038),(942,140202833617065),(943,105562780213273),(944,8264952076524132671509),(948,1148545463832068271),(950,123709890871488),(951,140203303690415),(952,1144031959606591520),(953,106115691282594),(954,3318085),(958,3318087),(960,14942340130748496445506),(961,14295441555),(962,14610298737421724516418),(963,127008022667411),(964,1013430876867518624),(965,954847243776589908),(966,307042076292137574543114387500),(968,562979093835259945),(970,12617949353),(972,1787965337627713540),(974,33551491928950896100589612),(976,1148524018992881814),(977,21104029996757394931255398484958101548),(978,756685010740740136),(980,3136315798696392441860),(982,200665972908036),(984,127558852821127),(985,963850593599782998),(986,1035908187637710950),(987,684627416702812184),(988,1008886589873487968),(992,16980222097),(996,1010196854899879905402200621122),(1004,15053034108739421585474),(1009,1008890439170834528),(1010,4612176960270029594628),(1016,554003234286264358),(1019,7969961822626411495577),(1021,468430991464464431),(1023,37480722203628425615786028),(1024,127558852591782),(1025,1824030971037630470),(1028,9445881510650816430255),(1030,32989308690452),(1034,105563384938548),(1038,54429382639636),(1039,684616420914790424),(1046,120960574963865),(1052,68726724976693),(1057,122608030015634),(1063,3837242545447534395399),(1067,2150098844208105591415719610859524),(1077,2150098844208105591415721020260358),(1085,262471096758649569834780794900),(1089,117660629925973),(1091,7859069664260307075112),(1107,4685968447862754492454),(1111,105563317608481),(1115,342311506039324676),(1117,127008694296791),(1120,139103053660352),(1121,69827377741886),(1122,51682885672982),(1124,9076770979995400183955),(1127,10805780574),(1128,53332152991769),(1129,382838957635182617),(1130,106115020243097),(1131,1148536666665402575),(1132,1071984270166614182),(1133,69827176489022),(1135,16980090932),(1138,118211795656837),(1139,262470492037476332793191841836),(1143,1148538315932745878),(1144,1148557007965921461),(1145,119307280056404),(1146,60480052396080),(1147,119307280056406),(1148,15637938216),(1149,15973802055),(1150,129757540286633),(1151,12416393256),(1152,12415467544),(1154,1017919075747807272),(1158,391835709717291015),(1162,7121298999747529801873),(1164,3837386660635610390535),(1166,572016533283668015),(1167,102266125434927),(1169,9482765992150951502020),(1170,16980304085),(1171,12147957893),(1173,968383332164452484),(1175,1148522370933604502),(1180,139103254085719),(1182,139654017376430),(1183,238713322386694149),(1187,954851641957023828),(1188,963858841211764822),(1190,10805780576),(1191,123709890871459),(1193,69825498669118),(1194,116010826121366),(1196,382843355748802580),(1202,2190762711918322396612844864274448),(1203,118761551708308),(1204,7932820611758193541265),(1205,6493974569610265034885),(1208,7121289990348647751840),(1209,7969822190145161461893),(1212,1573027),(1213,109407917236306),(1214,743151116342337574),(1217,1013431976446238880),(1218,2150190453584585897409895756611588),(1219,572014334193680422),(1220,50583239294995),(1222,65894427099298018381332615),(1223,959382182504931349),(1224,101167217803412),(1225,572010484829143110),(1226,69825498578969),(1227,6107619353),(1229,869295895300423853),(1230,1157564757244911805),(1233,120960574849177),(1234,137997232881726),(1235,50583239565331),(1237,69827377856604),(1238,69827377725500),(1240,1148555905367113890),(1244,414377898519330836),(1245,70126184012817578937352326),(1246,436871705521209361),(1247,9445746394417000456352),(1253,67623992074260),(1254,563009333223923732),(1255,3136216737647807332357),(1256,74356280539201229489848452),(1257,68725651431484),(1259,382843355278901268),(1261,382835108740366361),(1262,69826236964912),(1263,1148557009039884481),(1264,885524789128048197636),(1265,108307600261140),(1268,8560329672983143260247),(1272,3763487110841554223108),(1275,8523620369),(1276,139652338819167),(1277,1044959372659425413),(1278,238708374114467845),(1281,120960776315013),(1282,14430150804),(1283,123709823819986),(1284,66498779337643682792120370),(1286,1126035161941188755),(1288,62870046267194771252543621),(1291,828761849185075333),(1293,67625669918740),(1295,68010194893611054185111712),(1296,8560262142083107954821),(1297,2535563671855448907461402672087084),(1298,495453140528291910),(1299,4058752127208035393543),(1302,69827176489054),(1303,140204712886465),(1305,631419546256333135840313393314),(1309,2535563669437339004807910449528836),(1311,118761685827731),(1312,123314344747336649321168962),(1313,1148555359034204353),(1315,495453140125351953),(1319,7969862722541807911060),(1322,4575269946479180365861),(1325,9445872500154570481824),(1329,972878685320454277),(1331,495453137709432877),(1333,1144052858179518559),(1334,123709823819797),(1335,7969822190145161576581),(1338,1040435979876712623),(1340,1148557006153965730),(1341,1148524020201046182),(1342,9076811516241478590614),(1345,69827377684542),(1350,262463237744567271133242507268),(1351,238718270792957957),(1352,633883637795520633611060773009),(1355,4685968447862754230310),(1356,9408852906269715513494),(1357,69825901322327),(1358,69826371108911),(1361,9445881522744840306863),(1364,9408852906269715611798),(1365,15436611689),(1367,105562780344361),(1368,1076464776895651990),(1369,15973802199),(1370,382835107800752147),(1374,684626311486185496),(1377,563017029335531597),(1378,851279296895164548),(1379,468396903651024913),(1382,138004548583588),(1387,752191854459879465),(1390,15053020599039849799746),(1391,53332488708128),(1393,68009936535594184767242373),(1395,50583642480660),(1396,1139531116745236676),(1397,53332421550148),(1400,53332421550112),(1401,46731391868947),(1405,7969930302377627287687),(1407,119860593524928),(1409,936845490254913669),(1414,69825968529475),(1415,1107991623957389462),(1416,53332488593440),(1417,8523595835),(1418,14647097636780345917465),(1419,7181500496),(1420,1148522370530853014),(1422,126458870440032),(1424,123315045840711638001000514),(1426,8389484636),(1429,9408965508355497582782),(1430,69827176046639),(1432,1148557009039663292),(1433,563017031013433421),(1434,12433582936723997425730),(1436,106115490029716),(1437,1108007568553975958),(1438,1135025313731870844),(1441,468430992672219143),(1442,382828510462550021),(1445,69822255232244519749271639),(1446,139101174407332),(1450,8523702366),(1451,69825297277007),(1456,220702222412103702),(1458,127008023158934),(1459,69827377766462),(1460,968380035508904086),(1462,116011228922022),(1463,69826370846779),(1464,9408979015305954599074),(1465,981902380337037398),(1467,118761685926023),(1471,69825901289497),(1472,8560329700476840444040),(1473,1144052852139499615),(1474,122408425186410819356295234),(1481,68726725247067),(1484,972890232742617221),(1486,122060287959175),(1488,69827377872990),(1489,122604070322279),(1491,468430992672694351),(1493,15089733919008555704326),(1494,53331683303456),(1497,53332152623124),(1498,119859250946199),(1505,572014334193565744),(1513,8117526762517664243845),(1517,69825901346878),(1519,1044943978355105801),(1522,53332488675408),(1524,15503892517),(1525,103912372674652),(1527,6789122479188201316485),(1528,968389931314954393),(1531,140204712829121),(1533,999917878961578119),(1535,7969952820925654245509),(1537,101167217918085),(1538,1144006670839177256),(1539,123709823819924),(1544,69827377872958),(1545,69826371051545),(1547,990910679573217413),(1549,6510329873),(1550,53332018831392),(1555,9445746397716004733073),(1558,972891882010124421),(1560,8560239617486827618436),(1565,9076667380160198443158),(1576,81917643235378),(1577,139102651064525),(1578,53332622385169),(1583,15101239444),(1585,69825297096763),(1586,69827377815614),(1589,120960574726297),(1591,1022438075987951764),(1596,53332622811168),(1601,1777731),(1602,5839020054),(1605,6510272579),(1608,8302007711854148894856),(1611,1108001519562064022),(1617,98410317651988),(1619,12148088980),(1622,59380607868999),(1625,139654017433777),(1630,88859885128367218314510342),(1633,563003285440069692),(1638,563017029805056045),(1643,6789122479188201341073),(1644,563000534513369133),(1645,16040902799),(1648,572017632124526614),(1656,1148541614467629209),(1657,1148524019798188182),(1659,572025879535558743),(1660,563003285574426644),(1664,4612176961917619044372),(1671,32038674249289998237229062),(1672,572017632325853246),(1673,1008926177124515936),(1677,122060287959187),(1678,262472305979671137239970709570),(1680,7969862734087149789317),(1681,572024230133956687),(1687,69824827506713),(1691,15973802153),(1692,563003285440184340),(1695,1139548160517701825),(1696,2150190453584401461496005454520324),(1697,2150158272886700134584117446836249),(1698,2150158270771006118243477641109550),(1701,53332488167441),(1705,382835107062530056),(1706,1044949476047913093),(1709,968378385838686361),(1710,8301994206005149507717),(1712,69827377856572),(1716,572010485164728400),(1720,68723436593188),(1722,382843355748802585),(1724,69827377815646),(1726,1010192321428087877940015546413),(1729,17114325164),(1730,1783483730447704105),(1731,572025879065780257),(1736,119688268305299409180672066),(1737,1148515773058433174),(1739,139103053545568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5246ae88870319 0x14343ee8901035e 0x1a4c22982b482db 0x5b406888310966) (w 0x20d200bc0171066 0x1f72068c15318ca 0x59c192416d8d4e 0x140c2ad86fd08aa)) (q (w 0x13042f1883118a6 0x20c20b3c0171076 0x130400b85e30d66 0x20cc3838152831b) (w 0x5b40c6853702ce 0x5c26085e31062 0x20c428184b316ee 0x5e26080170bc6))) (q (q (w 0x10b42cf84bb0f49 0x6740a341678ff2 0x1fc3ee87c301d6 0x20cc209850b00c6) (w 0x59c35083cd006a 0x10c4069801b0056 0xbd423f8475084e 0xfa43478ab30b9a)) (q (w 0x1b5c3fc8603076a 0x6e00b882f02a6 0x1fc3e18c0518a9 0x1f746aa81530dae) (w 0x59c41980350a16 0x10c4350847f08ea 0x8f42fc80d3084e 0x1a4c0a986d70ff2)))) (q (q (q (w 0x20c20b3c5cd07d2 0x2f4a0b6c82f000e 0x3ac43d418d8ace 0xad62bd83d0847b) (w 0xaa170c56f17b5 0x404015410f821e 0x143c08383288203 0x19045968660860f)) (q (w 0x22d4022888e8653 0x96612c89dc8663 0xaa19bc49f0931 0xb94015435f86be) (w 0xc0e181802a85cb 0xaa1a9c3530055 0xbac01541098212 0x42e085802a85d7))) (q (q (w 0xaa07cc0f90055 0x3f401540f581ea 0x416082802a81fb 0xaa184c3090055) (w 0xafc015430b8616 0x75e0eb802a857f 0x7820efc1df0055 0xb2c1b341e18596)) (q (w 0xf46357802a86cf 0xaa204ca170055 0x2da40154445961e 0x11565a6802a88a7) (w 0xaa231cb390055 0x31ac015449991e2 0x127e601802a8937 0xaa2adc2cb1861))))) (q (q (q (q (w 0x329c01545c391ca 0x178e4c8802a8ba7 0xaa2f8cd210055 0xb2c3b045f9924e) (w 0x1a6646a802a8c03 0xaa350c7950055 0xb2c1644247848e 0x2be16580ae8593)) (q (w 0x602353c2cb1589 0xe7401541818596 0x36606c802a873b 0xaa06dc0db0055) (w 0xb0c01540f181e2 0xb8e171802a8587 0xfa160c2c10055 0x464015403f8596))) (q (q (w 0x2de05b802a8233 0xaa165c3ab0055 0x95401543ab8b22 0xae4cd802a84ab) (w 0x1326264866f13b5 0xb2a013c027004a 0xb2e0ab815b00ee 0xebc3d980f3149d)) (q (w 0x16460d78a630292 0x1a821d6c5cd0759 0x161c2c246af97d6 0x273c16d45858b1e) (w 0xdb43a746c781da 0x1afc268889b063e 0xcfc29946df901e 0x134434b86c70dbe)))) (q (q (q (w 0x1fa409286bf0e26 0x241ab880f1136 0x644480010006 0x84a001c1851185) (w 0x20c414c81c90c16 0x1bec1bb875d074a 0x9c363833d0356 0xa092c88901da)) (q (w 0x49426880038306 0x241ab802713fa 0x6000888901da 0x46c08bc1171475) (w 0x226c37881d50876 0x14f459a412590da 0x4f4036823d0926 0x8440258116827b))) (q (q (w 0x21b444d85a3027a 0x18dc32f86610c52 0xddc37d8889024a 0x45e1e2845c8097) (w 0x121424487cd012a 0x49632f86610c4e 0x19ec313860d0591 0x18ec37686631132)) (q (w 0x105c092863708ca 0xa64025845f16e6 0x1a3437d843706ee 0xd5c3ae88310c16) (w 0x7ec44c404b8012 0x19b442b8b191686 0xcac16b8273056e 0x182c02583a5067a)))))) (q (q (q (q (q (w 0x6ac436880f1136 0x1bec0758001022a 0x22243ae883106ee 0x4963cc8d908097) (w 0x132c26384a90fc9 0x49607581251356 0x241ab863f0315 0x21b444d8124827b)) (q (w 0x400483571112 0x602584d1027a 0x1fa2025c0ff0699 0x8941d780631aa6) (w 0x7b408a861304ae 0x49644482a707f6 0x354a09ec8f70b21 0x1b940e380670002))) (q (q (w 0x3ac43682d705b6 0x1adc4b241839112 0x6220c2c53d0a8a 0x132c25588b70cce) (w 0x2ad4385418b898e 0x62c0c28d850412 0x354c28c806700da 0x60c19f83410002)) (q (w 0x21b444d85a30c16 0x2224075800906ae 0x22646c38d788307 0x14fc00083430282) (w 0xc343ae812509a2 0x222407581831062 0x4f2000c00906ae 0x168c00087e9061e)))) (q (q (q (w 0x17c41d782ca8003 0x3192092c3f911ee 0xa7c046889906fe 0x1abc4d588310c52) (w 0x2b5a046c86d1136 0xed417288310532 0xa7c350839f05f6 0xfe415f880f01b2)) (q (w 0x4f600081ab0ce2 0x1f640f2862b0ea1 0xc7404689dd1af2 0x11bc268838b041a) (w 0x120c37d8299038a 0xe8c1cf82e51062 0x226430286710d42 0x4f408a80d9053e))) (q (q (w 0xafc1fc81250fd2 0x203c44d85a30002 0x241ab888910da 0x159c20640018356) (w 0x39c547408d8aaa 0xddc37d83a0824b 0x92c177413d8b32 0x60e1878a4f05f6)) (q (w 0x40c18d5d075d 0x225a0c1c30f101e 0x40c10a4185892a 0x226c0b0843b16e6) (w 0x225c28784c110da 0x3472081c6410c7e 0xcfc41c86bd0c52 0x15bc2df81850206))))) (q (q (q (q (w 0x13044a4886d1136 0xa7c2ae863f0a1e 0x434b86391132 0x58644b8009113e) (w 0xda40c1836b0205 0x143c4a481611186 0x225c0008009113e 0x13541d78c968207)) (q (w 0x60c20683cf060e 0x145c2c388c306d2 0x2524187855d0206 0x2444f80010a1e) (w 0x225c31c88990d22 0xc7c5968d448207 0x3584691865f0cae 0x1a5c5998ba11822))) (q (q (w 0x2e84599875882c3 0x226c34b81031822 0x1304004889f10da 0x85a081c8970002) (w 0xc1c2b583af0eb6 0x10dc130840d0ab2 0x1bec09e83a3074e 0x143c187868d06ee)) (q (w 0x41878d5c8307 0x182c0814185912e 0x56c07b83bb1062 0x22840c283af149e) (w 0x203c000850f0306 0x40e4a4830f112e 0x2e020c1c4950869 0x22ec03e41858a0e)))) (q (q (q (w 0x1f62cb85c50306 0x1bd20c5c579130d 0x13dc32383a905ee 0xfa434784f50cfa) (w 0x12cc28188d683ab 0x85e1858302842b 0x1a0408386a70bb5 0x1eda083c4d509ba)) (q (w 0x13f20d2c979034a 0x15642a6801d05f2 0x2fec217401d8d66 0x12cc1e489670822) (w 0x10340c182d50b2a 0x15642a685070022 0x1e1200ec01d0d66 0x39c09c870b18f2))) (q (q (w 0x276037809c8273 0x10343808d970f11 0x1f1c5cc81a90a9e 0x4bc21687e10de6) (w 0x45441485a31176 0x1214077423d8dae 0x4bc21687e1132a 0x2aca077c23d10ba)) (q (w 0x165c2ca823d85ea 0x3bc10089048497 0x141c27a84f70d02 0x1a3c2ef84df07d2) (w 0x1d7c0a240ef8496 0x10b41e38b9900c6 0x75454c8aff022a 0x92c1f485071176))))))) (q (q (q (q (q (q (w 0x952077c0ef10ce 0x14920eac4d9025e 0x1be41ad424b847e 0x142c096815484ab) (w 0x3cc214412d80ee 0x444b425781fe 0x118a130c4c10a82 0x216c338885b0212)) (q (w 0xb2615f86988213 0x9bc02042cb90b6 0x2172020c1dd0bb6 0x2f642d8993017a) (w 0x22840148045068d 0xf5c25284c1017a 0x1a040208733084e 0xf9c23c82ef076e))) (q (q (w 0x13141e4841108f6 0x144433e84b30f06 0x68c0ae40bd8022 0xbbc05e815d861e) (w 0x1314288841107ce 0x2f61e487830022 0x12d405e85670031 0x19a435d40bd8f06)) (q (w 0xf2405e89a284df 0x1c0c1c7824a817b 0x4a125c6eb0dea 0x14440ae401388e2) (w 0x18e4375802882bb 0x217c3818aaf11ea 0x576260815d11f2 0x227c3ea85471151)))) (q (q (q (w 0x18d40ae85da85cb 0x131433e86770082 0x4430884cf090a 0xc84239849708ea) (w 0x11c401f83c90d02 0x1e0c25a844f0032 0x7146b84041817a 0x18f42ba85db11ce)) (q (w 0x16c4313862b0c52 0xa8c0cd86630cc2 0x6cc2a388311132 0x1f320aecb25026e) (w 0x7820aec15d17ca 0x176c01481810496 0x198c33086270c72 0x20cc45187cf0546))) (q (q (w 0x180c02082e502ba 0x11c42398321007e 0x6422f8475092e 0x130429b84cf089e) (w 0x1a0433e86770792 0x2f430884850966 0xfe3c184b50022 0x268a020c29d0ff5)) (q (w 0x6201fc3c9007e 0x23f420a845108e2 0x1a0428883c90c26 0x1e0c00884c5096a) (w 0xba4009415d817a 0x4e34084150ab6 0x154c2288107019d 0x33e25a867d0032))))) (q (q (q (q (w 0x19f42b481070da5 0x1f341518662820f 0x41c31380451062 0x4c30180cf092e) (w 0x12cc28883c9007e 0x4405e8485098a 0x4e0ae8783096a 0x228c4558aaf1785)) (q (w 0x35a4433403f9066 0x14dc2428699007e 0x1a64381403f8212 0xfc3758109008a) (w 0x11cc20a86030c1a 0x6423a849708e2 0x574009849b089e 0x12cc26280bd0c22))) (q (q (w 0x19dc33e8685096a 0x14443c183c90022 0x156438f898c8027 0x1dc41683c90386) (w 0x4c09d8783003e 0x125c57d40198a22 0x4e00986ac807f 0xc1205ec19b0f79)) (q (w 0x146209805300a2 0x146028805d00bd 0xbea01fc073007d 0x114a02ec0d907f2) (w 0x3f400f405f885a 0x140c5bb8a050b86 0x24345d540cf8966 0x265c0da40fd8866)))) (q (q (q (w 0xf6451284e2820f 0x3382084c5770c76 0xb6209dc5790c72 0x1cda0aec2051a82) (w 0x5c41441818a1a 0x6d63cc8144802f 0xe4a102c5811625 0x139c1ef424b8346)) (q (w 0x18e432e8cad0916 0x189c69f42a38c0a 0x13c00488330546 0x261c51682f10d2a) (w 0xa8e41588370c0a 0x20a2172c04f1a1d 0x35e404e883b0546 0x20a2151c017105e))) (q (q (w 0xa8e15182e982a6 0x5c306816703b5 0x2acc31b8ba083b7 0xbbe0ed883b02a6) (w 0x15044d586530db5 0x20c40b6803d1066 0x76c41d869705de 0x5b600b882f02a6)) (q (w 0x103c3d283c50a09 0x141c0c185ff0ae2 0x18342e687f91176 0x20a20edc3e90d1e) (w 0xa8e151883502da 0xbbe30681671051 0x128a17bc50909b1 0x132217cc0eb1a02)))))) (q (q (q (q (q (w 0x17542eb83bd038a 0xa043f8430381d6 0xa8a140c6390652 0x1b443d143078b1e) (w 0x584632862b060e 0x20bc41588370c72 0x1a5c1778835002e 0x161c2c78424860f)) (q (w 0xc7c1b68751063b 0x20dc31c8b3318ca 0x1a5c35e825b1056 0x20d415183071356) (w 0x9d43f8430785de 0x244144275965a 0xc1c41d85811066 0xbbc1da43078546))) (q (q (w 0x1a92174c2e9060e 0xba441882a3007a 0x13fa151c017105e 0xba634984bb0262) (w 0xa8a177c66919b1 0xc1e4148153041e 0x18e43338ba30481 0x131c06f824a8483)) (q (w 0x54c15185370482 0x20a400d8017105e 0x18340b3401b8a16 0x59c00d883482cf) (w 0xc1c34987dd1052 0x5b41fa401b9062 0x20a40a9801b0af2 0x20ba00dc017105e)))) (q (q (q (w 0x6c4198017007a 0x5b61fc882882cf 0xa8c2b085510649 0x1e92125c01b1066) (w 0x158424f81ef0a0a 0x6c41982a30ff2 0x5b415f81671062 0x18e40c385ba82db)) (q (w 0x14dc0a980d10282 0x5b407581db106a 0x20ec3ee8017105e 0x13f408a82a30ac6) (w 0x20c400d88330496 0x1e9200bc82902ce 0x125427e8129185a 0x15842a8824b05aa))) (q (q (w 0x20c428380170c46 0xa8c00d883302ce 0x37c17540178ff2 0x34631c83848037) (w 0x1fa2094c319002d 0x13ea0a9c045140a 0x2ed416a85d7080e 0x5e40ba826708ae)) (q (w 0xe3c33d867d0152 0x18c418986d50da6 0x74c2e681fe8153 0x12ec29482710d0e) (w 0x58c0b58015058e 0x66c2d741678d26 0x59c0b880930f7a 0x1b141c4838d071e))))) (q (q (q (q (w 0x1fd400487eb0b02 0x14dc318831306ee 0x10740df86930152 0x1f6c1b8877306ea) (w 0x59e4d286ce8153 0xdd420e83690152 0x1fd400487eb0b02 0x1f6c3b9863106ee)) (q (w 0x1acc3f440a982a6 0x26e20a9c569008a 0x14dc0b78271038a 0x54c3f389a50da6) (w 0xdd420e8369071a 0x1fd400487eb0b02 0x1dcc31880d906ee 0x59c05480df0fb6))) (q (q (w 0x16041ba841d06d2 0xddc3fa80090fd6 0x2a63ed87730c62 0x10b20a9cb670fe9) (w 0x29f4365851f07aa 0x1fa425985010e32 0x1f6c461856f0b1a 0x54c3f586910fea)) (q (w 0x54c63287ec82a7 0x1fd41b480a90fe6 0x6cc0be415386ee 0x54c3f387ef02cf) (w 0xddc3fa80a90fe6 0x18e455987ec82d7 0x1fcc34b86dd0c6e 0xda40b587eb08c2)))) (q (q (q (w 0x54c05483770fea 0x54e2f784f68153 0x1f820b5cd37002d 0x1a8400b416d8152) (w 0x5e6196836682df 0x5f63de8abd148d 0x22820c3c5411399 0xc6a0dfc89500de)) (q (w 0x1bc3e641db87d2 0x75c00b41ef8f96 0x28bc1f9855683af 0x89e11380168497) (w 0x2cc2133c0d900bd 0x9c60b2849908b2 0x1392151c57b1115 0x1b044e9869b0b16))) (q (q (w 0x182400343078d7a 0x1d603a80168627 0x106c06184770149 0x1ec0d6823b055e) (w 0x88e11180168633 0x2dba18dc30f1ab5 0x14341b9431f863e 0x24c06a84d2864b)) (q (w 0x103206ac23f06be 0x1b4a11fc59b0b3a 0xcf400d4329959a 0x6e2a08cc30996) (w 0xcc2196c5d3002d 0xb2440a4331813a 0x7c633c81f08687 0x122062c2490189)))))))) (q (q (q (q (q (q (q (w 0x6845f740498342 0xd363458382868f 0x26fa1adc5bd0139 0x1a2432843678a1a) (w 0xdce4a785f686e3 0x12a0c0c55d0301 0x141c03e404b80f6 0x1f60d382a880f7)) (q (w 0xb8a154c6a308d9 0x181c30b42e3857e 0x46618581188707 0x1020eac2c903a9) (w 0x3418c40418c0e 0x9161248244801b 0x9d2124c50b07d5 0x190430f427584f6))) (q (q (w 0x63e344818e84f7 0xb9a0e6c6770399 0x181439d42e7885a 0x9e07480268633) (w 0x5a074c2ab002d 0xa9c00b41d183a2 0xaae1588016854f 0x5a158c60f002d)) (q (w 0xc3400b43858c26 0x2260448016861b 0x5a045c08b002d 0x1e400b40818102) (w 0xc26184801680f3 0x5a0f6c1ed002d 0x74c00b41f583ea 0x7660ec801683a7)))) (q (q (q (w 0x5a042c085002d 0x87c00b41f383e6 0x87610e8016843f 0x7fa00bc225002d) (w 0x8040f041ff8402 0x80629d8ade83c3 0x17642ea826903c1 0x8960fa85fc83c3)) (q (w 0x89a1c4c01310b1 0x15ca0a7c14f02a2 0xe2e0d181518ee6 0xe3639e898f05b5) (w 0x1aec29b86691411 0x7142ed86270d82 0x1a44112438d871a 0xe3e0f6832a844b))) (q (q (w 0x39c0a1802505b1 0x23fc040802c873f 0xe8633784c2805b 0x5a1d1c4430781) (w 0x22c11143a78116 0x7cc00f43a991fe 0x33cc33f818e876b 0xbaa0c7cbf10f42)) (q (w 0x2624388435f86be 0x7cc3fb41bd837a 0x7641e680b4876f 0x7d41868a7a816b) (w 0xcc01885208777 0xce0e28ac68063 0x17ac2f4827d05c9 0x3de07b8a4e84fb))))) (q (q (q (q (w 0x7a1e0c08115c5 0xe1e1c3815b0256 0x54207bc12701ed 0x87406181ed0126) (w 0x31bc2ed41518556 0x1fcc02287e6878f 0x137c057851a879f 0xda4341820a87ab)) (q (w 0x7e408a82fb0602 0x7a0fcc69103ea 0x7a105c38700ea 0xe4c537803b01e6) (w 0xee097830f0346 0xbea1c3c1d10439 0x7a1c9c1f30266 0xbd423a8571006a))) (q (q (w 0x1a3c559860d0b9a 0xaec16c403587d2 0x1340a142bb81c2 0x1ad4501404d808e) (w 0x24bc1be81fe85eb 0x7c3c382c70a52 0x564041808b00ee 0x9b427b4077825e)) (q (w 0xb741f486850d02 0x176a136c12f0d16 0x7cc3d043d992fa 0x7644fd412b8256) (w 0x9e21f3c2b10b9a 0x17a13cc2b107d2 0x7d44aa405f86ee 0xb7647f812f05ba)))) (q (q (q (w 0xb21f5c92b076d 0xcd400b402d83ea 0x932180c2fb0602 0xdec16282fb03da) (w 0x4c445424d888e 0x16e42f388a8866b 0x75c2f1437b89be 0x22a426682fa87eb)) (q (w 0x228c5a584df0b72 0x1634462833487f7 0x1d3c40187b8880f 0xaf417f824f058e) (w 0x101c08a81230242 0x21741b483fb03fa 0x1634541834f1626 0x1a44452881310e2))) (q (q (w 0x16e4454837b1146 0xc3c42e412189be 0x1c19a41218242 0x36048800c8247) (w 0x33ca048c6250669 0x2041c342ff858e 0xb1c188801f01d2 0x4ac0fa86830d0a)) (q (w 0x203219ac1290776 0xac42fd434f867e 0xeec0fa86490d06 0x204c0488689066a) (w 0x48c58e81211156 0x48609382fe8123 0x200206bc68d01ad 0x2172091c1f50562)))))) (q (q (q (q (q (w 0xc0411140918122 0xbfe2bc846a8447 0x204c138855f1a25 0x65c3e742718b72) (w 0x44c0f682e2866b 0x100447742e386a6 0x4640ea437b872e 0x75600488588233)) (q (w 0x18cc0ee83d31599 0x103421686490622 0x1134378867b0cfa 0xddc168828904ee) (w 0xbce18682f2870f 0xfee34483d38022 0x3dc18783c10415 0x5ba07bc50f035e))) (q (q (w 0x15340c1420b85c6 0x4f420642e38b82 0xb8c2e2413d8512 0x16642b242e38a1a) (w 0x1d4a171c36705c6 0x290c37883e90cfe 0x165c1bb86c3061a 0x20400f43678d16)) (q (w 0x9a4113407580ea 0x7441da426384c6 0x3d406d42698602 0xe043f040db824e) (w 0x4cc16040f590b2 0x2162093c30903e6 0x24444b41f39106 0x61c26b84ca8583)))) (q (q (q (w 0x61e2a080eb0946 0x142447f812f1921 0x17a2180c11f00ea 0x49c078438187b6) (w 0xa4c18d432d865a 0xc6e27083770c9e 0x1a8c1f9835d0299 0x1fca1dac3770df2)) (q (w 0x1a3410543c18012 0x3fc1f5801e8417 0x142c47f807701e6 0x121c5d643eb8022) (w 0x1e1401387988803 0x2bc42008c1d028e 0x3ac2e580f50332 0x137c01c80f58fc2))) (q (q (w 0xc041f5c85d07d6 0x14dc25e876c8603 0x4543af8140880f 0x1cdc3c4840d00ae) (w 0x165c28389830d16 0x7c01087a8881f 0x2aa42528b9d1a36 0x5045798065022a)) (q (w 0x103c3e38195028e 0x165c34584070e6e 0xc043f080eb0a0e 0x207465e430187d6) (w 0x2162012c02507be 0xe6c38543018602 0x217c30281f28737 0xe1405a43018602))))) (q (q (q (q (w 0x7cc180832c87d7 0x1a2c08c8cf08603 0x10fa08cc0110b2e 0x34e2196c53d0d6e) (w 0x146a207c54113a6 0x2aac18044118c0a 0xa9c14980168603 0x1a8c53c83bf0dda)) (q (w 0x1fca20ac0110df2 0x8d43de44178332 0x160c20642358fe6 0x1be4351855f069a) (w 0x284206441b8022 0x28600886a91362 0x157c1a683510819 0x13aa214c0110df2))) (q (q (w 0x664103840115e2 0x228c1a58896840f 0x9a4074814e885f 0x4bc1f78077049a) (w 0x4404581210a16 0x247a0a7c30d0d1a 0x78c17281d301ae 0x189c2f585e90bba)) (q (w 0x12a40c486b90f3a 0xd041de86670cd6 0x103c2658d39067e 0x18ec1c040d78a82) (w 0x18a43f28665116e 0x330c36c86c10d7a 0xaac48a41898a82 0x62419e823504d3)))) (q (q (q (w 0x1fcc06b80e501da 0xddc00881b30fda 0x9c1034189861a 0xe060cc8c1d028e) (w 0x172c07584df0072 0x106c26f80390312 0x19d413183028313 0x51c08a8063049a)) (q (w 0xe3c00b42638282 0xc34155808904d2 0x1fac13183350607 0xddc00881890c02) (w 0xc041c2814f061a 0x1f442a08d4a8313 0x4420d830309e2 0x53c298860506ee))) (q (q (w 0x62430288a3070a 0xcf465141898602 0xfcc1df814d1546 0xddc34686f90d46) (w 0x1b0c1f18366829b 0x62618081890df6 0xd5c05a80df01ad 0x4840958415003e)) (q (w 0xc3434680110116 0x226c180842f0b96 0xe140c480071132 0x35c0a6835684c7) (w 0xe1413187e901d6 0x10bc2e5830d0022 0x1c44c889b0602 0x3a412640d78312))))))) (q (q (q (q (q (q (w 0x2d411389bb0296 0x4ac3da81d9079a 0xc34008808b0242 0x2d41ad8530816b) (w 0x180c30284111132 0x624180842f01ae 0x35e01e8000816b 0x2d61808189016a)) (q (w 0x82a095c1650851 0x2d618080b50022 0x10043c287990735 0x52e07380e1033a) (w 0x5040a380690f31 0x150c20087850296 0x1f9c0ce85b50a76 0x224c434888f029e))) (q (q (w 0x1244346830d076a 0x441bb83030f96 0x2222034c301016a 0xc0c3e580690a8e) (w 0xddc05a888b0022 0xbca034c3850602 0xc0400880690d1a 0x15bc60d87ca80d3)) (q (w 0x142c09781eb0ada 0x41e63c8106816b 0x222c44782a30332 0x44034820a829b) (w 0xb411140698602 0x34c0fa812f11fe 0x1f82016c2b10b9a 0x7d428940d381de)))) (q (q (q (w 0x28ca0a7c06901df 0xea400b825f1b06 0x7d4158808b11fe 0x192c43281870fc2) (w 0xac4008814f10ba 0x16c1dc414f80d2 0x76c54c85ff0976 0xd8428388bb07d2)) (q (w 0x1a400882b1029e 0x3a40e8821e80b7 0x155c5b840e98622 0x53e37c83710022) (w 0x5961dd86830449 0x2db434182550621 0xc340fa83bb1012 0x7a0c3c6f906ee))) (q (q (w 0x23641f6864901d2 0x5945b68683058e 0xddc18681f50776 0x1a4074c0110562) (w 0x1a202dc05b0313 0x62442c805b053e 0x6262c984f880b7 0x8ec1be8ab10e65)) (q (w 0x2cac10181f0833b 0x6760ce82fb125e 0x81a0e8c0110551 0x364a0edc199168a) (w 0xd9416787330526 0x230412b809702ee 0xb541f1824502c6 0x346c5ce86850772))))) (q (q (q (q (w 0xe5c35185a109ee 0x1f1a04bc12f0a16 0x167460d840d0f82 0x4bc1cb80970ade) (w 0xe400880f50a16 0x172c0ed409780de 0x1ef40d381f682ef 0xefc66d828d02ee)) (q (w 0x10ec18d837709c2 0x15bc2ce8c1b081a 0x25c37c834d03a2 0x1a2c037803900b6) (w 0x746125885a812f 0xe52037c06f012e 0x9244b484fb01be 0x13b43e381a10a16))) (q (q (w 0x1a2c2a080f5025e 0x1bc008885b10ca 0x25e02d86250072 0x25c0edc50b0075) (w 0x1fcc60e817683d7 0x100c0604177882e 0x7c61cb837b11de 0x7c4216807f12d5)) (q (w 0x91437a846f19b6 0x69c1bb868b0d52 0x1641cc872683e3 0xddc05d80c319b6) (w 0xba42018d1a83ef 0x80e03f8073003e 0x12fc0fb813304ed 0x7c42068095093a)))) (q (q (q (w 0x30ea0f8c1a706ee 0x30434280930732 0x9dc23e859f0176 0x109c0d383770d16) (w 0x1cca049c4970862 0x2ec1578cdb0142 0x24c216808f1606 0x80c0f88427092e)) (q (w 0x8842374093834e 0x28605d80c300b2 0x2c6402c8219017d 0x1fc039801f058e) (w 0x1ce1bb868b0142 0x10b427984ef1731 0x121404a807380e6 0x16742cd85ad081a))) (q (q (w 0x1ef40d380930ade 0x5dc2a0826509da 0xe4037801103d6 0x28604b805b0c4a) (w 0x3144237833d0529 0x33cc66b82b7058a 0x68c1878011017f 0xa544c280c88183)) (q (w 0x26e419e834101ca 0x12c0e28d710e7a 0x3041d78021079a 0x13b43f487cd0346) (w 0x182c2a085cb04ca 0x2841ab805b0c4a 0x16c312803900de 0x9943f640a1812e)))))) (q (q (q (q (q (w 0x28444c88b103b6 0x18940378039012e 0x23dc01d406f80b6 0x2174451842f0696) (w 0x1274039403b80de 0x16742cd840d012a 0xd243e781a70126 0x18043f5885d0022)) (q (w 0x1bc02d842f0076 0x24ac18a82d48077 0x33c417b84b90022 0x1be01d811f0b2e) (w 0x1f1c28384070e6d 0x1a2c3f080eb0692 0x1bc01d805b0b2e 0x6c4237873080df))) (q (q (w 0x1bec0d5807a80e7 0x45a037c06f0076 0x35c42d40938c4e 0xec050c03d012f) (w 0x4bc2f9803b80de 0x9b40fe825680df 0x8b43e3850b12d2 0x10342b7812f119e)) (q (w 0x8b2061c59d0b36 0x306c06140c9835a 0x30e2b7803b0022 0x97442e85f506a1) (w 0x166c20680c30dae 0xec008806f0b3a 0x30e1bb818e80df 0x7a06bc12f10ca)))) (q (q (q (w 0x4843d0834703fa 0x306c43287d5061e 0x1bc45480d70ade 0x30a037c12f0076) (w 0x4bc2f940c3825e 0x9b40fe84be81af 0x1f1c04a850b010e 0x45c18783ee822f)) (q (w 0x16bc2428491032a 0x5c208bc5410b5a 0xd6404c87e31086 0x33cc15e81fd058a) (w 0x68c18781210f42 0x166c206811710ba 0x1bc06b856f0b3a 0x1be01d8011025e))) (q (q (w 0x269c385810d0e95 0x53c07a40998b96 0x1bc02d803b02ee 0x2e206bc4df0072) (w 0x7c206808f018a 0x69c10182e901c6 0xe9419180e28173 0x2e42cd86e3081a)) (q (w 0x78c0fe80590656 0x144c30686470c92 0x5b40d383e91566 0x44132823501ea) (w 0x137c01c860b0076 0x1bc06b805b0d62 0x21740a7803a818b 0x1c343e740d7818a))))) (q (q (q (q (w 0x78c0fe80590172 0x144c30686470c92 0x1fac00883e91566 0x8445ef866080b3) (w 0xe940ca8b148173 0xcac05c82991b0a 0x18dc32486e303c6 0x2acc289860d078a)) (q (w 0x16742cd840d07d2 0x4442e837700b2 0x137c01c85cb0076 0x35c454860b069e) (w 0x16c03786010fd6 0xfa46784059818a 0xe1a037c0590076 0xec00880d30df6))) (q (q (w 0x16603780590b2e 0x1be02d862503a2 0x26c414c84850a29 0x23c00682951422) (w 0x1ec41d7832b014a 0x1834060876f07ca 0x441bb84ed0f9a 0x17340d185410d12)) (q (w 0x1894305889710b6 0xec037835700b6 0x9941ab403b80b2 0x225c01d87e900de) (w 0x16402d86251136 0x16402d8625012e 0x2baa02cc3430077 0x96c3ff862d0f5a)))) (q (q (q (w 0x1be47a865f090e 0x30742008af11a85 0x218442a805b012f 0x207c09580a58332) (w 0x2e601d80590dae 0x217412e834d04e1 0x66404b40c18dae 0xec05c80c0818b)) (q (w 0x22d444080968173 0x207c05c88a90183 0xec02d80590dae 0x2e44548059082e) (w 0x207c0a780a48173 0x2e402c803b0dae 0x2940a7885c814b 0x105c06040a58172))) (q (q (w 0x16405288a90fe6 0x4b425f405980b6 0x2e7408283b8814b 0xc2c26c80771a36) (w 0x1de01d80110a16 0x21543f08861012d 0x77c18b801a812f 0xafc02f802115e2)) (q (w 0x122c24384df0072 0x22bc04b85410b6a 0xafc24f805e8037 0x1dc00d809787f2) (w 0x6e02d803b00b2 0x16b424280870149 0x66c3e38101012a 0x6542b785410592))))))))) (q (q (q (q (q (q (q (q (w 0x1dc04b88ae80ef 0x15bc2ce823f0b5e 0x1642a0803b0036 0x16601d829e8037) (w 0x91a03bc2c910b9 0xf4408a814101be 0x1de03b87eb10ba 0x29ec0ff867112e1)) (q (w 0x65442e83f9073a 0x16c01d82bf00ee 0x46200dc0590036 0x16601d801b0a12) (w 0x6a03bc28b0565 0xe5c0a940878a0e 0x1dc05d40978b2e 0x35403f808f051e))) (q (q (w 0x3c437987c70942 0x4543f08b9d085a 0x21c03d86fb012e 0x165c02d803b0022) (w 0xb0a03bc0590036 0x1643f0407b81e2 0x78c1af8d9280b3 0x84408a81c501e2)) (q (w 0x1bcc56382bf173a 0x6a455787c700da 0xec30585070b2e 0x16c00d805900ee) (w 0x18541a9835480b3 0x165c1fc82bf00be 0x16401d80110df6 0x19c403d401b8036)))) (q (q (q (w 0x189442d83f9073a 0x6e02d801b0076 0x277a01dc0670e15 0x6642d785370c5e) (w 0x306c3e580c90fce 0x8fc0dc856f0036 0x30c0ce40598372 0x33cc33f830f06ee)) (q (w 0xc3c05a406d825e 0x1e1203bc01b06ee 0x38438587150872 0x24fc0a2814100ce) (w 0x2c4203dc2010802 0x13ac03d407f8a86 0x1fc49f84010402 0x21a4447807b8332))) (q (q (w 0x1dc3f380591126 0x16602d801b1116 0x17c08a833b0811 0x16415f83d107f2) (w 0x6c44580770fce 0x216202cc01b10b2 0x17e2cb801100da 0xa5c37980730f95)) (q (w 0x1aac08a8133085a 0xa241bb82770de2 0x1f9c42c86fb1486 0x16c00d801100be) (w 0x223202cc0590b2e 0x32442c405f853e 0x22242a387cb1126 0x1b600d888b00b2))))) (q (q (q (q (w 0x199c25782df0e41 0x116c27284e90042 0x1ce44781150f16 0xf344008ad70095) (w 0xa641c5404b8c1a 0xf5c306804b0ed2 0x1cc274800d111a 0x15ec00881150f16)) (q (w 0x2fc18785470f96 0x1b442c830f035a 0x182c00885470f96 0x164444805b1116) (w 0x5341ea400d8036 0x164444800d0fce 0x1ec449404b8036 0x223c00687e70096))) (q (q (w 0x6c02d888b10d2 0x341648858801b 0x534444404b8036 0x6c02587e700b2) (w 0x3600d800d00be 0xbb42c185990311 0x3437b80590022 0x6c449868d0d46)) (q (w 0x4435f88588097 0x17e00d87e7001a 0x6ac37d85ed0279 0x309c34a803680db) (w 0x3437d804b05a2 0x1aac19e8a90806f 0x1bec00882d1006e 0x1ae201bc377001a)))) (q (q (q (w 0x2540498cad1a3a 0x13a427c86670876 0x15bc2cc85b709ca 0x6ac19b806d006e) (w 0x4744cb86f30f96 0x168c3058869111e 0x6c02c88890096 0x2164006828900b6)) (q (w 0x85a006c05f0036 0x119c0c84037825e 0xbd4216404b8afe 0x140c10a868b1676) (w 0x7641134059801a 0x4e202dc085070a 0x51c0a280e10236 0x159c359405f8332))) (q (q (w 0x1642ce859b081a 0x9a405e4059801a 0x1b63f089010152 0x89a039cc6311a5) (w 0xc7c11c407783a6 0x23e0e38212810f 0x24e16b8a5505b1 0x100402f803b0f09)) (q (w 0x17e0d089688077 0xd204ac1b71145 0x25e1f48035947e 0x1d2a052c6410831) (w 0x1032054c33f0682 0x2d628384fd00ae 0x44a05cc08507d5 0x4420e40bb8022)))))) (q (q (q (q (q (w 0x2fe008844a817b 0x1dca060c01105a9 0x4403e40c38022 0x32600880d880fb) (w 0x274206ac0110795 0x4418840d78022 0x38e008824881b3 0x24aa02ec01100b9)) (q (w 0x4413340f18022 0x406008830281eb 0x9e2082c01102a1 0x440c341138022) (w 0x1de1c280768023 0x56c0ab80f300e9 0x45e28483f080eb 0x4660f282750421))) (q (q (w 0x13ea08dc66b098d 0x16c1e1411f81c6 0x26c1ba82a714ea 0x7d415885cd0f62) (w 0x19c427405b8d22 0x444435409b87c2 0x4ae15881648243 0x402096c45b1481)) (q (w 0x1bec171413d870a 0x2ba401f840c829b 0x54624b840c829f 0x1e60428079003d) (w 0x40403bc0770185 0x1f5a042c2ab0112 0x94c53341538202 0x18fc2be86da82af)))) (q (q (q (w 0x59628d88b082b7 0x5c602c804503a1 0x5de1a7822b0219 0x61e44f8bf710b5) (w 0x216a069c0d310bd 0x172c43441898012 0x94412c82da831f 0x66e0ea88928323)) (q (w 0xae42f482e50bd5 0x67604382d70cda 0x6420c4c189113d 0x272c19c415782ae) (w 0x21c43541918682 0x55e31c81568343 0xb5a0d4c68d07a5 0xc0a141b184de))) (q (q (w 0x2b9c4734003828e 0xc745d0863f014a 0x2262052c34f0ea2 0x227a0dbc8b300b2) (w 0x22920dcc8bd00b2 0x4320e9c61919ee 0x216a0eac8390892 0x22aa0ecc86700b2)) (q (w 0x228a0f5c89700b2 0x7520f8c8ad056a 0xcfc589821b0b1e 0x21b402c888483ab) (w 0x7fe49c88a883ef 0x2d0a105c2510471 0x85643582d70cda 0x1a4c09882c71875))))) (q (q (q (q (w 0x1f3455987d08263 0x9a44ce807c842f 0xda42d186d7061a 0x2b7431b8953042e) (w 0x315415286630cbe 0x1d443a78481170a 0x265210bc7470eaa 0x85e10282170916)) (q (w 0x6d204ac0951161 0xa9405980b113fa 0x1d2c240865d0cbe 0x252058c7470eaa) (w 0x85c36b830d00b6 0x22c400488a2812b 0x3bc44b40b382d6 0x85e2c08a9c836b))) (q (q (w 0x48a10cc0950c82 0x864059864d127a 0x25636b809504e6 0x10e0a08043028d) (w 0x222a059c189112d 0xd1416b41898336 0x254c3c086690ec6 0x8661188673064e)) (q (w 0x440fa85131141 0x22aa10dc1b9036e 0x6e405980590012 0x25604a821a843f) (w 0x25442f85cd1209 0xf9c295801e812b 0x25601c80948437 0x172c03c811310d1)))) (q (q (q (w 0x320c43683e9147e 0x3ac1c0411390ea 0x44c492888d0443 0x22c442f80091146) (w 0x24e33480928447 0x88e01c80ef0445 0x216c112c30d00b5 0x88c115c899044f)) (q (w 0x1ec410d422d8dae 0x283400f421b8b9a 0x17341f387b1046b 0x3435186890c06) (w 0x226444f822d1142 0x25608980950446 0x59436b822510c9 0xf94046422389be))) (q (q (w 0x86e15885cd0436 0x88c45e84df06ae 0x25426f83d502ca 0x140c1078c16812b) (w 0x3074103420f8966 0x84107888d0332 0x228c1c98131003e 0x217c00480c3061a)) (q (w 0x137c0db88b10226 0x254077822f049e 0x2bc36b82268043 0x2284008885a812b) (w 0x840b280af012a 0x88c10d88bc8023 0x594008889f06ae 0x196c38340118042))))))) (q (q (q (q (q (q (w 0x84062888c8043 0x4442f80091146 0x2643a84df0072 0x1e6434e86d10e95) (w 0x3542b484d48043 0x54204ac4b30a06 0x56c2e740c3893a 0x178206ac539068a)) (q (w 0x1d3c3a587110f32 0xeb20a8c69d0da2 0xba400f83cd050a 0x8f43d8847508fe) (w 0x1642e68ab30c1a 0x2252004c00907d2 0x87c04a815b818a 0x1640fb803910ce))) (q (q (w 0x4400481b709be 0x19c382400989be 0x84c10682bb00d6 0x71c11482a10c16) (w 0x1f542428bfe812b 0x2cf445489bd132a 0x2d9400e8503022a 0x45626f81b907d2)) (q (w 0x1e140af836d0095 0x2bc463c872b0e96 0x105c5798b15040a 0x22d444080591706) (w 0x137c08a88930372 0x22a428380348097 0x22c41f480590096 0x220404a80090022)))) (q (q (q (w 0x152a004c0090022 0x50449f8c790042 0x66438382050802 0x1b5c44d886d13f2) (w 0x31e40a8854a8043 0x66438382050802 0x8407380e113f2 0x1b5c04a80b31136)) (q (w 0x240b280af10da 0x110c06a40218022 0x275c16d86690572 0xd607582d90946) (w 0x4405980c50041 0x594057889b10da 0x74445040218012 0x240b28021015e))) (q (q (w 0x12e5d9889e8043 0x1dc44cb84010b51 0x27445a8881082e 0x2444f8579113e) (w 0x27c204ac0210dae 0x1b34197863f024a 0x29ac08e8c13033e 0x227c00886d70222)) (q (w 0x317a057c0210012 0x7fc05780d581be 0x8444f8357012a 0x31e401d40958012) (w 0x38420b89970af6 0x2204008804b01ce 0x24010889f116a 0x1bec0d582e28023))))) (q (q (q (q (w 0x219400881ff0077 0x22f4004889f06ae 0x672004c021012a 0x4631c860502ae) (w 0x139c141804d07bd 0xa0424584870432 0xe430281570022 0x100424681ba8043)) (q (w 0x6643838581132a 0x63c01080eb0097 0x13649280390012 0xe402682211129) (w 0x13602c8925031e 0x130444d886d0095 0x228204ac04d0012 0x2560268095030e))) (q (q (w 0x22240df80eb0041 0x1344368095001a 0xc3418c40218012 0x14d400681bf0af2) (w 0x8426f809d008a 0x12c45040218012 0x5c401c892510da 0x13600484c1008a)) (q (w 0x1340c780390095 0xb5a025c00909be 0x51c336820900de 0x18e430480d1183a) (w 0x1ba04ac1c901d6 0x21c14e82810916 0x28b2037c6390c12 0xb5c05686690b4e)))) (q (q (q (w 0xd40e4809500de 0x12c01ac0eb02ae 0x137c01c818f0c12 0x12e0048021009a) (w 0x63c30480351111 0x28b40f28092806b 0x2a6c68886cd0272 0xbfc0c5813b0212)) (q (w 0x63c30480350af2 0xcc401c40358c72 0x34025815a80df 0x84026806f031e) (w 0x12c01a81be8097 0x84026800d00de 0x340df40218012 0xe840e589da806b))) (q (q (w 0x2bcc388873901d6 0x3ac0a38043004e 0x2c421e80a2804f 0x12e075863902ae) (w 0x199434e8ba70f19 0x9d43688281123a 0x286c07581570096 0x3ac00882310da2)) (q (w 0x62401381970c0a 0x12e26f8039124a 0x2cc01e80450335 0x172c0c4404d8b72) (w 0x12e02689250096 0x46410982b90415 0x1ac0e481250d8e 0xe8a049c0eb0c12)))))) (q (q (q (q (q (w 0x1d3c0568d750eea 0x276a04ac0eb0472 0x3ac30489190742 0x7941b68a96815f) (w 0x236a058c6090c8a 0x71c04a869f06d6 0x1bc04980b1015e 0x12c02689250312)) (q (w 0x12c10f81d88097 0x2252025c04d09be 0x13602c88ab003a 0x8600480210095) (w 0x12cc5bb80fb1409 0x84449804b8a06 0x22d420b810680df 0x1bc44f857901f7))) (q (q (w 0x9a037c0090042 0x84440806f082e 0x19140f288a6820f 0x2bc0e38094822b) (w 0x24c5c18073022a 0x41c45a86090dae 0x1be010800900de 0x22a400e8b7f113d)) (q (w 0x18e40ab81a080e7 0x2403988928127 0x1b82039c02100de 0x131c13a836d0196) (w 0x181431c82410022 0x3ac45a88810d26 0x22a426083570a0e 0x19c10a81428023)))) (q (q (q (w 0x18e40ab8093010e 0x220445a860901d6 0x1bc03980110162 0x3ea008c0210012) (w 0x8400881b90af6 0xec43240098012 0x22f400488a9001a 0x239a004c0210022)) (q (w 0xe419c807f0402 0x66410284010da2 0x4600486970226 0x44010c1d30569) (w 0x32008c0090b46 0x6dc07788a10436 0x3444a406f8022 0x22e41eb812a80e7))) (q (q (w 0xad40f888d110c2 0x4403780090b46 0x1be00485d10023 0x51c02180250f31) (w 0xddc08040258282 0x52c50288a10f9a 0x1de41c2802501be 0x1e043ab87850e86)) (q (w 0x7dc302840100fe 0x99403981990402 0x2403781d90072 0x168c01040258022) (w 0x10e2a187c88043 0x3332037c32f073d 0xdbc0c9407f85de 0x1c420580ab0ece))))) (q (q (q (q (w 0x5041ee86cd0b66 0x8dc11981450046 0x6644688c8b0af6 0x9401082b5023a) (w 0x22aa008c0090022 0x86451885d01d2 0x2262011c1b51145 0x3bc4464025844a)) (q (w 0x21e36b822b003a 0xc343e883850109 0x17fc51f82e6810b 0x21415888bb07d2) (w 0x960128507061a 0x65c01280d310b5 0x440118087004e 0x28b2011c1130dae))) (q (q (w 0x2ccc19c8b0d0b0a 0x1a5c31c860518ca 0x8e0048023004b 0x7ac02681a91141) (w 0x22403b404d8022 0x65c3eb81530556 0x130400d8027070a 0x7640fb830d009a)) (q (w 0x21200dc0390046 0x217a011c30d03f2 0x5140cb802302d6 0x1d3c38883dd008e) (w 0x67c03786370caa 0x12bc1b5836d16aa 0x1634609866f0762 0x47434b8d2f1506)))) (q (q (q (w 0xc341fd805a8047 0x9c0d488b2804f 0x217c10d8866804f 0x8401e8073004e) (w 0xa425081048043 0x65c031814d0fae 0x1cc0a08143032a 0x9e03980d5061a)) (q (w 0x1b34037846b00e1 0x65c3af81810ade 0x157453681410286 0x1cc08e8c85004e) (w 0x90c02840278696 0x14ac6378685003e 0x23d2014c3c909b6 0x10945b0863d091e))) (q (q (w 0x1fc22f815f0e9e 0xa429b808d021a 0x2eac00587110e5a 0x1f3c0cb814500ca) (w 0x1ac41c280b90202 0x38407380df114a 0xa608e8c85132e 0x5040cb813d0f9d)) (q (w 0x22ac34683770052 0xd2c039802710ba 0x6c011811d0042 0x782008c0110012) (w 0x22641e485cd0c1a 0x7444d8325004a 0x223200dc0110012 0x216a010c025012e)))))))) (q (q (q (q (q (q (w 0x1b5c01040018002 0x8644780010a0e 0x1ac03385450379 0x1b44001874f014a) (w 0x172c0c8834f0072 0x1a5c008802101d6 0xf1a001c01b0012 0x20e429b81c50c4e)) (q (w 0x228a00dc10d1ae2 0x225c2818025012e 0x21b2010c0390dae 0x1ec43a8c83012e) (w 0x1b5c01c8021004a 0x190c55988a28043 0xdfc5d040238c6e 0x14f42a280231822))) (q (q (w 0xc5c2c78b568047 0x132c31481c90952 0x8c4d584a3098e 0x222c0758191069e) (w 0x8401c818f112e 0x840c7803900f6 0xe00480030022 0x17343068a2103c1)) (q (w 0x2c3443a80218536 0xf240e181830c16 0xb4c6b040238a1a 0x444305827b0136) (w 0x11a43be871107ba 0x2d540cf87910e9e 0xcbc257836b06da 0x16344cb8c1300de)))) (q (q (q (w 0x8c08e8d2f1506 0x16245ab86208047 0x35841698110804f 0xe443bf870b0136) (w 0x1d2c03784af033e 0x16344cb81d50ea2 0x94368811d1a5e 0x223c3058339004e)) (q (w 0x168c34b8023031e 0xc0088009007a 0x18dc47d81f08047 0x1634609802509d2) (w 0xc01181d3023a 0xec45040038012 0xf6c258401d803a 0xc5c3ce866d0dca))) (q (q (w 0x256436c82d70a8a 0xd3c0c880ad0d8e 0x82419680988047 0x2a43cc844100ce) (w 0x6dc011834f0322 0xb6409280c703ee 0x74006889501d6 0x182c001800903b2)) (q (w 0xcb408d40298022 0x11e305829d0706 0x288c3ce8ba70cb9 0x131c56182f90a7a) (w 0x19a4336866f059a 0x6dc01180470052 0xd3c0c881f7018e 0x74006889501d6))))) (q (q (q (q (w 0x44305800303b2 0x134428380970012 0xc0ec801d001a 0x1e443348338803b) (w 0x7dc063807a8047 0x44004801d03d6 0x9fc0d8401d8006 0x6540e0402985b6)) (q (w 0x37c27281410ade 0x15745038c07094a 0x1cc08e81c30306 0x11e001801d007a) (w 0x3444a835b1155 0x12dc06f8172809b 0xa41d984590856 0x17342ea8321071a))) (q (q (w 0xa61e486b10c1a 0xb5c090866d0705 0xd8c599849280a3 0xe0c020863d0cca) (w 0x1c2c3c9874b0083 0x8c305890d01fa 0x136c31b81cc80b7 0x1c2c29b83dd144e)) (q (w 0x84414e8d85060e 0x6c4c2805b027e 0xddc02880df01c2 0xa445183fd0392) (w 0xf243058c850046 0x47437987cf034e 0x6340f04029856a 0xf2430685cd0642)))) (q (q (q (w 0xaec546820c80a3 0x104054405b8c16 0x182c38a870b0f26 0x1b340bf80cc8083) (w 0x16c1668041095e 0x5040a1806b02ba 0x1bcc15a80230222 0x16e19f811d190a)) (q (w 0x38416989190081 0x144451805b01ce 0x1f3c0d38029067a 0x1bcc64288ab10ba) (w 0x24358811d056a 0xc00e8047009a 0x27a014c0110c16 0x1cb43b5871d02be))) (q (q (w 0x243449f800b0e12 0x10142d284910b56 0x21e44528b25162e 0x8dc11984230c36) (w 0x24014861d0842 0x182c001801d008e 0x1c6411e40038022 0x60c0c280790976)) (q (w 0x141c02c82b11176 0x2e00187e90013 0x94008c3c10fc1 0x1fd43f7800b0fda) (w 0x2e00187e900b2 0x7600180ef0fd1 0x1b43f385e501a1 0x261c1ae892505e2)))))) (q (q (q (q (q (w 0x14c401287f30fc2 0x1fac2c0801d0fda 0x1fd43f781b30016 0x2e00187e900b2) (w 0x70c3d882910469 0x17340b5812307ce 0x11436b86910562 0xc00584df08c2)) (q (w 0x137c10d8460803b 0x743fa80030016 0x172413e401d8006 0xe141e485d502ee) (w 0x18e419c81610c4e 0x1fbc0d98c650d2e 0xf3c26f84610a1a 0x7429887ed007a))) (q (q (w 0x1f8200ec00b0006 0xc00e87f50352 0x1f8200ec0030fd6 0x151c3de40298006) (w 0x5b41c280290202 0x2e001800b003a 0x1fb200ec09d079d 0x1fbc04b803d804a)) (q (w 0x4400180590fea 0x4600187eb0a0e 0x70c0c183c90041 0x44230800b0a1a) (w 0x92010c0030fd6 0x443f4801d0fde 0x8600180210fda 0x843fa803b0051)))) (q (q (q (w 0xc3f5801108c2 0x80c6aa801e8023 0x7f423f817d05d2 0x144c11e863708ea) (w 0x441f4860d1566 0x2c305800300b2 0x1fd43f7803d0043 0x7a014c00300b2)) (q (w 0x30446480c317fe 0x28141e48ae9029e 0x23a01dc50318a6 0x1844f089851b0a) (w 0x79c04980e501da 0x16041028217130e 0x5f4053803b0fce 0x1a4c01087ed0c72))) (q (q (w 0x1fd400887ef0366 0x1fcc005860b00b2 0x8600187e90052 0x10c2a486591ad1) (w 0x129c67b87510c6e 0x443f781b3004e 0x1f9c5f48d710046 0x74005860b0c4a)) (q (w 0x25ea013c0030042 0xc406c8413094a 0x78412181dd08b2 0xa6c3b783210baa) (w 0x1fd430685cd0792 0x1ac40088691004e 0x7400586250fce 0x6a013c0030042))))) (q (q (w 0xf2400e834f01be 0x2c01086250fce 0x5ec291401b8006 0x1d44473812d095a) (w 0x2e4a014c57b0b5e 0x122c3a888e70086 0x6cc32f865d053a 0x4408480230fde)) (q (w 0x8400e860b0036 0x16b2018c0030016 0x1d4402186b91642 0x1fbc0d980310c7a) (w 0x1fb400d81090046 0x2c00e860b004e 0x44010857b0006 0x63)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123709421158486),(1,10200981529),(2,15089819494550180372486),(3,6980034645),(4,127008694263848),(5,10200981544),(6,2089172),(8,10201333813),(9,1745049),(11,8560118009300832550952),(12,15101239449),(13,10201030709),(14,83571205922840),(15,9798992004),(16,10201251893),(17,68723033874473),(18,572025879267172405),(19,15503392821),(20,166075409295983659123897935967259111833644),(21,869295895099056180),(22,1108012516355809320),(24,10201432117),(25,743151115872444433),(26,139102583947390),(27,1108003718585065524),(28,876630),(31,972891332120027271),(33,123315045764145496264917058),(36,972861642219069573),(37,1761493),(43,9076811514592278274198),(44,2089175),(46,106114013380660),(47,968358042591723665),(52,140203169316904),(57,14228111444),(58,7969822190145161576488),(62,140750441873553),(64,84121834528808),(69,10268778536),(72,123155570753623),(73,172884047579964346282947797630862930116614),(78,8322211925),(80,123709421158485),(81,272378849014286535341637959696),(89,117656066457686),(90,1108009217821343894),(91,138546787024920),(93,106115557081140),(94,139101174472878),(95,9445602263833815285905),(98,3911146639523953582105),(100,12953575476),(103,14430150708),(107,9076694401757962453124),(109,9076662876558893146164),(110,118207835963539),(113,968383331560505489),(120,118210855846020),(122,118210453078068),(123,1013427027099983912),(124,10000425012),(129,963876433397809238),(132,468430992605634639),(133,10000310324),(135,14295408692),(139,1013428127551135879),(143,74356907868128915645186193),(145,15503769640),(147,118206560108584),(148,106115288473640),(152,968380035106177171),(154,7969961797884849471620),(164,1013411081966788743),(176,38388006954238243437871170),(178,126458199507046),(179,4686036002956273950744),(181,15973802024),(183,12616892456),(185,8117549265121833009292),(188,9298023809294114586677),(193,15101280465),(196,116556554829908),(210,65289927223913072338960408),(217,548888),(231,8301755493232384573575),(235,11073388584),(236,12885934166),(237,14429986969),(239,11074052148),(244,1324083581899038726),(246,11745419304),(247,1139528367697166352),(249,117661972824168),(250,15503515688),(258,8523620411),(267,69826371133487),(270,6789194543930004275240),(304,7896075727001489162325),(323,84122639843412),(335,1892404),(337,1008922871139590228),(339,106114751782952),(342,1013431976379072665),(344,15638257704),(346,563008234047856665),(351,1466420),(352,123159664861280),(356,12953264180),(357,117658012532788),(366,127008022667304),(368,122604070166590),(373,846774597487591476),(376,572014334193680454),(388,12415565864),(389,12416393268),(393,56630687997993),(396,828732157337518167),(404,9335115471768526487716),(417,10268672052),(421,6912925781),(427,138552828133500),(432,123709421158592),(441,1013431426019287174),(444,69827377766485),(447,2576128491667215149109412842774553),(449,56631425884201),(452,12886155348),(467,8560118009300832690216),(469,1135024766794563636),(471,84122774044758),(475,65289927250955562099204136),(480,1013416029232005144),(492,71334962168347142815817766),(503,118209849327769),(506,101165002293288),(507,828732157404700759),(508,12953526324),(518,14631420108),(527,990895282383364229),(534,14429642884),(546,1107991623957135412),(554,139101174267956),(591,101167016222772),(638,123709488226454),(653,139103657705574),(654,1035951623716372582),(659,14295769140),(662,628947897159993720095716720790),(663,968378385436033159),(666,139102583783508),(675,6510272529),(706,38387305910391853193617452),(764,10268745780),(785,123709487784071),(786,5839167529),(805,139102583947456),(845,4612240021110173220910),(914,954846144130785364),(925,6788973833459308675159),(930,3350823),(936,1842030525603495980),(950,123709890871488),(963,127008022667411),(965,954847243776589908),(984,127558852821127),(985,963850593599782998),(992,16980222097),(1135,16980090932),(1145,119307280056404),(1151,12416393256),(1169,9482765992150951502020),(1187,954851641957023828),(1190,10805780576),(1209,7969822190145161461893),(1218,2150190453584585897409895756611588),(1219,572014334193680422),(1238,69827377725500),(1265,108307600261140),(1268,8560329672983143260247),(1275,8523620369),(1276,139652338819167),(1282,14430150804),(1295,68010194893611054185111712),(1302,69827176489054),(1311,118761685827731),(1319,7969862722541807911060),(1325,9445872500154570481824),(1329,972878685320454277),(1390,15053020599039849799746),(1433,563017031013433421),(1549,6510329873),(1583,15101239444),(1586,69827377815614),(1625,139654017433777),(1643,6789122479188201341073),(1660,563003285574426644),(1677,122060287959187),(1724,69827377815646),(1726,1010192321428087877940015546413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1d4434d80430051 0x17241ec40298c52 0xa414e838303ca 0xf2400d80310c4e) (w 0x6cc01387ed0212 0x18943f380110fde 0x8400e860b0046 0x5a001c00b0006)) (q (w 0x64045800d1966 0x48c016847b0582 0x23fc34881f502d6 0x2044b9400b8006) (w 0xc47f8075075e 0x2264158800a8023 0xfba004c0090017 0x217c00181af0252))) (q (q (w 0x228a004c00b0012 0xc00482c105ba 0x2e00980028013 0x5ac23d8cb3074d) (w 0xc09188ff03ea 0x5e005800d0562 0x5c28e80f710bd 0xc00484df0122)) (q (w 0xc09b81668013 0xc0d180108033 0x6e2bc83188023 0x1a444a834b1165) (w 0x223200ec0170016 0x5c45680090032 0xc62004c01d0016 0x2400e88ff0b1a)))) (q (q (q (w 0x6c0c440098006 0x740048165013a 0x5c005800311fe 0x661bc88a08013) (w 0x1a400080030582 0x5c004800b1112 0x7a43a28adc8037 0x85c051869d009e)) (q (w 0x306c51682f1130e 0x6cc4fc82050c72 0x1a44508003026e 0x2cc00b88991136) (w 0x181400d800b0012 0x2600b80091132 0x3fc0d280f1076d 0x22c0ac813701e6))) (q (q (w 0x2409788ff0a16 0x142c00140178006 0x2426f80108037 0x24001850b002e) (w 0xc26083888013 0x4d44f1803e8023 0x37c079852d094a 0x17c071811f0092)) (q (w 0x1a4c02c89f70f8e 0x4442c8003025e 0x6c26f81d910ba 0x58c19983048023) (w 0x1db427d81750d0a 0x5408b805500a6 0x25340aa869300ae 0x5e09785090b46))))) (q (q (q (q (w 0x60c1b987010b8d 0x16400f8a3f09fa 0x4bc284869300ae 0x20c001401b8006) (w 0x55419e80170036 0x168c4a6812f0a12 0x14ba00ec0110006 0x13ec135868502f2)) (q (w 0x154029801702e6 0x5543498057002a 0x168c4a6812f0a12 0x1af429b80030022) (w 0x219c4328697003a 0xbc0b9401580b2 0x5400d800f801e 0x1a5c00e86bd0a6e))) (q (q (w 0x15c02c886710ca 0x1a4c097850902aa 0x4400185a3129a 0x15bc178885e802b) (w 0x28fc68d878707ae 0x1644338017003e 0x55400a8563001e 0x1424097869300ae)) (q (w 0xc00885a3129a 0x253409781ce802f 0x6e00180110b46 0x296c1ff86c908b9) (w 0x287c0b4840d0306 0x6c00f8a3f01ba 0x542b1800f002e 0x4bc349805702aa)))) (q (q (q (w 0x4428485a3129a 0x188c008400f8006 0x3fc079801f0006 0x22007c003001e) (w 0x2612007c00f0c16 0x3b407280051afa 0xc09b81b30126 0x18e410b8009004a)) (q (w 0x1a744c382f1009e 0x3a002c581145a 0x2222007c00303b6 0xd2008c00f0016) (w 0x130400182c113ee 0x56007889f0022 0xebc3d980f319ad 0x107a00bc00f0006))) (q (q (w 0x5c00dc3cd1246 0x1734001860d0f62 0x5941028004802f 0x540f7807d002e) (w 0xc3c16080351136 0x192c1ae80030346 0x3c44f80110982 0x442608000800b)) (q (w 0x2222002c00f000a 0xb04005800d0032 0x1600780050006 0x142d1810310b5) (w 0x1e2a002c00f0006 0x1ec41438cd70036 0x2f40d680bf0b9a 0x146c30689e903f6)))))) (q (q (q (q (q (w 0x22540c485790e76 0x140038893001a 0x2c0f98003061e 0x224c2a381ef001e) (w 0x2c00280070312 0x27dc3e54011801e 0x22542d186ff00fa 0xc3c0028007001a)) (q (w 0xc007800b03e6 0x293a008c0110d62 0xc3c53182870f16 0x7cc18788f30292) (w 0x444a3800f0582 0x1400380030016 0x227a001c0090c16 0xeaa002c003019e))) (q (q (w 0xc432800509be 0x13042938534800b 0x1600180050096 0xc22a81df01e9) (w 0xc16587e8800f 0xc0878c5e8013 0xc29387e08017 0x281442d400f8026)) (q (w 0x46001810f0a4e 0x218400582b510b9 0x14008800f0a4e 0xc1fc40058006) (w 0x3e00182ea8017 0x77a008c003057d 0xc46f40138006 0x5e00180ba802b)))) (q (q (q (w 0x115200cc0030889 0xc24f401b8006 0x8600185f8803b 0x322011c0030685) (w 0xc14f40258006 0xa600180b6804f 0xaa016c00301f1 0xc185402b8006)) (q (w 0xc6001810a805f 0x75a01ac00300b9 0xc164403b8006 0xfe0018308807b) (w 0xfd2020c00302dd 0xc06d40438006 0x11e0018126808b 0x2282001c003006d))) (q (q (w 0x343fa4037801a 0x35e4599837e8093 0x18e4303869718ca 0x74016801e8097) (w 0x11c01f80430022 0x1400d864a805b 0xd200dc02d0076 0xa9c0f6821d0e4a)) (q (w 0xec0028859002e 0x5e01f80430082 0x216c45082611359 0xd2c67c88a2806b) (w 0x140064035806a 0xcf401380348077 0xfc02180df0082 0x14016801b06ae))))) (q (q (q (q (w 0x14050803b002e 0xab200bc017005a 0x44010802f01ae 0xc4007401b8d26) (w 0xc4c459400f8026 0x140398017004e 0xc4c3f6400d801a 0x3a009c017004e)) (q (w 0xf43f3400f8022 0x8a010c00510b2 0x8401e885d06f2 0x1c1bc80288047) (w 0x8401187e10fd6 0xda4170801a800f 0xbc001804510be 0xe3498027007a))) (q (q (w 0x2ccc3158585130d 0x319434b816103c6 0xf04303863905fa 0x1f843f680250016) (w 0xe434980070006 0x5c01380110012 0x18240f940038366 0x137c009803d10be)) (q (w 0x8400b8027000a 0x76401e8048800f 0x1c0018007000a 0x4cc00e801e8007) (w 0xac09886930032 0x2224003c0250016 0x26008800510b2 0x4e43680c5112d)))) (q (q (q (w 0x5c42a80c510b9 0x5c0088013000e 0x4e00480030072 0xf143e380330651) (w 0x5c05a862f0f82 0x3c21685630d26 0x219400b860b002a 0x217a007c011000e)) (q (w 0x5c01388550096 0x14000800f000e 0x2400980390022 0x2c39d40018006) (w 0x223442c82a30c12 0x189400b8027000a 0xfda001c001002e 0x5c013851d0c12))) (q (w 0xd8400284df0016 0x1400084df0006 0xdc00381d88003 0x3400280010022) (w 0x50002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h56 h58 h59 h60 h64 h78 h91 h100 h114 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3988 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u100 Z1849 100),Z2646⟩,⟨⟨Z181,Z4099,Z181,Z181⟩,(R u21 Z1142 21),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨(R u78 Z497 78),(R u91 Z1391 91),Z2250,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u15 Z729 15),Z1634,(R u15 Z2392 15),Z3661⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,Z1038,(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,(R u56 Z1195 56),(R u100 Z2055 100),Z3129⟩,⟨(R u15 Z525 15),(R u21 Z1452 21),(R u37 Z2287 37),Z3412⟩,⟨(R u78 Z814 78),Z1654,(R Z2432 u79 79),Z3765⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R u56 Z2815 56)⟩,⟨Z404,(R u121 Z1268 121),Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,Z2341,Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1735 u36 36) u50 50),Z2484,Z3899⟩⟩,⟨⟨⟨Z139,(R Z4073 u32 32),Z139,Z139⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z462,Z1328,Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z654 78),Z1544,(R u78 Z2370 78),Z3602⟩,⟨Z930,(R Z1788 u36 36),Z2600,(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3995,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R u100 Z1859 100),(R u60 Z2656 60)⟩,⟨⟨(R u100 Z186 100),Z4114,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1157 85),(R u56 Z2021 56),(R u121 Z3036 121)⟩,⟨Z501,(R u91 Z1422 91),Z2256,Z3319⟩,⟨(R u15 Z736 15),Z1639,Z2399,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4019 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u56 Z2767 56)⟩,⟨⟨Z359,Z4139,Z359,Z359⟩,Z1216,(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨Z542,(R u21 Z1462 21),(R u101 Z2310 101),Z3428⟩,⟨(R u78 Z818 78),Z1658,Z2444,Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1069 85),(R u37 Z1913 37),Z2850⟩,⟨(R u1 Z414 1),(R u121 Z1280 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3199⟩,⟨Z592,(R u78 Z1529 78),(R Z2353 u14 14),Z3519⟩,⟨Z897,(R u114 (R u100 Z1752 100) 114),Z2488,Z3905⟩⟩,⟨⟨⟨Z152,Z4081,Z152,Z152⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨Z474,(R Z1338 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u78 Z705 78),Z1553,(R u78 Z2374 78),Z3609⟩,⟨(R Z957 u27 27),(R u100 Z1799 100),(R (R Z2615 u59 59) u179 179),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1866 100),(R u100 Z2683 100)⟩,⟨⟨Z285,Z4119,Z285,Z285⟩,(R u85 Z1167 85),(R u56 Z2031 56),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z505,(R u91 Z1428 91),(R u100 Z2264 100),Z3325⟩,⟨(R (R u15 Z748 15) u143 143),Z1643,Z2409,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u114 Z2797 114)⟩,⟨⟨Z372,Z4152,Z372,Z372⟩,Z1225,Z2086,Z3158⟩,⟨(R u91 Z554 91),(R u85 Z1482 85),(R u101 Z2317 101),Z3471⟩,⟨Z823,(R u37 (R u1 Z1677 1) 37),(R (R Z2459 u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R Z2856 u120 120)⟩,⟨(R u65 Z440 65),Z1296,Z2152,(R Z3207 u122 122)⟩,⟨Z603,(R u78 Z1536 78),(R u78 Z2359 78),Z3525⟩,⟨Z921,Z1756,(R u114 Z2583 114),Z3911⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4085,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1128,(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z481 u14 14),(R u91 Z1373 91),Z2204,Z3261⟩,⟨(R u78 Z718 78),(R u91 Z1580 91),Z2383,Z3635⟩,⟨Z969,Z1809,(R (R Z2620 u59 59) u179 179),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u100 Z1870 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u78 Z293 78),Z4126,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1182,Z2046,(R u57 Z3111 57)⟩,⟨Z516,Z1437,(R u37 Z2278 37),Z3351⟩,⟨(R u15 Z784 15),Z1650,Z2416,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56)⟩,⟨⟨Z400,Z4160,Z400,Z400⟩,(R u57 Z1242 57),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z566,(R u85 Z1493 85),Z2330,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2465,Z3870⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4068 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R u56 Z2869 56)⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3231⟩,⟨Z615,(R u78 Z1540 78),Z2366,Z3560⟩,⟨(R u114 Z925 114),Z1782,(R (R u114 Z2591 114) u122 122),Z3920⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4091,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨(R u78 Z491 78),(R u91 Z1387 91),Z2219,Z3294⟩,⟨(R u78 Z723 78),Z1588,Z2388,Z3644⟩,⟨(R u91 Z979 91),(R u100 Z1845 100),Z2641,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,(R u100 Z1853 100),Z2647⟩,⟨⟨(R u100 Z182 100),Z4100,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1144 21),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨(R u78 Z498 78),(R u91 Z1392 91),(R u100 Z2251 100),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u15 Z730 15),Z1635,Z2394,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4134,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u56 Z1201 56),(R Z2061 u120 120),(R u121 Z3132 121)⟩,⟨(R u15 Z530 15),(R u21 Z1455 21),(R Z2299 u173 173),Z3415⟩,⟨(R u78 Z815 78),Z1655,Z2435,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4037,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z2823⟩,⟨Z405,(R u121 Z1271 121),Z2135,Z3186⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u32 32),Z2343,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1749 100),Z2485,Z3900⟩⟩,⟨⟨⟨Z141,(R Z4074 u32 32),Z141,Z141⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z463,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨(R (R Z670 u69 69) u79 79),(R u78 Z1545 78),(R u78 Z2371 78),Z3603⟩,⟨Z936,(R u100 Z1796 100),Z2606,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1005,(R u100 Z1861 100),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u100 Z187 100),Z4115,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1158 85),(R u56 Z2025 56),(R u121 Z3037 121)⟩,⟨(R u78 Z502 78),(R u91 Z1423 91),(R u100 Z2258 100),Z3321⟩,⟨(R u15 Z743 15),Z1640,(R u15 Z2400 15),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),(R u101 Z1891 101),(R u56 Z2768 56)⟩,⟨⟨Z360,Z4140,Z360,Z360⟩,Z1219,(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨(R u91 Z546 91),(R u21 Z1467 21),(R u101 Z2311 101),Z3445⟩,⟨(R u78 Z819 78),Z1659,Z2450,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u37 Z1914 37),(R Z2853 u120 120)⟩,⟨(R u1 Z420 1),Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3204⟩,⟨Z595,Z1530,(R Z2354 u14 14),Z3521⟩,⟨(R Z906 u50 50),(R u100 Z1753 100),(R Z2511 u50 50),Z3907⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨Z475,(R Z1339 u122 122),Z2200,Z3258⟩,⟨(R u78 Z706 78),(R u15 Z1569 15),(R u78 Z2375 78),Z3610⟩,⟨(R Z962 u27 27),(R u100 Z1800 100),(R (R Z2616 u59 59) u179 179),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1867 100),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨(R u78 Z287 78),Z4122,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),(R Z2033 u36 36),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z509,Z1431,(R u100 Z2267 100),Z3326⟩,⟨(R (R u15 Z749 15) u143 143),Z1646,Z2411,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u114 Z2798 114)⟩,⟨⟨Z373,Z4153,Z373,Z373⟩,(R Z1230 u120 120),(R u121 Z2093 121),Z3167⟩,⟨(R u91 Z558 91),(R u85 Z1487 85),(R u101 Z2320 101),Z3475⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R u56 Z2860 56)⟩,⟨(R u65 Z441 65),Z1305,Z2156,(R Z3209 u122 122)⟩,⟨Z612,Z1537,Z2361,Z3545⟩,⟨(R u114 Z922 114),(R u114 Z1757 114),(R u114 Z2586 114),Z3913⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4086,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1129,(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨(R u78 Z486 78),(R u91 Z1375 91),Z2214,Z3262⟩,⟨(R u78 Z719 78),Z1583,Z2385,Z3637⟩,⟨(R u91 Z970 91),Z1810,Z2627,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R u100 Z2048 100),(R u57 Z3112 57)⟩,⟨(R u15 Z517 15),(R Z1446 u124 124),(R u37 Z2281 37),Z3375⟩,⟨(R u15 Z786 15),Z1651,Z2420,Z3747⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z1905,(R u56 Z2812 56)⟩,⟨⟨Z401,Z4161,Z401,Z401⟩,(R u57 Z1245 57),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z567,Z1496,Z2332,Z3496⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2477,Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4069 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u56 Z2875 56)⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2168 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z616,Z1541,Z2367,Z3598⟩,⟨(R u114 Z927 114),Z1784,(R (R u114 Z2592 114) u122 122),Z3921⟩⟩,⟨⟨⟨Z178,Z4092,Z178,Z178⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨(R u78 Z492 78),(R u91 Z1388 91),Z2220,Z3300⟩,⟨(R u15 Z725 15),(R u91 Z1592 91),(R u15 Z2389 15),Z3645⟩,⟨(R u91 Z980 91),(R u100 Z1846 100),Z2642,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3991,(R u1 Z6 1),(R u1 Z6 1)⟩,Z992,(R u100 Z1854 100),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u100 Z183 100),Z4101,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1154 u151 151),Z2011,(R u121 Z2944 121)⟩,⟨Z499,(R u91 Z1393 91),Z2253,Z3317⟩,⟨(R u15 Z731 15),Z1636,(R u15 Z2395 15),Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4135,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1203 u32 32),Z2064,(R u121 Z3137 121)⟩,⟨(R Z536 u27 27),(R u21 Z1456 21),(R u101 Z2304 101),Z3417⟩,⟨(R u78 Z816 78),Z1656,Z2437,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2824⟩,⟨Z406,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3187⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),Z2346,Z3506⟩,⟨Z883,(R u114 (R u100 Z1750 100) 114),Z2486,Z3901⟩⟩,⟨⟨⟨Z146,(R Z4077 u32 32),Z146,Z146⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨Z469,(R Z1336 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u78 Z698 78),(R u78 Z1546 78),Z2372,Z3604⟩,⟨Z943,(R u100 Z1797 100),Z2610,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1864 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4117,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1159 85),Z2026,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u78 Z503 78),(R u91 Z1425 91),(R u100 Z2260 100),Z3322⟩,⟨(R (R u15 Z745 15) u143 143),Z1641,(R u15 Z2401 15),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1892 101),(R Z2778 u50 50)⟩,⟨⟨Z370,Z4148,Z370,Z370⟩,Z1220,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨Z547,(R u85 Z1475 85),(R u101 Z2313 101),Z3446⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R Z2854 u120 120)⟩,⟨(R Z429 u137 137),Z1293,Z2147,(R Z3205 u122 122)⟩,⟨Z598,(R u78 Z1532 78),Z2356,Z3522⟩,⟨(R Z908 u50 50),(R u114 (R u100 Z1754 100) 114),(R u121 (R u114 Z2516 114) 121),Z3908⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨Z479,(R Z1340 u122 122),Z2201,Z3259⟩,⟨(R u78 Z708 78),(R u15 Z1573 15),Z2376,Z3613⟩,⟨(R u91 Z967 91),(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u100 Z1868 100),Z2700⟩,⟨⟨(R u78 Z288 78),Z4123,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1170 85),(R u100 Z2042 100),Z3105⟩,⟨Z512,Z1432,(R Z2272 u124 124),Z3327⟩,⟨Z777,Z1647,Z2413,Z3699⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),(R u101 Z1898 101),(R Z2803 u120 120)⟩,⟨⟨(R Z376 u136 136),Z4158,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1231 u120 120),(R u121 Z2096 121),Z3168⟩,⟨(R Z560 u79 79),(R u85 Z1488 85),Z2325,Z3488⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4065 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u56 Z2862 56)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨Z613,(R u78 Z1538 78),(R u78 Z2362 78),Z3546⟩,⟨Z923,(R u114 Z1758 114),(R (R u114 Z2588 114) u122 122),Z3916⟩⟩,⟨⟨⟨Z175,Z4089,Z175,Z175⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨Z488,(R u91 Z1381 91),Z2217,Z3263⟩,⟨(R u78 Z720 78),(R u91 Z1584 91),(R u15 Z2386 15),Z3639⟩,⟨(R u91 Z971 91),Z1811,Z2629,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1036,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u15 Z308 15),Z4128,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u56 Z1189 56),(R u100 Z2050 100),(R u57 Z3117 57)⟩,⟨(R u15 Z519 15),Z1447,(R u37 Z2284 37),Z3384⟩,⟨Z795,Z1652,Z2425,Z3749⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4033,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u56 Z2813 56)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,(R Z1256 u27 27),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z570,Z1500,Z2335,Z3498⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2482,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1102 u150 150),Z1957,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z455,Z1322,(R Z2169 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z617,(R u78 Z1542 78),(R u78 Z2368 78),Z3599⟩,⟨(R u114 Z928 114),Z1785,(R (R u114 Z2593 114) u122 122),Z3922⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨Z495,(R u91 Z1389 91),Z2221,Z3306⟩,⟨(R u15 Z727 15),(R u91 Z1597 91),Z2390,Z3649⟩,⟨(R u91 Z982 91),(R u100 Z1847 100),Z2644,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,(R u100 Z1858 100),(R u56 Z2654 56)⟩,⟨⟨(R u100 Z185 100),Z4102,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1156 85),(R u56 Z2019 56),(R (R u121 Z2945 121) u122 122)⟩,⟨Z500,(R u91 Z1421 91),(R u100 Z2254 100),Z3318⟩,⟨(R u15 Z734 15),Z1637,(R u15 Z2398 15),Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R u101 Z1889 101),Z2753⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,Z1213,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨(R u91 Z541 91),(R u21 Z1458 21),(R u101 Z2307 101),Z3418⟩,⟨(R u78 Z817 78),Z1657,Z2439,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u37 Z1912 37),Z2849⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3198⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1527,(R Z2351 u14 14),Z3517⟩,⟨Z894,(R u100 Z1751 100),Z2487,(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z149,(R Z4078 u32 32),Z149,Z149⟩,(R u85 Z1108 85),(R u37 Z1962 37),(R u57 Z2924 57)⟩,⟨Z473,(R Z1337 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3252⟩,⟨(R u78 Z700 78),Z1548,(R u78 Z2373 78),Z3608⟩,⟨Z946,(R u100 Z1798 100),Z2613,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1865 100),(R u114 Z2677 114)⟩,⟨⟨(R u78 Z284 78),Z4118,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1166 85),(R u56 Z2027 56),(R u121 Z3039 121)⟩,⟨(R u78 Z504 78),(R u91 Z1426 91),Z2262,Z3323⟩,⟨(R (R u15 Z746 15) u143 143),Z1642,(R u15 Z2402 15),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1048 21),(R u101 Z1894 101),(R u114 Z2796 114)⟩,⟨⟨Z371,Z4149,Z371,Z371⟩,Z1222,(R u57 Z2080 57),Z3155⟩,⟨(R u91 Z548 91),(R u85 Z1481 85),(R u101 Z2316 101),Z3449⟩,⟨Z822,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u101 Z1933 101),(R Z2855 u120 120)⟩,⟨(R u65 Z434 65),Z1294,Z2150,(R Z3206 u122 122)⟩,⟨Z602,Z1533,Z2358,Z3524⟩,⟨Z920,(R u114 Z1755 114),(R u114 Z2571 114),Z3909⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4084,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨(R Z480 u14 14),(R u91 Z1372 91),Z2203,Z3260⟩,⟨(R u78 Z715 78),(R (R Z1575 u27 27) u32 32),Z2382,Z3632⟩,⟨Z968,Z1808,(R (R Z2619 u59 59) u179 179),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u100 Z1869 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u78 Z291 78),Z4124,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1171 85),(R u100 Z2044 100),(R u57 Z3106 57)⟩,⟨(R u15 Z513 15),Z1434,Z2276,Z3328⟩,⟨(R u15 Z782 15),Z1649,Z2414,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),(R u101 Z1901 101),Z2806⟩,⟨⟨(R Z377 u136 136),Z4159,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1235,(R u121 Z2100 121),Z3178⟩,⟨Z565,(R u85 Z1490 85),Z2329,Z3493⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2462,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4066 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u56 Z2863 56)⟩,⟨(R u65 Z446 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2166 u122 122),Z3211⟩,⟨Z614,Z1539,(R u78 Z2365 78),Z3559⟩,⟨(R u114 Z924 114),Z1765,(R (R u114 Z2589 114) u122 122),Z3917⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4090,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨Z489,(R u91 Z1384 91),Z2218,Z3293⟩,⟨(R u78 Z722 78),(R u91 Z1586 91),Z2387,Z3641⟩,⟨Z972,Z1817,Z2639,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z323 u5 5),Z4131,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1194,Z2052,(R u57 Z3118 57)⟩,⟨Z521,(R u21 Z1449 21),(R u37 Z2285 37),Z3385⟩,⟨(R (R Z803 u14 14) u32 32),Z1653,(R Z2430 u79 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4035 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u56 Z2814 56)⟩,⟨Z403,(R u121 (R u91 Z1265 91) 121),Z2112,(R (R Z3183 u58 58) u190 190)⟩,⟨Z576,Z1507,Z2340,Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),Z1730,Z2483,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4072 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z1958,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z459,Z1325,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z643 u5 5) u14 14),(R u78 Z1543 78),Z2369,Z3601⟩,⟨(R u114 Z929 114),(R Z1787 u36 36),Z2594,Z3923⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4094,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨(R u78 Z496 78),(R u91 Z1390 91),Z2222,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u15 Z728 15),(R Z1603 u79 79),(R u15 Z2391 15),Z3651⟩,⟨Z985,(R u100 Z1848 100),Z2645,(R Z3987 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
