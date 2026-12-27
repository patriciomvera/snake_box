import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 57349) (lf 16174686353) (lf 1567320846287716428) (lf 17249067257)) (node (lf 11745222791) (lf 12685058221) (lf 55531914428452) (lf 3260721)) (node (lf 6509830161) (lf 5436399685) (lf 1080994217999302828) (lf 125353990062096)) (node (lf 1044931881915957384) (lf 123709085573265) (lf 17114800375) (lf 139653412798566))) (node (node (lf 9463472261) (lf 33538661834773) (lf 69825364418639) (lf 3187075)) (node (lf 12013707411) (lf 1564847) (lf 60480052543526) (lf 3342661)) (node (lf 10773348927599370608644) (lf 6241787981) (lf 140203907735759) (lf 2080894)) (node (lf 11879686309) (lf 1728659) (lf 140754200363224) (lf 11879686309))) (node (node (lf 13355786375) (lf 34088551858214) (lf 140202699579599) (lf 3277077)) (node (lf 5838921751) (lf 17248526513) (lf 132506789404841) (lf 3178845)) (node (lf 56628540153895) (lf 6376005711) (lf 62129789829168) (lf 136351522422836)) (node (lf 7449600047) (lf 52232641372183) (lf 68727732019293) (lf 7449600047))) (node (node (lf 2751602697) (lf 4501284810151336230938) (lf 9445746397716005191840) (lf 3309861)) (node (lf 1476558856) (lf 1630279) (lf 68727060930605) (lf 3162479)) (node (lf 127005875298439) (lf 16040714383) (lf 1007667) (lf 138552827412566)) (node (lf 62125695672361) (lf 136354476007638) (lf 69827176415294) (lf 62125695672361)))) (node (node (node (lf 1106053) (lf 3959857203) (lf 15101305037) (lf 141304224751857)) (node (lf 44533509529617) (lf 1135011022429913260) (lf 130307497435301) (lf 3244349)) (node (lf 1843361) (lf 43985163288584) (lf 62129856897103) (lf 138548129792016)) (node (lf 163831125229612) (lf 132505178579089) (lf 17114783975) (lf 138555109113976))) (node (node (lf 11074183301) (lf 32988906012692) (lf 123710025195735) (lf 3260675)) (node (lf 1220629) (lf 140200551866551) (lf 128108608413863) (lf 3293511)) (node (lf 125906229469349) (lf 7315628109) (lf 140203773452463) (lf 123156577386536)) (node (lf 15906218149) (lf 14161584277) (lf 8389615675) (lf 15906218149))) (node (node (lf 11208417415) (lf 100617327796375) (lf 9371954918371161194702) (lf 3293463)) (node (lf 12282159251) (lf 140750240579744) (lf 136904835899561) (lf 3293535)) (node (lf 56628540137479) (lf 5302181903) (lf 132507192107241) (lf 123157516910646)) (node (lf 11879702671) (lf 51682885550102) (lf 68727664771132) (lf 11879702671))) (node (node (lf 92918464454791) (lf 12550824091) (lf 1859683) (lf 3227943)) (node (lf 155037179789339) (lf 5839052807) (lf 13429788193594314162220) (lf 3285391)) (node (lf 26940786663461) (lf 7583965263) (lf 67076786634802) (lf 131956428636256)) (node (lf 11879702697) (lf 8255152219) (lf 9445881521099734106334) (lf 11879702697)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 1135030266232520908) (lf 17249050865)) (node (lf 7674638256168252850312) (lf 1432179320012849198) (lf 1062975421309026468) (lf 3211583)) (node (lf 55528357437477) (lf 745549) (lf 69826438291535) (lf 1490998)) (node (lf 12483674284) (lf 1080987069898653840) (lf 16577781943) (lf 12483674284))) (node (node (lf 2617319431) (lf 103366241173652) (lf 140202833862871) (lf 3350935)) (node (lf 12147925139) (lf 17114325175) (lf 8781695141208057757862) (lf 3244363)) (node (lf 810742502202318980) (lf 15906513101) (lf 1144046262788145326) (lf 136350717116456)) (node (lf 1433647) (lf 14832672917) (lf 17114833147) (lf 1433647))) (node (node (lf 1122313) (lf 1107986125593821334) (lf 53332689952801) (lf 3178785)) (node (lf 14429642887) (lf 1613893) (lf 1117020816129425576) (lf 3228003)) (node (lf 100617059377319) (lf 14027448519) (lf 141303419314385) (lf 136351656640566)) (node (lf 16040452263) (lf 9076798002144061571222) (lf 1153060609606779068) (lf 16040452263))) (node (node (lf 1207006484530044932) (lf 68723570860085) (lf 15436906723) (lf 3195179)) (node (lf 12819112087) (lf 12027736550504854511622) (lf 132507057823917) (lf 3187075)) (node (lf 26391030841380) (lf 7583965261) (lf 2023603) (lf 126459138850916)) (node (lf 16174686383) (lf 6376087579) (lf 9445881518900173848766) (lf 16174686383)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 53332690001999) (lf 17249018081)) (node (lf 5570207763) (lf 17114325179) (lf 61029808365607) (lf 3350935)) (node (lf 55528894341157) (lf 1794253) (lf 13503584176538181550126) (lf 1884262)) (node (lf 7315267629) (lf 6107586579) (lf 1153058410315186392) (lf 7315267629))) (node (node (lf 4764917767) (lf 1499191) (lf 17114603743) (lf 3211535)) (node (lf 3691175955) (lf 12819243169) (lf 132506789404901) (lf 3162451)) (node (lf 30239724216359) (lf 15906611405) (lf 62129856946225) (lf 123157382692916)) (node (lf 4228243495) (lf 120960373522580) (lf 17114816699) (lf 4228243495))) (node (node (lf 2751537159) (lf 4094124083) (lf 53332622835744) (lf 3326241)) (node (lf 1543675913) (lf 15369609413) (lf 68727060930661) (lf 3244397)) (node (lf 127005875314855) (lf 14966972615) (lf 9445818464106941382832) (lf 125358687682646)) (node (lf 1450033) (lf 15101272279) (lf 69827243663423) (lf 1450033))) (node (node (lf 9731956871) (lf 1423205656064065580) (lf 55531981545509) (lf 3326251)) (node (lf 999903581619568782) (lf 127008023044231) (lf 139104127590605) (lf 98965710602256)) (node (lf 792726454291169416) (lf 6510223377) (lf 1859795) (lf 139653278580836)) (node (lf 11879686289) (lf 1810525) (lf 141304359002337) (lf 11879686289))))) (node (node (node (node (lf 155653) (lf 8855234388183685070992) (lf 15101305051) (lf 141304358904033)) (node (lf 113811198697607) (lf 16980091061) (lf 59380406452260) (lf 3309873)) (node (lf 158336117121040) (lf 5436399625) (lf 1135039063399170220) (lf 126453501706256)) (node (lf 1044931881915941000) (lf 132505178595473) (lf 16712130791) (lf 136355548954736))) (node (node (lf 11074084997) (lf 29140480991253) (lf 12913153249393756520526) (lf 3195139)) (node (lf 10403111059) (lf 17114325167) (lf 56631426072614) (lf 3162439)) (node (lf 99517413531813) (lf 7315529805) (lf 140203907735727) (lf 98967321215016)) (node (lf 12685025453) (lf 14698602707) (lf 2056315) (lf 12685025453))) (node (node (lf 10134610055) (lf 34088551858198) (lf 14967038159) (lf 3162391)) (node (lf 47832446984211) (lf 17248526497) (lf 136904835915945) (lf 3277149)) (node (lf 56627600613383) (lf 7449747535) (lf 508967238280806448) (lf 138550545711156)) (node (lf 4058562945784431820814) (lf 51682885648454) (lf 68726792364093) (lf 4058562945784431820814))) (node (node (lf 139273) (lf 12819341499) (lf 9445746397716005126304) (lf 3326245)) (node (lf 2147663880) (lf 5839118407) (lf 68726792429645) (lf 3211631)) (node (lf 819750800968704134) (lf 8781650092566125265038) (lf 811091) (lf 139652339056726)) (node (lf 62125695639569) (lf 1794139) (lf 69826371108926) (lf 62125695639569)))) (node (node (node (lf 1204357) (lf 3557187603) (lf 16980386013) (lf 141304224751841)) (node (lf 2951623176328392572936) (lf 1564735) (lf 1062977070778040516) (lf 3277117)) (node (lf 15100813457) (lf 4698177544) (lf 62129856897071) (lf 139647641436176)) (node (lf 1433773) (lf 1080987069898670284) (lf 17114783959) (lf 139654620758136))) (node (node (lf 13221666949) (lf 29140413874196) (lf 140202833862875) (lf 3293443)) (node (lf 3556941843) (lf 17114325179) (lf 131407143297191) (lf 3342663)) (node (lf 125905424130181) (lf 6241755149) (lf 131407143362735) (lf 125355600674856)) (node (lf 12684992653) (lf 14832836805) (lf 8523833435) (lf 12684992653))) (node (node (lf 13355901063) (lf 855784546461073558) (lf 1843297) (lf 3195163)) (node (lf 14429642899) (lf 1153025970829394080) (lf 136905372803241) (lf 3318163)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 132507192107185) (lf 125356540198966)) (node (lf 16040468655) (lf 119311441649815) (lf 68726725247036) (lf 16040468655))) (node (node (lf 92918464454789) (lf 16845856923) (lf 6913040483) (lf 3309863)) (node (lf 12550627475) (lf 6912794631) (lf 13429788191944442740780) (lf 3309935)) (node (lf 22542605918217) (lf 62128917192783) (lf 2056439) (lf 136354475212896)) (node (lf 97318524493969) (lf 6241869851) (lf 9445881521099734106302) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 1826911) (lf 17249050849)) (node (lf 7674638256168252833928) (lf 1432213954964701230) (lf 1062977070777794724) (lf 3277119)) (node (lf 29139809902597) (lf 745551) (lf 69826438291503) (lf 1753174)) (node (lf 1417261) (lf 1728595) (lf 16577650871) (lf 1417261))) (node (node (lf 4764803079) (lf 99517749035156) (lf 15101321431) (lf 3178765)) (node (lf 12147925125) (lf 17114325167) (lf 9076843046387410583718) (lf 3260747)) (node (lf 1026915284316102788) (lf 14027432077) (lf 1144045712428351662) (lf 138549740404776)) (node (lf 3288719399) (lf 120960776290500) (lf 16980599003) (lf 3288719399))) (node (node (lf 1140924423) (lf 1107989974220062870) (lf 53332555735073) (lf 3211553)) (node (lf 14429905047) (lf 6778626117) (lf 1117024664621465768) (lf 3309923)) (node (lf 96218610196615) (lf 14966989007) (lf 9445818464107210014928) (lf 138550679928886)) (node (lf 16040583343) (lf 9076770979996205891734) (lf 1139548160517701820) (lf 16040583343))) (node (node (lf 95117487743109) (lf 68723570810925) (lf 1876069) (lf 3244331)) (node (lf 14966595735) (lf 127008023109831) (lf 139104396091597) (lf 3219847)) (node (lf 22542538801160) (lf 5436448785) (lf 2056419) (lf 131956697071716)) (node (lf 11879686313) (lf 4501428942933745877018) (lf 9408965512754617893054) (lf 11879686313)))) (node (node (node (lf 4630683653) (lf 12550824083) (lf 69825498701911) (lf 17248952545)) (node (lf 5570224147) (lf 12819292335) (lf 56631493189671) (lf 3178821)) (node (lf 55528894275589) (lf 1794255) (lf 140203907735783) (lf 1966192)) (node (lf 4094009381) (lf 1522266157846519826) (lf 140754200477928) (lf 4094009381))) (node (node (lf 4765048839) (lf 34638307680279) (lf 140202699612375) (lf 3178773)) (node (lf 5838659603) (lf 17248542897) (lf 136904835916005) (lf 3227987)) (node (lf 25841275035655) (lf 14832738445) (lf 62129856716849) (lf 125356405981236)) (node (lf 3154436111) (lf 120960776175764) (lf 16846119099) (lf 3154436111))) (node (node (lf 1140924421) (lf 4094124059) (lf 53332488618016) (lf 3178789)) (node (lf 2214780937) (lf 13758931077) (lf 62129722662989) (lf 3260781)) (node (lf 127004935774343) (lf 16040714439) (lf 9445818463007429755056) (lf 126458199326806)) (node (lf 26941189333009) (lf 16711885015) (lf 69826438225983) (lf 26941189333009))) (node (node (lf 11745239183) (lf 12685107381) (lf 59930162274341) (lf 3178801)) (node (lf 999903581619536014) (lf 117661570228358) (lf 139104127590573) (lf 100065222246416)) (node (lf 1044931881915957412) (lf 7583965201) (lf 1859763) (lf 131956831289446)) (node (lf 16174686381) (lf 68725987057755) (lf 17249067261) (lf 16174686381))))) (node (node (node (node (lf 155655) (lf 1466419) (lf 139103322218715) (lf 17249067249)) (node (lf 13892968591) (lf 16980091053) (lf 130307766132933) (lf 3326257)) (node (lf 1319057) (lf 5436383241) (lf 1957999) (lf 131951059927056)) (node (lf 483373) (lf 132506252353741) (lf 16712130775) (lf 138554572243056))) (node (node (lf 13221568645) (lf 33538661720085) (lf 12913288357932669026382) (lf 3227907)) (node (lf 12013723795) (lf 2089151) (lf 60480052314150) (lf 3211591)) (node (lf 125905692598437) (lf 6241755205) (lf 132507191861423) (lf 100066832859176)) (node (lf 15906250925) (lf 14430134419) (lf 8523849851) (lf 15906250925))) (node (node (lf 11208351879) (lf 30239925518358) (lf 17114587351) (lf 3227927)) (node (lf 47832446984199) (lf 104466222547104) (lf 136905372803301) (lf 3293533)) (node (lf 30239724199943) (lf 6375989319) (lf 62129789599792) (lf 139650057355316)) (node (lf 11879702695) (lf 51682885648406) (lf 68727664902236) (lf 11879702695))) (node (node (lf 2751602697) (lf 16845873339) (lf 9445746397715736690848) (lf 3162407)) (node (lf 2147647496) (lf 6912860231) (lf 68726792429613) (lf 3244399)) (node (lf 1035927981531652230) (lf 1712209) (lf 811059) (lf 125359358771296)) (node (lf 11215841098488869093392) (lf 6376104027) (lf 141304358887615) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 139103322218701) (lf 17249050873)) (node (lf 6493974569610265067656) (lf 69823216705591) (lf 1062977070778040484) (lf 3309885)) (node (lf 1351717) (lf 5369282568) (lf 69826572574799) (lf 1376296)) (node (lf 1532077) (lf 1080978823360118928) (lf 17114783927) (lf 139654889193596))) (node (node (lf 13221798021) (lf 32988905898004) (lf 15101321435) (lf 3318163)) (node (lf 3556941829) (lf 12819292335) (lf 9076870068535266394310) (lf 3162443)) (node (lf 125906229502117) (lf 14027432133) (lf 140203773255855) (lf 126455112319016)) (node (lf 15906349229) (lf 14832836757) (lf 8523833403) (lf 15906349229))) (node (node (lf 13356032135) (lf 1107989974220161190) (lf 53332690051153) (lf 3244315)) (node (lf 118209782145171) (lf 140750240481440) (lf 1117024664621465828) (lf 3162467)) (node (lf 10847144907794660253702) (lf 7449731087) (lf 132507192074417) (lf 126456051843126)) (node (lf 12819226791) (lf 9076798002144061571270) (lf 1153060609606910172) (lf 12819226791))) (node (node (lf 79174032212100) (lf 9224227824150620029082) (lf 194620404039779) (lf 3326247)) (node (lf 119859250946194) (lf 56630687948871) (lf 139104396091621) (lf 3342703)) (node (lf 26940786663433) (lf 53331750412305) (lf 2023651) (lf 138553498501216)) (node (lf 132503030849705) (lf 6376087635) (lf 9445881521099733975230) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 12148170899) (lf 53332690034775) (lf 141303956250849)) (node (lf 1543675923) (lf 12819325111) (lf 1892455) (lf 3309887)) (node (lf 55528894308389) (lf 181425459019852) (lf 13503521126143398363182) (lf 1835104)) (node (lf 3288703013) (lf 6107619411) (lf 2039929) (lf 3288703013))) (node (node (lf 1543626759) (lf 846776247694688404) (lf 140202833862863) (lf 3195149)) (node (lf 98966046916740) (lf 12819341489) (lf 9076870068535266164902) (lf 3293515)) (node (lf 1026919682631049348) (lf 14832738501) (lf 1974385) (lf 139649252048936)) (node (lf 4228259887) (lf 120960776290452) (lf 16980598971) (lf 4228259887))) (node (node (lf 2751537159) (lf 9076653868811560468630) (lf 53332622934096) (lf 3244321)) (node (lf 118209782145159) (lf 6778560517) (lf 1117024664621449384) (lf 3178861)) (node (lf 127005338443943) (lf 16040730831) (lf 9445818464107210014896) (lf 139650191573046)) (node (lf 16040452239) (lf 9076798002144061472918) (lf 1153060608667254972) (lf 16040452239))) (node (node (lf 112161729912964) (lf 1423171021246464044) (lf 59930162520133) (lf 3260715)) (node (lf 14966595727) (lf 118211393151111) (lf 139104396091565) (lf 1179664)) (node (lf 26391030841352) (lf 62128917192781) (lf 2056403) (lf 136354743648356)) (node (lf 97318390276241) (lf 14967087323) (lf 141304359002361) (lf 97318390276241)))) (node (node (node (lf 4630814725) (lf 837769598330101906) (lf 69825498701903) (lf 9482770506747171700960)) (node (lf 3025491222364862709779) (lf 1564855) (lf 61029808136231) (lf 3227973)) (node (lf 10773132750418941878276) (lf 14631420108) (lf 132507192058063) (lf 2031736)) (node (lf 7315234853) (lf 1761491) (lf 140754200477912) (lf 7315234853))) (node (node (lf 10134560903) (lf 30239992635415) (lf 14967070935) (lf 3195157)) (node (lf 3691175943) (lf 17248542881) (lf 128108608659625) (lf 3277139)) (node (lf 56628003282983) (lf 1695823) (lf 62129722499121) (lf 126455917625396)) (node (lf 7449468967) (lf 1761367) (lf 1144052860663316666) (lf 7449468967))) (node (node (lf 2751537157) (lf 8254890043) (lf 9445746397716005191888) (lf 3195173)) (node (lf 2214764553) (lf 15369543813) (lf 62129722662957) (lf 3309933)) (node (lf 127005875364007) (lf 13893165199) (lf 1007715) (lf 131955757547606)) (node (lf 62125695688745) (lf 136904298930391) (lf 69827176546398) (lf 62125695688745))) (node (node (lf 13892722831) (lf 16980091067) (lf 59380406698052) (lf 3211569)) (node (lf 999903581216882830) (lf 126457663250566) (lf 130307497500845) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 1728691) (lf 136354877866086)) (node (lf 11879653521) (lf 68725987057741) (lf 141304358969585) (lf 11879653521))))) (node (node (node (node (lf 141838207991812) (lf 3691421747) (lf 16980353243) (lf 17249067233)) (node (lf 26940249612297) (lf 139100905971885) (lf 130307766132901) (lf 3178813)) (node (lf 15100813457) (lf 5369282628) (lf 69826572574823) (lf 136349106503696)) (node (lf 483375) (lf 123709085556881) (lf 16712130743) (lf 139654083887216))) (node (node (lf 13221601413) (lf 32988906012708) (lf 12913288357382577635406) (lf 3252619)) (node (lf 7748434236364146507923) (lf 12819325111) (lf 131407277777095) (lf 3227975)) (node (lf 99517145063557) (lf 7315497029) (lf 140203773452495) (lf 117659019165736)) (node (lf 12684992677) (lf 14832787605) (lf 8389615707) (lf 12684992677))) (node (node (lf 13355835527) (lf 34088551759894) (lf 17114587343) (lf 3277079)) (node (lf 10256777044238822162438) (lf 140750240579760) (lf 132506789388457) (lf 3211615)) (node (lf 56628540203047) (lf 7449731143) (lf 62129655382064) (lf 117659958689846)) (node (lf 12819243183) (lf 47834259308566) (lf 68727664902204) (lf 12819243183))) (node (node (lf 335881) (lf 16845889723) (lf 9445746396616225063072) (lf 3211559)) (node (lf 155037179535378) (lf 6912925767) (lf 13429734148748914294828) (lf 3260783)) (node (lf 1384489) (lf 6510223439) (lf 679987) (lf 126458870415456)) (node (lf 11216124826914795126800) (lf 6241869907) (lf 140204578824383) (lf 11216124826914795126800)))) (node (node (node (lf 9798992004) (lf 3691405331) (lf 16980353229) (lf 141304224686305)) (node (lf 7674638256168252850316) (lf 69823216672815) (lf 1044961022799544484) (lf 3326269)) (node (lf 29140078370853) (lf 5369266184) (lf 69826572574767) (lf 1474612)) (node (lf 1532079) (lf 1080987069898670224) (lf 16577781975) (lf 1532079))) (node (node (lf 1105927) (lf 103366241173668) (lf 123710025162959) (lf 3326211)) (node (lf 1243022085866012676) (lf 140200551833775) (lf 9076870068535266394278) (lf 3195211)) (node (lf 125906229436549) (lf 14832771277) (lf 1080995317645164718) (lf 131952670539816)) (node (lf 15906218125) (lf 14564237461) (lf 8255135803) (lf 15906218125))) (node (node (lf 7305658333200028598407) (lf 1107989974220161174) (lf 53332690051105) (lf 3326235)) (node (lf 12282159239) (lf 140750106263712) (lf 1080992019110461608) (lf 3195235)) (node (lf 10847144912193109417990) (lf 4058707078566841466894) (lf 141303419347177) (lf 131953610063926)) (node (lf 11745419407) (lf 8191327264458147414166) (lf 1153060609606910140) (lf 11745419407))) (node (node (lf 1207006484530069517) (lf 1548349) (lf 15504023779) (lf 3162411)) (node (lf 10805797015) (lf 56630687883271) (lf 132507057823949) (lf 3252619)) (node (lf 26940786647049) (lf 6510223437) (lf 2023635) (lf 139653010145376)) (node (lf 11879702673) (lf 8255168603) (lf 9445881521099197104318) (lf 11879702673)))) (node (node (node (lf 4630585349) (lf 12550856883) (lf 69825498701915) (lf 17249018097)) (node (lf 1812111379) (lf 1564859) (lf 61029808365639) (lf 3326271)) (node (lf 55528088969221) (lf 1695949) (lf 13503584177088541343790) (lf 1867876)) (node (lf 4094042157) (lf 5839151123) (lf 141303956185305) (lf 4094042157))) (node (node (lf 2617434119) (lf 103366241058964) (lf 15101321423) (lf 3260685)) (node (lf 1237015) (lf 12819341473) (lf 9076870067985174806694) (lf 3342667)) (node (lf 1368103) (lf 15906480325) (lf 62129856946257) (lf 100067638165556)) (node (lf 7449485359) (lf 118761350267028) (lf 17114816731) (lf 7449485359))) (node (node (lf 73735) (lf 4228358203) (lf 53332622934048) (lf 3293473)) (node (lf 2214780949) (lf 1459221259950268420) (lf 1941613) (lf 3195245)) (node (lf 100616656707719) (lf 14027448463) (lf 9445818464107209818288) (lf 123159664394326)) (node (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 2089087) (lf 8781505959783715618958))) (node (node (lf 1216014783430647814) (lf 1423205656064114732) (lf 59930162520101) (lf 3309867)) (node (lf 855771900466610318) (lf 127007486173319) (lf 132507057627309) (lf 92368640737296)) (node (lf 26391030824968) (lf 7584096337) (lf 2056371) (lf 138553766936676)) (node (lf 132503030833321) (lf 14967070875) (lf 141304359002353) (lf 132503030833321)))) (node (node (node (lf 2508919334607006007301) (lf 1482805) (lf 69825364451415) (lf 3162371)) (node (lf 10134659219) (lf 17114325175) (lf 60480052543558) (lf 3293509)) (node (lf 10773348923201055662084) (lf 5436448837) (lf 132507192058031) (lf 2064508)) (node (lf 7315365933) (lf 1794259) (lf 136905708339416) (lf 7315365933))) (node (node (lf 11208302727) (lf 34638307581975) (lf 17114587355) (lf 3227925)) (node (lf 5838659591) (lf 12685025441) (lf 136905372803303) (lf 3342675)) (node (lf 30239321546759) (lf 5436465223) (lf 62129789829200) (lf 131953475846196)) (node (lf 4228243471) (lf 52232641470535) (lf 2072701) (lf 4228243471))) (node (node (lf 73733) (lf 4228341811) (lf 8302034753247350751392) (lf 3227941)) (node (lf 2147663892) (lf 125358017388676) (lf 68727060930637) (lf 3342701)) (node (lf 127005338427527) (lf 16040845519) (lf 1007699) (lf 136353804124246)) (node (lf 62125695688721) (lf 16711950553) (lf 69827176546366) (lf 62125695688721))) (node (node (lf 113811198713999) (lf 139100906021045) (lf 59380406698020) (lf 3244337)) (node (lf 1318945) (lf 126458200121478) (lf 139104127393965) (lf 123154966773776)) (node (lf 1044928033423917192) (lf 132506252353743) (lf 1126035161941164210) (lf 138553901154406)) (node (lf 16174686377) (lf 1567305453124927564) (lf 141304358969569) (lf 16174686377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x94a3c7c2e70785 0x93a125c24b0ae2 0x16942f042538422 0x1e4e15181908f23) (w 0x157c2f047958532 0x162c22083cc8f2f 0x1e6e17383c88f33 0x62414781390481)) (q (w 0x189c32d8673023e 0x1c30f86250c42 0x15c42bd84ae8f3b 0x1e8628385de8f3f) (w 0xed4276802b05bd 0xe7c2d985cd0766 0x1e9603180e28f47 0x1e9e21b842d0639))) (q (q (w 0xed23d4c5670789 0x90a3d5c5cd0aea 0x16c42e647ad840e 0xf3c2b783d48f5f) (w 0x86410b80ec879f 0x183430c876c87ab 0x1ece2b585cc8f63 0x1ed614b82a10321)) (q (w 0x17423dbc46b093d 0x1daa3dcc5b10bf6 0x18343c647bb8212 0x1bcc35747bd8c02) (w 0x1b0c37486da8f7f 0x1b6e2d885d08d87 0x16623e0c2830f71 0x17ec3c547c38bea)))) (q (q (q (w 0x92a3dec7bd0f12 0xac412747c58562 0x10cc1e847c78b1a 0x1f2e2af85dc8f93) (w 0x16c42e747cd8786 0x1b6e2fc86da8f9f 0x642325c6f30c95 0x7cc0c847d18246)) (q (w 0x6fc0dd82408fa7 0x6fe0ff82ce8377 0x17523eac2070455 0x18b432447d789da) (w 0x19262bb85ce8c5b 0xc5433b86cb0d69 0x148c0c847d98312 0x16723edc27d050a))) (q (q (w 0x161c2ce47dd8b0a 0x2c410a82308fbf 0x1f8e058800e8fc3 0xd261a4834d0f99) (w 0x17421a6c1ff058d 0x18c433c47cd8506 0xe741da46798312 0x1f9e2c6824e8fcb)) (q (w 0x1fa614e81570495 0xb1a3f5c2a501f5 0x1fb614181230f2a 0x6423f7c5650901) (w 0x1bbc32247f18b6a 0x1fce0d081908c8b 0x1fd60ac85910969 0x6423fbc1510495))))) (q (q (q (q (w 0x17d42cd42a98552 0x135c2ea47f98b02 0x1ff62d585e08ff7 0x1ffe2b7857d04a1) (w 0x622400c40d08b9 0x16042ce46778cee 0x201620586da9007 0x1faa403c5070bc5)) (q (w 0x9423f5c1090872 0x2cc3f148098b26 0x203610382289017 0x1722407c39d07a1) (w 0x45411348118b4a 0xd641fb84489027 0x15fa1fbc0fb01ee 0xa2c12044498b76))) (q (q (w 0x205620d83c28b77 0x106c40bc37708b1 0xc543df86e29033 0x90240ec5151037) (w 0x16c42f4481f840e 0x208e37786249043 0x140a412c0070ce6 0x209e245848f0352)) (q (w 0x5c2414c2870321 0xfe41dc482b822a 0x20a613f8828905b 0xc5400388230d61) (w 0x20be09b82449047 0x151a418c2dd104d 0x81c113483389b2 0x20de2ae847e906b)))) (q (q (q (w 0x120241cc26f0b8d 0x18c4317483b822a 0x29e10a80a68c5f 0x8c415381a70321) (w 0x18c610882530466 0x64241ec2170afd 0xddc22d483f842e 0xd4427b831c9083)) (q (w 0x154a27bc5590aaa 0x16622a9c559034a 0x16e40c8484387b6 0x211e1bb830c908b) (w 0x19c186484980ce 0x213617088489097 0x912427c0c10791 0x106c4274851840e))) (q (q (w 0x215605b80e290a7 0x12a442bc5830b35 0x189c312800690b3 0x7340e282c68c4b) (w 0x216e1b285588c4f 0x112242ec06101c5 0x19c18544498746 0x218633c86ec90bf)) (q (w 0x1c32431c3270b89 0x20fc127486580ce 0x844117486782ba 0x21ae0aa819090d3) (w 0xc1a412c8250311 0x19cc0c4486d86ee 0x21be2b282408ce7 0x392438c55d08f9)))))) (q (q (q (q (q (w 0x1ac418a487381fe 0x21d613d81908d63 0x8c243bc0290461 0x81411a4879834e) (w 0x21f627d848c90f7 0x1a43fc5610bc1 0xb1230fc6210c3e 0x9bc1624621853a)) (q (w 0x220e06083c69103 0x38a442c0b70791 0x2a406f4887817a 0x222e2d885ea9113) (w 0xed2446c0ad01c9 0x912447c0a907f2 0x304448c3c70ace 0x225616e848e9127))) (q (q (w 0x160c44bc3db0b3d 0x19c07148998952 0x227615885f29137 0x1c4a44fc11502e5) (w 0x2266170889910a6 0x1c42436c2d110d9 0x81411448999132 0x226430087209143)) (q (w 0x228e20d84549133 0x1c32442c2e11109 0xb8430b871b1092 0x116244cc89902b2) (w 0x19c07248a586f2 0x22a605b80fa914f 0x1cd2455c067113d 0x15fa456c7270836)))) (q (q (q (w 0x2052457c3a10432 0xaac2f948b1872a 0x226644c88589167 0x24404683330715) (w 0x22d626c85c48667 0x9a613582690afd 0x9ae27082730b8d 0x1efe18a87bf0d8d)) (q (w 0x16e44594427884e 0x21d614088749167 0x166245bc50f0bb9 0xf7c2cc48b98b06) (w 0x22f603381749177 0x216444c86190edd 0x230626b848c917f 0x22fa461c39d076d))) (q (q (w 0x11fa42cc8590c02 0x231611588bf8aca 0x231e2ac83310aa9 0x127a464c3df0b39) (w 0x23361e388cb8ac6 0xb3416481ef10e9 0x173c243822e919f 0x16842ce856b0ae2)) (q (w 0xb3c0fc879491a3 0xf743ee48d38592 0x15dc0d0822e8fbb 0xc3246ac1a50b9e) (w 0x1ec04848d786f6 0x236e28385dc91b3 0x12ca46ec6191191 0x237e2c184bb08de))))) (q (q (q (q (w 0xf32470c6190fb9 0x21dc43448e3885e 0xf6446148778422 0xe8c21483cc91cb) (w 0x23a61ce83d291cf 0x17b2475c5871191 0x11ac25048ed8872 0x84c099822e91df)) (q (w 0x13412848f1831a 0xd6c29848f38096 0x144428987d891eb 0x23e62b184a291ef) (w 0x129247dc46f095d 0x141c47748fd8282 0x24060f882cc91ff 0x119a481c55d093d))) (q (q (w 0x16942ee49058816 0xb3c0fd87b4920f 0x10bc23249098592 0x13642e3490b86fe) (w 0x243e17084b6921b 0x2dc12849118a0a 0x24561fc83ba9227 0x245e2c184bb0b3d)) (q (w 0xc3a48cc4bf0b41 0x2476032891b86f6 0x1ed448fc1c50599 0x1ed2490c28110ea) (w 0x248e16482cf03f2 0x7bc492c07b03ad 0xa0443a89210f6a 0x7ec0c849219246)))) (q (q (q (w 0xb2416782950536 0x4dc17084b2924f 0x24ae0ae824c9253 0x1742496c8f9078d) (w 0x642497c6130816 0x102c2ea4931852a 0x163414f824c9267 0x203e1ec880e926b)) (q (w 0x1d7249bc4ed0b9d 0x71c3f9493985ce 0x24ee02084b28fe7 0x8c411b82130fe5) (w 0x141c483493d859e 0x236616088d8927f 0x12dc4a0c5730bd5 0x15ec11749438b12))) (q (q (w 0x251e168830e928b 0x119a4a4c57b0465 0x18bc003494b8662 0xb340e985568c5f) (w 0x16942e2494d83e2 0x12e42c784b2929f 0x194187495188de 0x25560f8887492a7)) (q (w 0x247e14d891f0499 0x21d24abc16104a1 0x256616782cd0536 0xaa24adc2e70949) (w 0x4bc11942a9855e 0x17ac0e8824c92bb 0x257e2c685b1055e 0x84412981cd04a1))))))) (q (q (q (q (q (q (w 0xdec283854492c3 0x21e643c823292c7 0x4dc4b2c28b0495 0x25a6283854092cf) (w 0x151a4b5c5050be5 0x11ac251496d86f6 0x18c24b8c2e712df 0x1634129463192c2)) (q (w 0x257c4144973853e 0x21142f5495f8422 0x4243da82cc92eb 0x25e6024824c92ef) (w 0x21124bdc40b0769 0x9f40c8497d8396 0x63c144497f850a 0x72c44542898316))) (q (q (w 0x15dc2f5498192fe 0x261623784ac9307 0x177a4c3c29d0495 0x148c42249898b4a) (w 0x1e4c4c5c5f10bda 0x1e4e2c4851b1166 0x25664ac8955124d 0x263614081fb059d)) (q (w 0x263e2e685730921 0x21140c882ab0bd9 0xa0c49e82c89323 0x17bc2b585f0927b) (w 0x17c62c382528bdf 0x166a421c5851085 0x161444b49938b0e 0x1fa606787e8912f)))) (q (q (q (w 0x219a46ac28711a9 0x41449148678b22 0xd2621083489247 0x24824c0c2c11301) (w 0x18ac0034921820a 0x188e31180068c57 0x622003c629000d 0x19c40c446298cde)) (q (w 0x62633a81888cdf 0xc52338c6ad0629 0x1acc18a46758d5e 0x1abe35a83148d5b) (w 0xe6a18ac6b70629 0x1af41cd46b38d76 0x1ade35f839a8d6b 0x11b21cdc6b90735))) (q (q (w 0x1b3c23646b98da2 0x1af6369846c8d77 0x190a236c6cd08d9 0x1bc433246438de2) (w 0x1a8e37886a28ccb 0x18a235fc6f10dc1 0x1bc433846298de2 0xe6e378839a8ce3)) (q (w 0x18d2236c6f108d9 0x1bcc31e46358de6 0x1976379865c8c7b 0x188a366c6f30dad) (w 0x1bcc33746238de6 0x19d637986748cdf 0x18fa35dc6f30d75 0x1bbc32f463f8dde))))) (q (q (q (q (w 0x19a637786688cbf 0x1a9a34ec6ef0d39 0x1bbc35946a78dde 0x1ae637786b88d67) (w 0x18da367c6e90dcd 0x1ba434046378dd2 0x1e37480068d03 0x1ab20c4c6e90311)) (q (w 0x1b2c32b46ad8dd2 0x1a7e365869e8caf 0x1b12354c6cb0d51 0x1b2c36446c58d96) (w 0x18ae365862a8d93 0x1a5a357c6cb0d5d 0x1a6433146978d32 0x193e34c864e8cc7))) (q (q (w 0x1a3a336c6990cd9 0x1a6432c468f8d32 0x1a1634c86848cb3 0x1e8a34cc8670495) (w 0xad44c046cb8632 0x1b4e2b2822a8da3 0x120a36bc1151189 0x1fbc11346e1822a)) (q (w 0x82441246e7822a 0x8b411481130416 0x1bbe45f82268dd3 0x564378c5910965) (w 0x14040d685d08de7 0xeec19b85750f47 0x219e20587ab076a 0x1f62462c2a90fcd)))) (q (q (q (w 0x11fc2408199064e 0x2656173873c9303 0xe5c4cbc2e90c49 0x1cf24ccc3c50792) (w 0x8ca4cdc73f0a0e 0x1e8c2e6499d824e 0x267e1bf845c8f47 0x17bc4bec1a312f9)) (q (w 0xa9416682c90bda 0xb324d0c58b088a 0x1b464bf86d10546 0xb240f781f91261) (w 0xa6c1664931859e 0x24c44bf81ef1347 0x269e16883b8934b 0x204a368c6d10591))) (q (q (w 0x177a4d4c90d0ac2 0x81412149ab8a0a 0x26be014822e935b 0x644478c8f10426) (w 0xb3c16488d5038e 0x15742e2493d927a 0xddc18749b188fe 0x26d61ba845a9367)) (q (w 0xce44dbc1a90a01 0x173c2e8822f1373 0x1fc24ddc56b0ae2 0x1fc62ea85d1034a) (w 0x26f62c283db0b39 0x26fe09e81431049 0x24f24e0c5b10bd9 0x6a4099493d8506)))))) (q (q (q (q (q (w 0x15dc11782310052 0x5c24e1c5d50ba2 0x21a4126810d026e 0x23c411849c58422) (w 0x7bc0c848f18426 0x2e431249c783f2 0x159410689809393 0x141c0a084a09397)) (q (w 0x105c3fe49cd88d6 0xdac1ba83148ffb 0xdac2d583f286d7 0x15a21f9c45308a2) (w 0x151c2a284770bb2 0x18ac04b809907e6 0x90c14686790cee 0x4fc09c8235040a))) (q (q (w 0x5d40868111022e 0x2a406e80d702ee 0x5d411f80e0812f 0xfac107809c87e7) (w 0x115418a862b07ce 0x19dc02e805501b6 0xa341f985db0cf2 0x273e2d585dc8bb3)) (q (w 0x2746228853b06d6 0x1abc4e9c4db0a7d 0x115420e84170bb6 0xa3433c867713a2) (w 0x27562ba83d293a3 0x14ee228853b0bc5 0x208a4ebc14111dd 0x135425749d98172)))) (q (q (q (w 0x4dc0b4847f08d2 0x14d4282853902ce 0x176628685d88a73 0x191a4edc1050e01) (w 0x2712323c0c7000e 0x26b411a49c58b26 0x13aa4d6c0a901ae 0x18ba275c6af0dba)) (q (w 0xc524eec05d00aa 0x151c2a284db0a1a 0x83405c824293bf 0x4fc09c86790c5e) (w 0x5dc0ba81170222 0x2e4107824293c3 0x278c4ee89e093c7 0x271614e89c493bb))) (q (q (w 0x2786069829d049d 0x27024f2c5930422 0x11e42b449e78b16 0xa74152875493d3) (w 0x27b62b3824293d7 0x23a4f7c5b50ba1 0x25c2ec49f180fa 0x137426d81c10e42)) (q (w 0x1c5c1bb85470a8a 0x1ff41b589de812f 0x1c8438b809713ba 0x25c4e28710812f) (w 0x111415289e6812f 0x1c4c04b85fb0bb3 0x2f40038640812f 0x1b0420049c5815e))))) (q (q (q (q (w 0x27ce1f289df8ce2 0x151c2a283290696 0xddc2df845b08b2 0x5042514097812e) (w 0x17ba4fbc46b13eb 0x19c0bb49f9854a 0x27f619c85d093f7 0xed24ffc4070639)) (q (w 0x10f418e4a018166 0x141c24f4a038886 0x11ec2a34a0588d6 0xddc1878177140f) (w 0xa0c04b4a0980ce 0x114c4e8853a812f 0x282e2b082408a77 0x28362f185e10a72))) (q (q (w 0x91c12181691395 0x104c20e83d7016e 0x283e09f82449397 0x2702508c5fb0595) (w 0x28443904a138bf6 0x135c29f4a1181fe 0x1c841528a10942b 0x285e15282ca9423)) (q (w 0x1bea50cc9e50e21 0x272a50dc10513ca 0x274422a87fd109a 0x163c0ee81e10a76) (w 0x76450889cd0e32 0x272605e89c893a3 0x159408b8a1d848a 0x14fc23e84830a72)))) (q (q (q (w 0x287e2c784db064a 0x8ec10780af01c1 0x18fc0b98117143a 0x163c29c80670477) (w 0x14e44e784008a73 0x19cc31486c1143e 0x27442278a0d051a 0x273429d87190b1e)) (q (w 0xe7431087111422 0x87c07f87170e26 0x7840ee81d90b7e 0x2a44164097812e) (w 0xc3c072845b05a2 0xe7429cc06706ee 0x18fe283853e8a77 0xa0c04b853b0e25))) (q (q (w 0x14ee2d2890c812f 0x20b6314868704e9 0x8ec12049cf84ba 0x11fc0b781690ce6) (w 0x27462b0855d0b52 0x283614981890d25 0x2a41da4a1f84ae 0x172c4e785c49443)) (q (w 0x288e14582ca939f 0x28962eb87910c3a 0xc5431782eb0e31 0xd1c16a8573095a) (w 0x212418785f305c2 0x21942c582a5088a 0x287c4f184d50e42 0x14d40b3844b144a)))))))) (q (q (q (q (q (q (q (w 0xfec1fe80ff03b2 0x24341378505089e 0x114c50c853f13a2 0x7740f084d9139e) (w 0xe7429c871f043e 0x17242d384268a73 0x14e438b4a259022 0x8342b44097812e)) (q (w 0x289e2d485c88a73 0x1c5a514c58b0be5 0x25e38980971412 0x3a504c3f50821) (w 0x177a515c0cb01a2 0x178a516c1b5036e 0x1f3a517c1b5036e 0x168c4d54a318bf6))) (q (q (w 0x13d43ca89e69357 0x5ca519c6111462 0x28d602a80e3006e 0x79c27486cd0cf9) (w 0x28de0cc83230d9b 0x28e633886d509d1 0xc3251dc05d02e5 0x28b422889cb05c2)) (q (w 0x173c2b585a30bc2 0xa2c3da87fd09ea 0x1c6c1ce86110596 0xa0c50c8a1110ca) (w 0x219607f81d902ce 0x28b24e5c1991471 0x282e0da81b31416 0x5cc235803b05e1)))) (q (q (q (w 0x79c0c281951302 0x19d433e86a51416 0x285a4c0c345082e 0x14542ee4a118c0a) (w 0x28fe314867a947b 0x6c2414a4183ce 0x25c432871e9487 0x173c4d5855690cb)) (q (w 0xb2c14587b509ea 0x9024d5c74f0c22 0x6642744a45851a 0x29161068a44948f) (w 0x2492524c2110461 0xac44e04925855a 0x38c0b682449497 0x293e00d80e4949b))) (q (q (w 0x26ae1418a1b1355 0x260431782d510bd 0x38c04a80bd062a 0x105c1a0806701ca) (w 0x7644d5898186de 0x26ae1bc89e506ca 0x286e3aa8a330e9d 0x28ce141841313ca)) (q (w 0x1b7c0b981170c5d 0x66451b84e90366 0x15a4086887a89d3 0x1904057487b88fe) (w 0x294e16a8a51800e 0x45c178862f0d55 0x11ac529848310be 0x109c1f683ef10f6))))) (q (q (q (q (w 0x2a404a80bd09d2 0x87c03380e501c6 0x28cc1b782830682 0x115c22d89ab06f2) (w 0x13a616a862287df 0xfbe432809707dd 0x27943a983791301 0x260628a85de90f7)) (q (w 0xa7c16382811315 0xa0450849ab8c0a 0x1c2415281051316 0x162c0ec860506f2) (w 0x354066800e9467 0x21ec519878c94a7 0x115c20983ef0f0a 0xfbe04b886508b6))) (q (q (w 0x79c43dc6850629 0x1714516819709c6 0x16944088417083a 0x6d40d982469467) (w 0x2f400f862494ab 0x11d423b80db01ae 0x18d42b4824300de 0x278c33e867f04b2)) (q (w 0x66450f81e71482 0x1c08b817294af 0x91c34580db017a 0x6d40d9827513c6) (w 0x169c1f68a57030e 0x6642718427144a 0x29660da8240944b 0x65c2b089d102d2)))) (q (q (q (w 0x27462e585c51362 0x295c50f89e30735 0x290433d85a90b92 0x296e271819903ce) (w 0x45c13a86250d11 0x2f42b081730b92 0x278c123824101b6 0x1a260c381b50366)) (q (w 0x664512831314b6 0x4045198a1913a2 0xde451949d1843e 0x172a512c45b012e) (w 0xbc2519c4e5032e 0xb54063885f13ae 0x38c04a80af0002 0x1afc28b806701ca))) (q (q (w 0x19ec31e86430d46 0xd0451981e70cfa 0xe442f463d88b6 0x25408b847b0c8e) (w 0x296e07280e302e6 0x18bc35582f110bd 0x45c23d80bd13ae 0x38c0b98a5b0172)) (q (w 0x109c2d385c500ce 0x171252dc45b0682 0x2976271831f10e2 0x18f40db81b314b5) (w 0x274422d8a5d043e 0x296e34f86828c7b 0x18f252fc4770ad1 0x274422d8a2506f2)))))) (q (q (q (q (q (w 0x290231ec3ef012e 0x20443c88a2f04ae 0x1a26519868893a3 0x5a409f84e90901) (w 0x287c2b183990482 0xd9c2e48a570cea 0x290433e85a9041a 0x28cc34481e7139e)) (q (w 0x274450c8a5d0202 0x18f422b84550202 0x25c10f83ef1466 0x13a601c84a287df) (w 0x83431180bd1499 0x18f60f38a410cfa 0x127a344c46b08fd 0x229a4e8c3450696))) (q (q (w 0x1745274a2594a2 0x38c04a862e9467 0x293e0b7811701ca 0x292252bc2830e3d) (w 0xdc2744a618506 0x159451b847e89d3 0x38c5268a5502de 0x2996222878c94c7)) (q (w 0x5ca533c51b0ab1 0x45c5214a6980ce 0x187c5278a3a9487 0x21a251dc6d50dbe) (w 0x25cc3c64a4f8506 0x110418e4a6b949e 0x1f3c50d83f50672 0x1d4c3aa82830f72)))) (q (q (q (w 0xc9419484829437 0x29be14885de94db 0x29c61f380990735 0x188a366c1990d99) (w 0x19f4539c0bd0172 0x5bc08b81e701c6 0x27645264a75832a 0x11fc24185651466)) (q (w 0x272e51a8a6d1396 0x1dc045832b00e1 0x188c30f86390c66 0x29d407180bd0172) (w 0x272c0ca816f022e 0x113c22683e5083a 0x5bc11d824680ef 0x6540f3867f02d2))) (q (q (w 0x45c0f3867d14e6 0xbc4186423b832a 0x145437586a90657 0x18cc1a3830c8c67) (w 0x18ce122816d027e 0x18cc06d823f02e5 0x15942ae85e10bba 0x29b4366868908fe)) (q (w 0x282c08084530476 0x1b941a185148477 0x157451986250bba 0x11fc2418a350172) (w 0x28dc53a8a630d12 0x8ec22c83791416 0x87c50c8a0b00ee 0x174203bc3ef012e))))) (q (q (q (q (w 0xa0c11dc2350aee 0x18e633c86de8c67 0x16b42f046a9948e 0x17ec30887868d9b) (w 0x19f453982448dd7 0x276652081e7041a 0xcae31786ab0655 0x1bac3c286050f19)) (q (w 0x9140b680e08dd7 0x1bac4f28a1a946f 0x1bac5358a1a949b 0x29ae194847c94c7) (w 0x38c07280b91389 0x298e42a8a62938b 0x2994539c51b0bdd 0x29d63c2878d0efe))) (q (q (w 0x29d42f7850513ad 0x29963c68a65054a 0x298c07280a90c66 0x1bac1fc810d02de) (w 0x164c4f5824e94c7 0x1bac50d80b70422 0x1a3c13c4a1b9136 0x291c35486df04c2)) (q (w 0x290c1f583e90332 0x39453689c51396 0x5cc11e823f0366 0x87c512468f9136) (w 0x1aa644d80b9146a 0x290c52386c30801 0x39434783130d52 0x18f2200ca6d043e)))) (q (q (q (w 0x9040da8293030a 0x1a4c523847f0aca 0x1840b680071476 0x226c05c840100ba) (w 0x298c50d8a3514da 0x25c1f7807710ca 0x5b623584e880ef 0x382149c39d0771)) (q (w 0x15a41cd8a710136 0x97c12b85c708ee 0x79c3c8867b1482 0x28b41fd8101089e) (w 0x28f212fc1950b4a 0x79c045844d06da 0x1afc31b868100e2 0xd40b6863b0c82))) (q (q (w 0x39404a8a51015e 0x5bc08b825f01c6 0x169451683fd032a 0x19ac31680c6806b) (w 0x28cc240846b029e 0x38c072809514a2 0x28d42d28a2d02e6 0x11641a185dc80e3)) (q (w 0x65c2e3408b883a 0xa343c8425f89ca 0x4042278a191482 0x26021b6c5a5145a) (w 0x38c0388141047e 0x1b8c0f3806102e6 0x22c33886750cf6 0xff410f803506da))))))) (q (q (q (q (q (q (w 0x169412f8a2d07f6 0x171c23d830e806b 0x1c2b0868b04ea 0x29544f18241017a) (w 0x28644ec8187036a 0x65410f810108a6 0x1c608b816902de 0x171a13ac5c114bd)) (q (w 0xd9c186436d90e2 0x18ec01c86710803 0x39404a80af14a2 0xff410f807101c6) (w 0x1c608b816f07f6 0x3a057c09514a1 0x2bc453416f805a 0x19f432580e6889b))) (q (q (w 0x170c52081e704c2 0x8f411f855d0332 0x5cc24084830366 0x2e4226805d1466) (w 0x11de1bc830e889b 0x18407280af1466 0x87c51a889b089a 0x20dc12f406187f6)) (q (w 0xb5400f425f89ca 0x19f431a862300de 0x2f40b981b303ce 0x7e06d80d70172) (w 0x15a42e38475061d 0x90c53880dd143e 0x16a4106867b146e 0x7c52a8a4103ce)))) (q (q (q (w 0x184080845304be 0xff401a80711432 0x1c5c04b83ef00ee 0xd627a8132803f) (w 0x5ca030c055110d 0x1740bb406f8032 0x5ac1224071822e 0x39401b80ae80ef)) (q (w 0x94a0b5c17501c6 0x2cc00743ef8b26 0x1c4033816a889b 0x1c820b5c01f043e) (w 0xf5c1a384450bc6 0x3844f180b70656 0x1c64054858f07e6 0x28640a0839d0772))) (q (q (w 0xb8418782d1089e 0x19c0ba830d0076 0x1c400f83f908a6 0xf3a195c01f02d6) (w 0x43424143f3816e 0x16bc50f85c88b83 0x1aac33a866f13ba 0xc3c1b382f10d4a)) (q (w 0x273c23d84e30616 0x5d40a08139027e 0x286403381770222 0x95c43045af843e) (w 0x17840e0849d0a2a 0xc3c22883670bba 0x16942e2847b0616 0x4440ba85af1022))))) (q (q (q (q (w 0x145231ac06702ee 0x16b42ef46378dca 0xedc19a84108c77 0xa1c27a87ce8c7b) (w 0x7c19585ae8c83 0x29942ec87208b5f 0x25c2d786eb149a 0x9bc4088a568b5f)) (q (w 0x9e407382608bb3 0x1934339823d0b46 0x189407085cf0d0e 0x1ff44d684f50c3e) (w 0xb2c14587b513c6 0x87c100871f0c22 0x1c6c08086f501fe 0x21a4388813f0272))) (q (q (w 0x5d431a810d0222 0x1c42ec806702ee 0x25c195816b0b5e 0x1b74273401f803e) (w 0x1bb428a40718d5e 0x7e00f8716812f 0x5ae28f815d095d 0xa7c4d581fb1315)) (q (w 0xc7213cc6050b1a 0x7c389432b888e 0x16be14d82c6803f 0xc3a2ecc29d058d) (w 0x1a06168863580ce 0xf5a347c5730be5 0x1e544c546a9873a 0x25d2361c6050d7f)))) (q (q (q (w 0x18140fd81f10f2a 0x25d62ba83b290cb 0x12024c0c2d50615 0x103c18e498b88d6) (w 0x26b619185c49357 0x271610081050595 0xed41db833505bd 0x276600580b11397)) (q (w 0x173a208c31b0821 0x13d42e749dd8b6a 0xf4250cc1911052 0x16141ce83db10aa) (w 0xedc19a831c9437 0x15cc2564a25876a 0x105c3574a338bd2 0x105c3584a35883a))) (q (q (w 0xdbc1874a37883a 0xe741ed83b49477 0x291e06987c6947b 0x17ca526c5f50f9d) (w 0xd441c54a5f86b6 0x233c0e988748717 0x248608289231242 0x298e0fd81f10321)) (q (w 0x8ca320c6410f29 0x185c4de4a658aee 0x19c50d4a6d803e 0x29c617083d69437) (w 0x286c00f4a75816e 0x11641bb871a9437 0x286e5368a1b0826 0x9c01280930de9)))))) (q (q (q (q (q (w 0x8dc16f838b0582 0xedc51e816f066a 0x276430b82f9089a 0x1132013c39d07b6) (w 0xcd4504438b81a2 0xf4c1c583b7147a 0x27642678027079a 0x16141ce83db112e)) (q (w 0x59c225860d0c2e 0x286c08080ff003e 0x171200fc01f137a 0x7440b140278b4e) (w 0x8c20b1c4b3095a 0x74c297444d935e 0x279e4f38821135f 0x1502504c9fd1499))) (q (q (w 0x5a623f88ef02d2 0x1eba50dc3a5001d 0x24aa536c4f3081e 0x1e4046492b855a) (w 0x29de1d88234811b 0x8ba00fc01f0e25 0x15c42e7844d006a 0x141c0b440358ad6)) (q (w 0x18c23b416988d6 0x29e602b80e288ef 0x29ee16984e308f9 0xc1a53ec33705bd) (w 0x274422c4a7f868a 0x2a0e34f86dc9503 0x2724542c1490489 0x2a1e33b86730c56)))) (q (q (q (w 0x2a261a1833f093d 0x1b8c28b4a819502 0x2a360a8824c9517 0x12ba547c43b0799) (w 0x16042eb84ad10b2 0x2a461ad82fc90b3 0x100c18e44a7894e 0xecc54ac4091527)) (q (w 0x2a6608088a4952f 0x1d2244c4890771 0x8604780910042 0x4dc54dc0b70495) (w 0x2a7e2ff8802953b 0x222a550c4d90a81 0x183c2e64aa38b1a 0x2a9e27685cc954b))) (q (q (w 0x1b4614f858d0da1 0x9f44bf8a631345 0x16444ab4927924e 0xdb626c836c92af) (w 0x2aa62c4851b10c9 0x200a49dc03f1275 0x152c51848038c02 0x222c291897f058e)) (q (w 0x1b462fd86d08a97 0x249a555c5fb1115 0x18342ce49278c22 0xf441ac82fc955b) (w 0xb9424f4aaf87a6 0x1e541644ab18a12 0xd44dd4ab3931a 0x8cc43c8132806b))))) (q (q (q (q (w 0x143c2d687d8956b 0xf0c2f185e1068e 0x2ae60fc82c4956f 0x4dc55dc8f90f1d) (w 0x1e6c14580b70496 0x123255ec2e70f22 0x253a55fc4f1025a 0x12fc2cd4ac189b2)) (q (w 0x22642574ac38b06 0x11bc2464ac5895a 0x2b26262859a958f 0x2b2e25d846f0915) (w 0x2b3606480cf001d 0x17c2567c16111bd 0x25e6108858712f2 0x152a568c6091591))) (q (q (w 0x260c49a4ad38c82 0x15024c1c15d0a52 0x11bc5624ad583b2 0x166a56bc5830976) (w 0x26f256cc5830976 0x2fc3174adb8c1a 0xc544cc8add8176 0x6941634adf8d62)) (q (w 0xd261a4834e95c3 0x2b421a7c50d05c6 0xeca3d9c4ed0f66 0x16044e04ae385a2) (w 0x2b9e30085ec95cb 0x2a7a574c0631235 0xa543f94aeb87be 0x11407d4aed90d2)))) (q (q (q (w 0x18c46b40458496 0x269608589a495df 0xf42578c0cf04a1 0xac1da4af387b6) (w 0x8540b7402b8766 0xee40b7c2370462 0x2bde30687cc95eb 0x3ea57cc5230bdd)) (q (w 0x17a257dc5ef03aa 0x14e257ec5890a36 0x10d42f74aff84ba 0xf4a580c521086b) (w 0x10e42f74b038b1e 0x2c1e22385ee960b 0xa142e74b098a42 0x1f22585c4fb0b62))) (q (q (w 0xe0423247c9816e 0x2bce2c28af2961b 0xeda572c5f515c9 0xed2587c3b5066a) (w 0x18642d0463d8c7a 0x22e625d88b89623 0xf42589c39d0799 0xf6c58ac3cd0096)) (q (w 0xf5a58bc585073a 0x13b42464b1981a2 0x2c7600680ec9637 0xc1a27ec4fd0261) (w 0x26bc2f64b1f86ca 0x30412149af8bd2 0x2c8e06080e29643 0x115a592c2f507ad))))))))) (q (q (q (q (q (q (q (q (w 0x2c52593c3f901fe 0x1752594c56b0aea 0x10e4231494b9296 0x277627689dc9657) (w 0x17ba596c6130f99 0x3a597c35306aa 0x15d42e64b31962a 0xcb419883b31667)) (q (w 0x2cde0d68502966b 0x167a59cc3a31629 0xcbc59a4b3b8986 0x2cd617e83cc865f) (w 0x118a59ec3a307a1 0x183c3eb4b3f86ca 0x13b42fb85cc9683 0x6f428b4b438b62))) (q (q (w 0x2d1e2fa859c968b 0xeca5a4c6090b35 0x17e43d74b4b8816 0x5641284b4d8816) (w 0x2b8657087ce969f 0x53a5a4c4bf1691 0x163444e4b518cd2 0x3ae075826c913b)) (q (w 0x123a4c3c0b7130d 0x1ea41224b53875e 0xf4417c8a1a96ab 0x14c250dc58f079e) (w 0x84c1174b578396 0x7a43e94b598252 0x2d6e2c8824c8fa7 0xc525aec5890959)))) (q (q (q (w 0x20f25afc32907ca 0x162425a483d8b22 0xa3c3ec4b618a36 0xb40984b63851a) (w 0x2d9e24581a716cb 0x6f40a54b69891a 0x1bca5b5c49f0946 0xc941834b6d88de)) (q (w 0x2dbe26f83710b8a 0x2dc618680db08b1 0x268630381091341 0x29e1d080b1014d) (w 0x90a551c2a91545 0x6425b9c0c10f52 0x17442e681ad04c6 0x643178b5e96eb))) (q (q (w 0x89c2e482290b8e 0x162c1d18a8e96bf 0x2a3e13985c88747 0x47a5b6c4bd16d9) (w 0x18ac32f80c5141e 0x172a5bbc6770ce6 0xd842974b79833a 0x2de41134b7b83aa)) (q (w 0xec1e34b7984e6 0x26725bec0c5048a 0x1634578499d8166 0x2bc402487c695e3) (w 0x16444954af18422 0x2dfe156824a9257 0x23ea4cec2111339 0x135c23f48fb82ba))))) (q (q (q (q (w 0x1f2e3e583c49703 0x173a5c1c57d0465 0xb1a5c2c40d0a02 0xc9c1834b8783b2) (w 0x2e2e35686b49713 0x2e3628284130bdd 0xf5a5c7c5fd0b35 0x18044de4b918aea)) (q (w 0x169420d85dc9727 0x2e5e300859a972b 0x203a5ccc5890bd9 0x2d625cdc4450b16) (w 0x1e544804b5984f6 0x2406559898d10ea 0x12bc559c35b05f5 0x2e7e282853e973b))) (q (q (w 0x2d525d0cb9d0de5 0x85c1264ba38182 0x2e9e2c3859e974b 0x213a3fdc26f0ff5) (w 0x2122427c41b05ce 0x9bc1134ba985ce 0x2eb61a984669757 0x1f2a47dc59111f5)) (q (w 0x2dc2bd83c91222 0x106c2c8824b049a 0x13cc1c2855a9223 0x252e206894a975f) (w 0x2ec61ce83d912f5 0x1f52436c86d0525 0xe745794bb38152 0x2c2e2fd8b0a95e7)))) (q (q (q (w 0x2e5a5a3c581168d 0x160c5624b978b02 0x2b9e2c08ae6958b 0x1b2a3d9c6090f65) (w 0x16c450446cb880e 0xe2e04f838a9413 0x279a3f6c5fb0fd9 0x181448049e78b16)) (q (w 0x190630286409203 0x26924c1c5911305 0x65412f49a58c26 0x104618b841084bf) (w 0x2b4a1a7c421069d 0x17ec2a54ad38c0a 0xe4418b838e8a97 0x12c42b684b4871f))) (q (q (w 0x12c61d089d88723 0x260a25ac5f51411 0xc8452e4983855e 0xd3e1b4834e93b3) (w 0x293a504c1150fa9 0x11ac41d4a5d8246 0x9c41398a409077 0x8ec2ba8488976b)) (q (w 0x2092244c5d10baa 0x6d412b809509d2 0x9140b8822b044e 0x2ede0a08207103e) (w 0x2edc0b88197044d 0x8aa5dbc141040e 0x5cc1038bb70026 0x2ede08a846b0282)))))) (q (q (q (q (q (w 0x5ca5dcc11b0455 0x20825ddc14300aa 0x5041224bbd8bf2 0x2f0628e8ac4977f) (w 0x216a5e1c3370ba9 0x2ec1e3485b8a0a 0x292a5e2c2e7072e 0x9641204a4b8b1a)) (q (w 0x21bc2504bc784ae 0x2f260db81b510df 0x11ac5e5c2e7093d 0x2f3e06080e0979b) (w 0x2e662d885fb1731 0x2f462d8858d0afd 0x2f4e27a82870ba9 0x109633a86c70849))) (q (q (w 0x11f2363c2e7078d 0x2f562b182d309b6 0x2f5e061820f0489 0x2432090c1950241) (w 0x18fa41bc4d9106e 0x2eb4230490d89b2 0x2f662fa8820975b 0x2f6e1f383ed08a9)) (q (w 0x2f760d981bd0a89 0x23b25efc3d91695 0xfb435a48ed854a 0x12402683ce8d6b) (w 0xf402083ce97c3 0x10cc0658a1a97c7 0x13743ec4be58016 0x2f9e240847f064e)))) (q (q (q (w 0x2fa62d5841f0bb9 0x2fae20f84210fb1 0xe061c383810639 0x115a5f6c5f91495) (w 0x2e9a5f7c4590642 0x19ac0a64bf18992 0x1e7c1284bf38c56 0x47c315866097eb)) (q (w 0x166c2c0875497ef 0x19a40a54bf99326 0x16045ec414b8ce6 0x2fee1bb854497b3) (w 0x2ff612285650941 0x2ffe0a3828f103d 0xe942c980cd07a1 0xcd619a8bc2874b))) (q (q (w 0x5ea5e1c1150455 0x1732600c1810046 0x1b041ff4c038aee 0xfae1f58c058ce2) (w 0x89c114801917ed 0x6b40d282ca97ef 0x17741a0853e980f 0x10543584c098a1a)) (q (w 0x54441f4c0b8832 0x17ca41fc24b118a 0x16445a748c58552 0x303605983b8969f) (w 0x2c82607c5a50f41 0x4540bb4b21840e 0x304e20d87909823 0x12ba60ac04105f5))))) (q (q (q (q (w 0x19c5e74c178972 0x2c6617c8b189833 0x306e10381410481 0x5d260ec5071541) (w 0xe7459a4c1f8282 0x1f62610c585162e 0x5044284c2389c2 0x91a613c0c1184b)) (q (w 0xb9c1834c298bb6 0x30b62c485ea9857 0x12dc442c88504a9 0x2d942454c2f8b22) (w 0xe5c2b44b65891a 0x30ce06183c49863 0x2372555c5891555 0x27b444148dd8b06))) (q (q (w 0xe745ef4c358182 0x102c1ce802a97bf 0x47600c811c986f 0x30e60cd819f08fd) (w 0x26fa2ffc5ff1175 0x2aea61dc2090416 0x3144964abb85ce 0x197c339492d85de)) (q (w 0x30fe2b8822e987b 0xbf254dc28b1535 0x142c3ec4c41809a 0x311608a86889887) (w 0x16942e34c4789b2 0x141c06088cc9893 0x2dc41e44c4b85ce 0x19aa626c37705ce)))) (q (q (q (w 0x23da335cb6b0c56 0x4341164c4f87f6 0x314e1738a0498a3 0x31563c785631795) (w 0x1202451c3771145 0xbf2240c11705aa 0xa2c5904047808e 0x2b40558a8698af)) (q (w 0x316e14e82cc98b3 0x115262ec0290261 0x106c55e4c5f87f6 0x1ade31786b6957b) (w 0x89a630c0ab1045 0x2ed45208c638412 0x319635382f0976b 0x1772522ca451481))) (q (q (w 0x2ba633c41d0a22 0xf6422f4c698036 0x97c4124c6b8866 0xe5420f83c298db) (w 0xbbc4b74c6f85ce 0xc9422d4c718286 0x116a639c36f061e 0x29ae1b782d314d6)) (q (w 0x29a263ac6570205 0x6e40ba4a698282 0x19cc09f862498ef 0x169c1f285c498f3) (w 0x31f615282c698f7 0x31fe2d482710b8d 0x10cc4074c818fb2 0x1f62641c59301a6))))))) (q (q (q (q (q (q (w 0x66429f4c85832e 0xba41864c878a8a 0x322e16983069913 0x14fa646c66f0ccd) (w 0x323e26f85c50642 0xb4453fc34114fd 0x3236646814c9923 0x2f72649c4df0a7d)) (q (w 0x43c3744c9586f6 0xa945824c97845a 0x326e1fc88a29933 0x236c64ec55d0941) (w 0x7042a24c9f8a0e 0x24b60a4892c9943 0x328e0dc81c10941 0x1152652c19f0a8d))) (q (q (w 0x32a61fc8ca786ee 0x32ae02a80bf01c1 0xf1a5f6c43917d9 0x32b656e862f05de) (w 0x241a1f4c3e90ad1 0x6cc0a74caf868e 0x270a658c17302ee 0x2e62659c2830c26)) (q (w 0x19b46584b99854a 0x5cc0908174996b 0x1ce45f687448243 0x1a2a65bc7370e86) (w 0xb3a345c2770312 0x19ca65cc2830c26 0x9742b44b5196a2 0x327c4b388069977)))) (q (q (q (w 0x32f60b084b292cf 0x32fe14a829b0321 0x135c2e04cc1849e 0x1ba11dc5d50476) (w 0x640bb406f8026 0x199c65840138026 0xcfc1a3853e8b83 0x33162d583149987)) (q (w 0x12da663c19902ed 0x43c3ce4cc98a3e 0x13ec248479d840e 0x1e7608a879c9997) (w 0x1782027c079009d 0x150a666c5ad04ae 0x150e0ee8175037a 0x12e428d846f16b9))) (q (q (w 0x334635786bc999f 0x334e0f081dd0ce5 0x53a631c27118c5 0xb8c17383150cda) (w 0x9bc628898e829f 0x151a4c7c4ed0fae 0x31461b58315064e 0x284a66ac32709d5)) (q (w 0x1dba66bc58d053e 0x18ba66cc5fb0c26 0x30c04e4cdb8416 0x306c2ed84a48187) (w 0x146c6164cdd8282 0x11bc28d8c16985b 0xa7c2f64c178b12 0x1a7c3304cdf8b1a))))) (q (q (q (q (w 0x1d14525873699c3 0x2ef239bc7450bf6 0x122a5dec5890a52 0x13ec0984ce38972) (w 0x338e2378ce299cb 0x2e663a28b990e79 0x14fc28c81dd0a8d 0x14e62d4853899cf)) (q (w 0x92a674c61b12b1 0x6e44c440cf819e 0x2d8c2124ceb837a 0x1d0e39b874299db) (w 0x1bd2492c51f1249 0x18143b44cef820a 0x81c5be4cf18c0e 0x33ce140879496fb))) (q (q (w 0x1e5267ac1090e29 0x33de16482cf03e6 0x131c09284f10919 0x14e029830c89e3) (w 0x8c43f682130fa5 0xd323f6c283046e 0x1f4c16646418c82 0x33dc142827d0f2a)) (q (w 0x17ec3204cf78bf6 0x16d45c246418506 0x23543e987f116b2 0xa0c65c81bf03d2) (w 0xb2414a87d2837f 0x1f4c4d14295859e 0xa5614a827d12fe 0x9b24d1c2b315f1)))) (q (q (q (w 0x20fc0c8821701de 0x9b62748b6a81df 0xf1a41fc561044d 0x2dec07d4af985d2) (w 0x6442c482ab0bde 0xacc57d42ab9322 0x2bee28285ee9323 0x2be2155c9910555)) (q (w 0xaa45464991818a 0x1ccc5f68724951b 0x2e16094886895f3 0x3ba5b5c46b16d5) (w 0xa7c16381e903e6 0x2dae3338b6a81df 0xc7267cc1a70ba9 0x142c2a24387870e))) (q (q (w 0x33f60dc814c99f7 0x1d2267fc09f001d 0x184c0df4d018212 0x1d24530876c837f) (w 0x184c08482949a07 0x341e0f987b49a0b 0xa1413e87d312ed 0x46008862e9a13)) (q (w 0xc3a685c50f0bbd 0x11a425b4d0d8642 0x344628785409a1f 0xc1a689c97f0591) (w 0x32400743218642 0x130c5ce84b29a2b 0x345e47a84ae973b 0x70468cc19f1059)))))) (q (q (q (q (q (w 0x25ae209896a9a37 0x6440fb8c150301 0x1bcc0e988f506b6 0x15ec12584c30f3e) (w 0x30562c38251042e 0x12ba68ec4c310ad 0x30406f4d1f8a3e 0x348e29285569a43)) (q (w 0x349626586150b41 0x140a438c8711169 0x302a693c48d066e 0x28b46884d298c4a) (w 0x2cee2c18b3a9a57 0x8c411b82130fa1 0x2bdc2b5859a8fa3 0x51c2504af78c1a))) (q (q (w 0x137c6114d2d8a16 0x25dc0d382ce9847 0xa9457341a78212 0x34be5ee8bf295cf) (w 0x30fa698c52d0be5 0x18c1864d338252 0x34de02b80e09a6b 0xbea69cc5050721)) (q (w 0xba44114d3b8a4e 0x2e760ac8b9c9047 0x2d3c12585e50f3d 0x34fe2618d3d82b2) (w 0x141c6a0c2e71199 0x3516264859e9a87 0x351e12281b9143d 0x18e42734d499642)))) (q (q (q (w 0x1f4c15d8ba48c73 0xab615682548577 0x16825cec5871739 0x13242cd4ba58986) (w 0x4d660081349a97 0xb226a6ccf50591 0x20926a7c28b01fe 0xb8469c4d518292)) (q (w 0x30f661e811e9a73 0x1ef4309841b0ed5 0x103418e4d538b7e 0xbec25b440d880a) (w 0x355e0cd868a9aab 0x16c40774d5984ae 0xde418640ef852a 0x357621f832a9ab7))) (q (q (w 0x34241678d070591 0x44c3ce4d078212 0x337666e83c28f3b 0x259a684c1c70fe1) (w 0x1d324b3c3c5016e 0x357e2cd88570b0e 0x17b46b0cb0b0f29 0x15362a688649ac7)) (q (w 0x25fc3ca85290bd5 0x21962d882850e32 0x16c42f5835f1381 0xb2446a87b49acb) (w 0x2acc0b148d59972 0x2176080885c9567 0x32c40bb866919a5 0xb3413e89c69973))))) (q (q (q (q (w 0x359e14e81051262 0xd630682830069 0x1b5a6b4c1d10495 0x14ba3fdc22d0ff6) (w 0x13d43da4d6b83a2 0x123a6b6c5cf058e 0x12ca672c48b19ca 0x1f4c0c04d6f8092)) (q (w 0x2aae2948aaa8fa7 0x2d6a68bcd170965 0x8440ac8a5d197e 0x3dc21683d49ae3) (w 0x1e5455543d581f6 0x32fa555c97f050a 0x3046804a5d94ba 0x35d64ee8a629ae7))) (q (q (w 0x6425e0c5731781 0x16445fa4d7789ea 0x15262a48aa297eb 0x15ac2b68b69126d) (w 0x2a8e262860909da 0x15225b4c1371a71 0x12e4563454989ea 0x34e6297888a958f)) (q (w 0x292a6bcc4131495 0x15cc5b24a4b9aba 0x1e741134d7b8b9a 0x15602a80e29afb) (w 0xab269ccd651a71 0x33e443e42ad82ba 0x164423487d89f6 0x310e2848c42908f)))) (q (q (q (w 0xab267cc10f044d 0x1640ba42ad8b22 0x2040ea8d5480b3 0xf6461b4081810a) (w 0x75630388ec810b 0x5aa476c60f175d 0xad4576416b8b22 0x23162c688c4856b)) (q (w 0x30a576c3db1841 0x17ec43240c3841e 0x15262a7854890cb 0x2f22040c1cf0101) (w 0x17ec07741cf828e 0x53e174814e81df 0x1684242802b05bd 0xf7c2b783b3066e))) (q (q (w 0x23242b5840b0b9a 0xe5c061454f8c16 0x23263098d068187 0x2dd25a4c5831691) (w 0x12b25d7c9c1177a 0x16d46bb4bbd86a2 0x3925e4c5d10baa 0x15dc12a4c2180c6)) (q (w 0x67c2a04c378ad6 0x27f64fe87ce9a0f 0x8aa430c8610a31 0x9fc4784d558226) (w 0x111c1598d3084ff 0x12ec29388589a63 0x182448c485988de 0x1f0e2c087c29aef)))))))) (q (q (q (q (q (q (q (w 0x2d9e2378b67158d 0x141412a828b0bc5 0x2dc25983910af6 0x164440a83c505c2) (w 0x27bc0c848158836 0x15cc2e849ef9052 0x1fee08a87fa9aff 0xf126c0c20b0455)) (q (w 0x182c45d4d83817e 0x361e2d987a29b0b 0x2d02571c57515c5 0x362625c84ed16ce) (w 0x215a4d5c4071355 0xa7c6b248578c1a 0x104c20d8b989b17 0xcbc6c3831c9b1b))) (q (q (w 0x361e2058467175a 0x363e2098cd71159 0xeea6c8caab0f71 0xb7444a80298052) (w 0xb2c0f787f09b27 0x365e6c887449b2b 0xd9c18188b115bd 0x364439a88b180be)) (q (w 0x115c5f7845907f2 0xef44538d8f01ca 0x5744924d998e22 0x1c6c10082cb12fe) (w 0x1c82492c29d0dea 0x101c18e8d8b1146 0xfe42c88925081e 0x15dc20d8c2e9b37)))) (q (q (q (w 0x174438581cb02ba 0x35fc6ca82cb0fe2 0x6c464b41cb9b22 0x72c137897f0e1e) (w 0x3fc6cd829d1956 0x3664388870d0202 0x30be40b872e8397 0xef430888a71b1e)) (q (w 0x229c3924c978396 0x333465c4c97992e 0xc9416b4cb9845a 0x9526c7c8a31366) (w 0x1a846c74d99840a 0x32e4089811515ba 0x38265cc41b01b6 0x1c3c65c8d8f80ce))) (q (q (w 0x17ec655871b0e42 0x325c0e584950c22 0x5746cc41cb8e1a 0xa144bf8229197e) (w 0x64264bc59104de 0x44c6584cb982ba 0x194431186651963 0x1f407d46658ca6)) (q (w 0x3ec1a980909b33 0xb64248407d80fa 0x57461b4d9b89f2 0x1fc616585d10fe2) (w 0xf520e5c1cb0e29 0x25fc156857b0102 0x2dc156c29d0fe2 0x184c2058591077a))))) (q (q (q (q (w 0x6542a343d59b1e 0xf5438647f1833a 0xb3a0e5c1cb0212 0x1c421eac2c91a12) (w 0x34fc60a41cb8396 0x12c3794c1582b2 0x5f25cec4c3173a 0x71c0c8417d96ae)) (q (w 0x5642c88ba0838f 0x173c0d4817a96af 0x92c2bb82b9197e 0xae614a8159169e) (w 0xc725d0c60d1a39 0x4ac44a4c37887e 0x1e7c4424d0988de 0x177414585050722))) (q (q (w 0x106c40a855f0f2e 0xd6c0be43918b22 0x1e7c11586f3021a 0x5f60ac82050af6) (w 0x15ec0be893b16ad 0xb543f7417d8b22 0x1ac23f7c11b1772 0xf144cc839517aa)) (q (w 0x221620d834f102b 0x434116826f0c41 0x14414a82bb02f2 0x261c06f80e101fe) (w 0x24425abc1590b22 0x33dc3a28911853a 0x363439f881701fe 0x12546828b570e72)))) (q (q (q (w 0xae25abc4c102b2 0x3fc06f80b7192e 0x244c07042b9852a 0xaec0c0805102fa) (w 0x164415c86110bf6 0x2aac077417d82b2 0x1ce41c8874481df 0x34140ac83bd02fa)) (q (w 0x3be0e58b5701de 0x3644509840f1ab9 0x5f63aa89eb0b12 0x16242fc8439175d) (w 0x3bc38841cb8b62 0xfc432580e881df 0xfc610482288573 0xa2c25b857b16b5))) (q (q (w 0x1f2c3cb82e10a0a 0x17e62c883c50792 0x1e5c282890f0785 0x102c0e5464b8bc6) (w 0x199c15c83c48397 0x2fcc0a683970186 0x6e402b805f04ae 0x2c841228bcf101a)) (q (w 0x2fca061c0c1040e 0x30c38742b9872e 0x243e0b380ef092a 0x214c5aa8b690f95) (w 0x1f5403b80c29227 0x1c8a03bc0c1040e 0x243c5e780771832 0x361203bc0ef092a)))))) (q (q (q (q (q (w 0xa3c15c40ef8b06 0x3045b98b55078a 0x106c06089128573 0x244e01d83c8921f) (w 0x2b12555c0c5048a 0x35ea5abc47f08d2 0x454377487d90fa 0x2ebe16c831c8ddf)) (q (w 0x1c5a1c8c1590721 0xb4426b84ed0dc2 0x1eae1f083bb0f56 0xc3c18682d31045) (w 0x26641a386369047 0x92a31bc3c90f96 0x33d414a4c978096 0x78c4b64cf78e22))) (q (q (w 0x19943588103064e 0xf0417480e30c4a 0x118c1b286351096 0x19c209841f19ea) (w 0xdc43404665869e 0xe4c1ca86b10772 0xab24ccc3c51332 0x19944cc80b719ea)) (q (w 0x1c5438d840b069e 0x164424a83bd0e1a 0x2b4054871119ee 0x208a156c0770156) (w 0x107c2108cf5167e 0x188c2e046658826 0x199431b80bf0b83 0x45444f81770366)))) (q (q (q (w 0x102c6c4871700ce 0x14d424a870d0e2a 0xab467b80ab015a 0x56448842ad80ee) (w 0xfe44cc46658e22 0x205c1a788a301ae 0x1c3438d841b0152 0xab4488c665015a)) (q (w 0xef43d54b3f80ee 0x40449247ab8896 0x1eac1fc845701fe 0x199420d87110e1a) (w 0x2a41568b3f0a6a 0x184c38a42ad80ee 0x3741874665855a 0x244630889108f57))) (q (q (w 0xc94492c69b05ad 0x35c31a861f110a 0x205c1bb88a305d2 0x106c05580ad1092) (w 0x1dc4888664910b 0xc7c18542ad855a 0x15605f80548ccb 0x1c3a488c0bf14f1)) (q (w 0x7043cb42ad855a 0x18de31b87cb078a 0xd941dc82d10611 0x1c54309840b08c6) (w 0x214c1e480ff0826 0xc401d839301c6 0x9140b38bf316fa 0x2c8414782070182))))) (q (q (q (q (w 0x4540878b7694f3 0x81c13782270e1a 0x112c3098d4c967f 0x221431b4b778e2a) (w 0x2ddc20d8aab0572 0xa3c1468a79167e 0x3040548b210516 0x221605580ad040e)) (q (w 0x2d5415c803b10a5 0x221253cc41b0182 0xab603b82ad092a 0x3045aa89130571) (w 0x9f453189768573 0xab43874885850a 0x1c441c88714855b 0x130c60a89928723))) (q (q (w 0x130c07783909227 0x22e443340ef855a 0xe4638a860b07be 0x182e15680770152) (w 0x35dc433c3df0e29 0x3fc44d870c9557 0x18342fc815d1a26 0x106c1e287970516)) (q (w 0x1c6a59fc3910e22 0x2cfc06b88199032 0xab45a480a90722 0x29e2077c0ef00ee) (w 0xe46056849502ce 0xd3c20d80c11331 0x2b40548c9b0e1a 0x2b424a86370722)))) (q (q (q (w 0x1dc305841b0182 0x243c555407781de 0x3bc1568077097e 0x72c38a40778e1e) (w 0x1dc39040ef8e42 0x17cc62b87108397 0xc742938447113a 0x16c46c88407081e)) (q (w 0x365a0e5c1cb0b12 0x2e62156c1cb00ee 0x101c207831d088e 0x1dc3a28495055a) (w 0xdec02940778396 0xab61ca83c480a7 0xe5c6194391883e 0xa3c09c881e8c17))) (q (q (w 0x26660628a0e913b 0x17343b284d70ddd 0x2a44d34a0f954e 0x1b9e3fd86e714f3) (w 0x2b1a04bc679012d 0xb7c5a54aab89da 0x2cfe2c68d8a85bf 0x1fda5bbcb8d1575)) (q (w 0xa5466b8d3901e6 0x17ba5ccc2a50b1a 0x26ac21f87b90fb6 0xa945848a6d063a) (w 0x13b425c8b668fb7 0x15bc2be824c96cf 0x30ce2b183c2982b 0x322a53cca790dc1))))))) (q (q (q (q (q (q (w 0x15ac6644c5786de 0x1f345e98d7f13de 0x11cc4dd4c8b8506 0x3045fe4cc98506) (w 0x6445ac872f0282 0x1dec66487731616 0x17bc2c485050a5a 0x292c2238d650e9e)) (q (w 0x1f04203840f063a 0x292e15287db0e7e 0x1c8253bca770921 0x18c3834b0b9496) (w 0x33261cf857e96b3 0x133a380c37d0e01 0xc7267bc7f91b22 0x28410e4d1389f2))) (q (q (w 0x1c62050c57f0772 0x2e6405083930f1e 0x33dc19b8ba108e2 0x1ee413e8d130f46) (w 0x104c2c08d650f5e 0x16c41528ae5087e 0xa942c08d651356 0x2b9653e83b28143)) (q (w 0x33de126813712e1 0x271469cc85d0de9 0x26aa4e2c4f50f6a 0x27142ea85cf1782) (w 0x1c5c25f81151756 0x1c340608c270e32 0x356c37a49c5840e 0x1c446b382e700ce)))) (q (q (q (w 0x29024e2c9c50e1a 0x2d2438c4bab8366 0x2a8c56849c5938a 0xeac24549c5938a) (w 0x356a1d5c4ed0f66 0x234401a4aa380c6 0x173a01ac2830b3a 0x15dc6b649b7936e)) (q (w 0x270c53183ad0462 0x9fe141803504fe 0x1314568856d0755 0x26da13fc03504fe) (w 0xeb411882370aee 0xd414189c3081e 0x1d946228766806b 0x283a1d5c7390e52))) (q (q (w 0x1b824dbc6e70aea 0x135c1dc86e185a2 0x17442ea8a0f8aea 0x1fec05489b704de) (w 0x15945c08aa4936f 0x102c37388130aea 0x283c2e84aa5822a 0x2a4552826f1266)) (q (w 0x212a507c40b0ff6 0x1cf44ca8bcd10b6 0x134639d872309a2 0x216e442810907a9) (w 0x22161dc80a9131d 0x263e2488c5d0771 0x9f44bf8a631a45 0x2b462158afc954b))))) (q (q (q (q (w 0x15d414189a70475 0x25fc5e4423b8f9a 0x2c261528b08934f 0xb7a5a4c2a30869) (w 0x209216fc40b0056 0x2f5c4968d2d041a 0x11ac3448117048a 0x141458341178282)) (q (w 0x24b65c688cc904b 0x1c32583c2831a65 0x311438b4b81984e 0x2e362df8b8115f2) (w 0x2e34077c0ef0e31 0x2e365a684d70bae 0x44465b80c1022d 0x1cfc6c8873d0d12))) (q (q (w 0x16fc5c687230e76 0x1f045a684d70bae 0x1bbc3b941178816 0x2e04077473b8e5e) (w 0x3be66b85d70e22 0x26545c0c1411125 0x1c8c39b8d910e7a 0x344c21585d701de)) (q (w 0x3be20587c1169a 0x1c8e0a082e71125 0x25fc39bc52d1691 0x3b236dc40b0db6) (w 0x28e07d80f90146 0x14ac0af82f7096d 0x23341458afa85ef 0x2d239ec0c1186a)))) (q (q (q (w 0x15d416f4b49813e 0x2d362ba8b4a85bf 0x2d325c6c56b1b09 0x102c49985d1090a) (w 0x344c5998b4a890b 0x2e32599c40b175e 0xf7c20585d1090a 0xb4c61c8a38890b)) (q (w 0x45441d88130d12 0x2f4c4f74a3988d6 0x2d3620983c89697 0x50417388f919b9) (w 0x3045a6873c91f3 0x2d3614686768e7b 0x1e6c3c7823f0f2d 0xef439a88ad1576))) (q (q (w 0x1c625c6cbb70e52 0x2e345e0c21f00ee 0xe542888a38971b 0x2f263c78bcd0ace) (w 0x199c5b8836f0ce9 0x2f3413683950a22 0x22b4173879b0f1e 0x2dc623583bd0e6a)) (q (w 0x16fc390841b1791 0x1cb25b8cb710a6a 0x2dc45e04bd780ee 0xc5466d8a3896e3) (w 0x2f2419382d5083e 0x1d9c1d5883b18e2 0x26ac3b78077067a 0x2e345b88729136e)))))) (q (q (q (q (q (w 0x87c3ed85350b7e 0x2dc4b287968757 0x2aec3cd878f026e 0x1dc3b8483b8836) (w 0xeae1d5871692cb 0x24f24dbc5351615 0x2cc5724a39964e 0x1f3411d85d50aea)) (q (w 0x80437c423b8506 0x134603b84d11532 0x2aee22b80ff1279 0x13441f08a390475) (w 0x26dc20d8595077a 0x8ee38b87150756 0x1c821d5c2831385 0xa346be44d18fb6))) (q (q (w 0x26de10389990c16 0xd4c22c80ff0145 0x2ebc552836506ae 0x16d42ba84ed110a) (w 0x178414587d70b66 0x134420d8aa70b46 0x155c4ca8b1e86a7 0x2d9c4c78a6305a2)) (q (w 0x1f5c2768283050a 0x2a9c2da85750ae6 0x168c2ee850506a6 0xd4e268841b154e) (w 0x89c4cc86cd0f39 0x1b36103860b136e 0x221607f894d12fd 0x17742828d750aad)))) (q (q (q (w 0x13b444289370b46 0x6ac01048858836 0xd9444241ab811e 0xd4c1fc845708aa) (w 0x1c5411d84d10836 0xd4e1bb853e8477 0x106c13788170e75 0x9bc377871689a3)) (q (w 0x1bbe26b870d0e1e 0x1de439a86e70e89 0x12b40af82fa8e77 0x1cb40afc4d5095e) (w 0xef439788db12fe 0x1b9c29b8772910b 0x106c22c826f09a2 0x134440b873e89a3))) (q (q (w 0x106c2ee8505110a 0x15d42d1826f0e76 0x1ebc2e6856b0ae6 0x25fa4a6c5950dde) (w 0x1b9c3a5891f923e 0x25fa366c26f0d9a 0x3fc366899b02be 0x17742828885129a)) (q (w 0x15d42d1873b0836 0x1734601856b0ae6 0x16541de86ef0f5e 0x57e11d828304de) (w 0x106c39788db17ad 0x1bbe03b899a8dcf 0x106c2ee86e709a2 0x16c413785750e76))))) (q (q (q (q (w 0x134618b87a30b46 0x134407f86cd0e1d 0x9bc39d841b0dce 0x168c2bb85750ad6) (w 0xa0c18b87a30b62 0x820afc23b02be 0x17ba010c9c700fe 0xa144bf87950a5a)) (q (w 0x8240d88be680ff 0x454409897f0aca 0x1fc3bc87450f0e 0x106420a826f063a) (w 0x1ea2268c4130836 0x454409822d01ae 0x9f4010897e8a5b 0xdf437c8021850a))) (q (q (w 0x1c02366c3650e7e 0x1b3429687730042 0x115407f8365063a 0xa0c13784d108ae) (w 0xfe4203840f0e1a 0x285a010c23b02be 0x4144f8415f81fe 0x116c1b2837d0dee)) (q (w 0x14040d281af02be 0x1ee419c83f91356 0x1da0d7c72f0f9e 0x168c46d872d1386) (w 0x22b439a872f0ba2 0x1cd464d83bd035e 0x1fea0d7c72f035e 0x270c3a244d194f2)))) (q (q (q (w 0x1de426b857509a2 0x14b63dc85d50ba2 0x1f3c28082a5180d 0x69463e46cd81fe) (w 0x1c2a373c7cf0a02 0x1b9c3c3837d1246 0x116c36687208dcf 0x14b420783f90dce)) (q (w 0x236c4b2452d835e 0x17442d1841b0ee6 0x1b3426886ee8d9b 0x17742ba85d509ae) (w 0x270c2e885a30836 0x8ec010852d035e 0xc7c55b873e89a3 0x1e5c23f847d022a))) (q (q (w 0x1dcc1ba8ab688fb 0x135c280819308fa 0x1e5c2d1855d0b9e 0x64e20d85e10ffa) (w 0x1dc38c85070e35 0x11546a7819288fb 0x103c55d841b08ae 0x106c0d784d107f2)) (q (w 0x8611d80210a5a 0x64e43285890e31 0x64a0d7c2830e1d 0x1fc18e4193984e) (w 0x337c59f8c3680ff 0x13e40c985b10e22 0x64e39081af0f5e 0x1fa268c413194d)))))))))) (q (q (q (q (q (q (w 0x1c8420784070656 0x1fe38680210326 0x4142828ad50595 0xdf420986f70bde) (w 0x15020c9c45b08ae 0x64c0af81d9104a 0x1ee426b83f91356 0x1cbc39a8d610f9e)) (q (w 0x14145c3854082bf 0x104c0c9c2a50bde 0x2efa195c71b08ae 0xaac103877b016e) (w 0x35943a78589088e 0x3fc18e8d61167e 0x64c1fc84d08557 0x16c42e887cf09ae))) (q (q (w 0x57c19582ab0327 0x13e427d84d70476 0x101c1fc80210f9e 0x292c03f85b10ba2) (w 0x86390807f0326 0x1f2c2b080d70451 0x9bc20d847d0bba 0x8440c81af0506)) (q (w 0x157c4b3407f8476 0x157c3c7415f91b6 0x106c617419391b6 0xcae1bc87048557) (w 0x16541f08a21114d 0x115c1fc85d10aea 0x1fc155841b077a 0x122a155c23b0042)))) (q (q (q (w 0x5845ad437d89ae 0x103e4ba85d0880f 0x151c2f081d91445 0x17542e884d70b46) (w 0x106c1bb88a307f2 0x13460a08c9e88fb 0x8411d847d0e35 0x8615580ff00fe)) (q (w 0xc7203fc14117f9 0x15ac2d9880b05ee 0x11bc2e8848913de 0xbde08282cc8557) (w 0x1fa23ecc291745 0x8438a407f8a0e 0x14b602e8adc8043 0x1c8202ec05d1119))) (q (q (w 0x70428a45cf8836 0x157c3cb86cd8bba 0x124c23784d28dcf 0xb4426b810d0922) (w 0x1944a9854702ee 0x189432a406583c6 0x84308871a8ddf 0x1a041d946f78896)) (q (w 0x1be61fc83770726 0x1c6403b82530e21 0x277c2b787fd0516 0x30416883250766) (w 0x1be41e280b70c6a 0xfe4390834f0326 0x1c341bb85bf08aa 0x16541f080210bf6))))) (q (q (q (q (w 0x1bdc2e7844b077a 0x15be22580210bf6 0xb9c2b1826d0791 0x147c4d346f78f1e) (w 0x115c1b283f90ab2 0x1f6a28fc61108b2 0x319c35845598c22 0x1bdc2af83950cd2)) (q (w 0xb8c40a46f78f1e 0x19d40de8a8a8df3 0x27e2380cbcd12e2 0x5c16b470b8bf6) (w 0x12da39dc30d060e 0x1f6c38d473f8ae6 0x1d162eb85bf0dd6 0x1c643cac2e70e79))) (q (q (w 0x1e5e10f80770bf6 0x1e8e29f832913bd 0x1ea605680ab0c5d 0x37c05487ed0e1d) (w 0x6c51d47af8182 0x17c3338bcf0cea 0xb9c1718bf3029a 0x7f437a47b98076)) (q (w 0x6bc15285fb0596 0x1e5c3d780ff0202 0x1e8c22d47978ade 0x6e41ca87b88f47) (w 0x2d5430583c9078a 0x3042b7816716e6 0x2e622e7c7970b9e 0x2a34414460b8ab2)))) (q (q (q (w 0x1e5e2c68211050e 0xefe2b183bf093d 0x182a24fc8170e89 0x1bdc390460b8bf6) (w 0x2fbc2e7856f02ce 0x182c2b7449f893e 0x2152305c5cf0e9a 0x269c14d87f71162)) (q (w 0x173c3a6856f0c22 0x115c1fc845917de 0x127c03b860b0f02 0x1bdc40b877a8def) (w 0x1d3a37bc077093e 0x9b23a2c5fb1af2 0xf0456e80150da6 0x1e8a136c0df01ca))) (q (q (w 0x9b21e0c4150832 0x2ac656426d8cda 0xf02136c26d015a 0xefc136841506d6) (w 0x15643a2870b0a0a 0x173c2b781670b7e 0x16fc3a187210826 0x1bdc20d84130b9e)) (q (w 0x9b4305878084db 0x9b603b86f70836 0x2f421b5c6410e9d 0x2e142e883a708e2) (w 0xdac10887970462 0xd321b5c5b10bf6 0xd361418a5d0c22 0x27ac4e08b071375)))))) (q (q (w 0xdac29a85fb0506 0x29843f487e286d7 0xdac3aa83a7933a 0x15bc24f841b0826) (w 0xdae24a826d0b9e 0xf0600a80170905 0x127e0ff84c10a3d 0x116424f83770e9d)) (w 0xdac2e7874d0ade 0x93f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,224859053506566),(9,26391030702085),(15,1026920227353051177),(16,9445872499601592754263),(19,68726725247067),(20,990910678431998085),(21,120960776290437),(26,77380587629365828127203496),(34,8191210153272293900423),(35,126457663250575),(39,7305658333200229924999),(41,62127104729095),(42,47831507533831),(44,26391030841351),(46,29139809861637),(48,30239321489415),(50,614090803484090946724596883473),(55,22542538678277),(56,33853944789827131569438764),(59,139103724535895),(62,62568921720526574835605640),(63,4685981958108659130390),(64,9076838540038198648975),(66,139103322169477),(69,572024229395554336),(70,6493974569610130817159),(75,33854018585804027250196524),(80,77380661434361470082515031),(81,8191336257911895883918),(83,99516138307731),(87,234199826416320516),(97,3763527634444456624148),(103,104465886920839),(117,9224227824150620029075),(119,631425893043256774429959258199),(139,631425893449098665295811969111),(142,10773132750418941878293),(144,88255274414892394825711620),(154,574473093641755076055350427813),(165,17531416839961858464342022),(167,27204041017110589860069415),(175,6752080350259691896919),(177,609136625549358428175966994566),(180,4685981960860659916841),(181,8892375605650314944687),(182,56631627014151),(183,887312492832915590),(190,1139537711532589110),(196,220455974060076),(201,572019281996005463),(211,140752589291685),(213,62871669742819887916654734),(215,16980090932),(221,30239925592079),(223,1139534412930949280),(227,105015844151468),(229,1139537711398051893),(231,56628540219439),(234,140204511772897),(285,77380587593328230988193879),(293,104465886920854),(297,1107989974220185750),(303,68726255132717),(308,1108009767241474203),(309,563017031214342189),(310,9334863215756923559968),(314,37782953708079925550268453),(316,1148550411030290613),(319,9445872513350387540136),(324,138551150149807),(329,120960709066900),(330,1153060605110067360),(340,140200551833772),(341,5192923326018621713384269925490860),(342,51683154124822),(346,105015642857649),(348,38387158331941710465400836),(349,9482734440012236267686),(367,9335183030162929942732),(379,140750240481425),(394,224306412503116),(400,51132458647620),(405,1080943082923106385),(407,1153060607324987597),(409,594278926303732231058777817224),(410,1153060606586691772),(420,38387453479846891496267846),(422,1139543209158287529),(423,69826572378191),(425,62129789829217),(437,9334597493483304050720),(438,563012082606833724),(446,1044961022799544429),(448,123709689569425),(451,1013429776953229457),(453,118209647927445),(455,131956429430928),(456,69825095983126),(461,1751949738842415122),(465,1148538315999994054),(466,999917878961954963),(467,139100503318697),(469,9445872501804106162344),(479,495452590235639891),(480,59380405968901),(487,999917878962077846),(490,1153060607593250976),(500,441403896880578610),(501,432396696753373211),(503,968378385771700374),(504,32989308690452),(505,999917878962077719),(507,628941247698974383220416757902),(512,53331616120840),(515,1040435979809603719),(518,139103322218702),(519,9445872497405791338684),(520,138553499295951),(530,4649011904371877331020),(531,4649007398023202455628),(538,9445881514501254799550),(548,9076816018191838306482),(550,103366241173637),(566,213861857525859),(571,6510116881),(574,4685972942113311342614),(576,55531914207237),(578,9445872513349582594236),(580,77380587539282837779161236),(591,76471273250457013111676960),(595,131407277514886),(600,125358822563987),(602,1148557009912176828),(616,4685981958111276490793),(628,56631425687559),(629,37480722248671019093557292),(632,1085493419445690537),(635,633898146676441616215547707565),(638,71637304344289428509073540),(662,1842020079101992969),(668,563003834994483255),(669,572025879736918076),(673,4169450593401734242312),(676,9408979020804653916343),(677,1148557009711145150),(678,1148553161084838065),(679,16980582625),(681,9445818464106941382829),(695,1139503072822435927),(727,1153024870982221999),(733,105007051849766),(736,252556090025577527100190015492),(743,1139477232688488503),(748,140750106321072),(759,1153061708313116862),(760,1121500773102297238),(764,69822218338743175975985174),(767,1148554810687815905),(783,213856219611140),(784,103366375375008),(785,216055242866692),(786,218254266122244),(787,140750106255527),(788,213858904293420),(789,222652312633348),(790,3318039),(791,224851335888900),(792,1107986125795016852),(793,9445872497403442266260),(794,5369266217),(795,38387527302855832113430532),(796,33853944789819433645621292),(797,69826370846779),(798,9298167939327409668244),(799,572019282331623504),(801,3186967),(802,3252503),(803,3173083187703512612868),(804,1153060608666992819),(805,609136323133165828765366542398),(807,3350811),(811,3318049),(812,3350817),(814,3219749),(815,3252517),(817,3350821),(818,44535388880904),(820,3252519),(821,255045269358156281734655688708),(823,216057927548972),(824,213861052039244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(832,13221101609),(834,3350833),(836,59380540940324),(837,558479892791279660),(839,9408947493957323702462),(843,3350847),(844,1040435979809554582),(846,3252549),(847,3318085),(849,3187015),(851,3252551),(852,1108007568553853078),(854,220458121805900),(855,222657145061452),(856,217709342736460),(857,1787978535861379090),(858,1801492083522560018),(859,3320801288466613714948),(860,218259904036963),(861,216060880781411),(862,222108194734179),(863,9445881518900375175340),(865,1148553161084747948),(866,3318109),(867,56630687973398),(868,3318111),(869,1153060609002791128),(870,906210496653181138927253831743),(871,3285359),(872,140204712583328),(875,486444288650321940),(877,1153061709319774415),(880,887268506998317097),(883,110621398472192531379150926),(884,18135842856281025699545094),(885,141295700902000),(887,158880638222340),(888,8560329705973257527462),(889,8560329705973257527465),(892,34155881069802362008420356),(896,311994743623349231121865490508),(913,56630687752233),(923,1153061707440578735),(925,1459221260218761286),(926,9445881440274957778999),(927,9261373541367915528358),(967,56631157776466),(968,69827377741886),(969,9445881516150925017260),(970,1153061699252314167),(972,9408812373322977894598),(973,56631157776406),(974,314454301432251563378183651334),(975,1071984270166614182),(976,572024230469492798),(978,2147663889),(979,15101321420),(980,224853684822022),(981,43985028784149),(982,34088551882774),(984,141303955292256),(985,1139547611097506012),(986,1564844),(987,60480052568134),(989,136350247354464),(990,141295700902008),(991,192970331111500),(992,140204712886453),(993,1148557009912398040),(994,140200014823574),(995,140200014921878),(996,9076811512942943682583),(997,572017632124526614),(998,1153060609606779061),(1000,846776247426293908),(1001,1044937379474096264),(1002,30240126828564),(1003,9445872508951536042172),(1004,3320765255823988736044),(1006,140754200305879),(1007,140754200232119),(1008,12617949331),(1010,120960776331412),(1011,1148522370866495638),(1013,140202833264782),(1015,55528894136325),(1016,62127776047141),(1017,105015844151461),(1018,8781695141206178586793),(1020,140204713124072),(1022,69825498669118),(1023,116010759012502),(1024,77380587521269540660576461),(1025,17114800344),(1026,140204712927420),(1027,572019281996005438),(1028,968374537145335958),(1029,12147925126),(1030,32989040254996),(1031,1108009218291196054),(1032,69827377725500),(1033,454896551270432809),(1035,62128917299232),(1037,201766424133708),(1038,33854018585810625662386222),(1039,34088551882790),(1040,9445881522749001547998),(1041,250091091976681944363867111428),(1043,76171182117838041390874820),(1044,139100905971886),(1045,454892702644117542),(1046,274751466596843564),(1047,91812912316438),(1048,76171182117838041390874757),(1049,563012082606932016),(1050,32989040255012),(1051,563012082606768164),(1052,103912238432364),(1053,824228557710172247),(1054,9224412492627606724791),(1055,67623992074276),(1056,62128917282848),(1057,140754200363223),(1058,140204578291884),(1059,508960088904769543),(1060,62128917102633),(1061,5369282601),(1062,109408991060009),(1063,572013784035156023),(1064,30240126844950),(1065,572010484829044791),(1066,10133700616),(1067,139104932921575),(1068,1148554809681158351),(1069,1153060609002840284),(1070,53329065590801),(1071,4698177577),(1072,38085258954455229361668140),(1073,563017029805252677),(1075,16711884896),(1076,103366375415972),(1077,1040433780048076967),(1078,8117535747723531919430),(1079,495452588020785190),(1080,4612194984565687418948),(1081,10804690952),(1082,12685058222),(1083,103366375415941),(1084,99517749108884),(1085,167681563672652),(1086,5192923327529889708911492072898728),(1087,69825297104947),(1088,104465417109565),(1089,47834259308599),(1091,30238717313031),(1092,9999482902),(1093,9445881522749001547966),(1094,29139205685253),(1095,118761349423125),(1096,391851654179504150),(1097,47833453879334),(1098,1044961022799282309),(1099,16712007895),(1100,1121523314164293729),(1101,2751725590),(1102,571987392802971689),(1103,454892702174330888),(1104,98410317651988),(1105,572019281593335895),(1106,53332622442513),(1107,2751725588),(1108,999903581619470359),(1109,55528894308390),(1110,9371909852130196578344),(1111,1126035161940942995),(1113,1148553160883421371),(1114,563017031214735452),(1115,572024230469419055),(1116,1153058409308528856),(1117,1153058410315186401),(1118,3221561382),(1119,59380406312996),(1120,1044961022799282285),(1121,118761685811348),(1122,9408965508355497320620),(1123,9445818464106941358256),(1124,16980385961),(1125,60480052420678),(1126,495452589698629654),(1127,1153025970359500945),(1128,77380587629359780008001717),(1129,1153061704957165713),(1130,9445872500152691237024),(1131,62127104729096),(1132,77681158607051135227404424),(1133,572024230469492830),(1134,16711999713),(1135,1121523316177813670),(1136,16711950551),(1137,74357239914028594649227462),(1138,123709488136340),(1139,9076811514592278274246),(1140,1108004270018969750),(1141,140754200305847),(1142,9335137996365679403184),(1143,60480052568102),(1144,1026924081684324520),(1145,1107994922022486151),(1146,1144046262788087982),(1147,38387490413869084560539692),(1148,4685936913316292501545),(1149,8781695141208258961583),(1150,495452588557656105),(1151,572019281996062758),(1152,140203907260576),(1153,67627347927110),(1154,9445872500154570506400),(1155,69827377872990),(1156,140753663131808),(1157,77380144799408473029337248),(1158,4686036006804967432272),(1159,8560329651540653170743),(1160,5838733319),(1161,9187518997881305768086),(1162,118760410349661),(1163,136904701681880),(1164,1153058409979633880),(1165,62126970511368),(1166,62126970707985),(1167,77380587615826988678660256),(1168,17181352081),(1169,17181409425),(1170,1747451636101980164),(1171,139104395649184),(1172,9076843046387409543207),(1173,127005875388591),(1174,633902376145341804362129260566),(1175,139104999973052),(1176,1153024870982090897),(1177,1153060608667295932),(1178,140200014921894),(1179,9445872513900143747260),(1180,1080981565830127687),(1181,9076843046387410083975),(1182,9445872501801488810144),(1183,572025879736934494),(1184,9445881518900173889726),(1185,77380661366797577248817318),(1186,124807187701924),(1187,13221101576),(1188,124806717800596),(1189,77380587521266241387331744),(1191,69827377856604),(1192,8892371100950437871782),(1194,132503836205233),(1195,1040432131183132807),(1196,1153054008040399008),(1197,60480052453414),(1198,1031423832416747653),(1199,9445881522745175892149),(1200,1107986125795221654),(1201,572019281995628561),(1204,572019282331623472),(1205,9408965512751395758175),(1206,62129655119889),(1207,56631627399206),(1208,56631627538470),(1209,140200014946454),(1211,140752589291692),(1212,1121500773102297223),(1213,1139534415280095380),(1214,1148555909729329329),(1215,16980091054),(1216,55530034888709),(1217,1153061707843035311),(1218,9076870068535266418886),(1219,12282282007),(1220,69827377872958),(1221,56631627382820),(1222,1153054007906115744),(1224,47834259185671),(1225,140754200363191),(1227,1787976885586771972),(1228,391843407506776071),(1231,77380144799411771899838671),(1232,17114603735),(1233,1153061708514443439),(1234,139103321907345),(1235,1153060609002799278),(1236,4612194980714644938793),(1237,16980353230),(1238,563017029805285453),(1239,633902378359595187678180262094),(1240,563009333827960868),(1241,62128917086216),(1242,508960090381459488),(1244,1080994217999442085),(1245,77380587620358628872519861),(1246,17181909207),(1247,31131979875570177766735876),(1249,77380587534779238151790760),(1250,5192923331459230443344087829110837),(1251,12483698833),(1252,218256749289476),(1253,1026939476390346884),(1254,4685981958111746252841),(1255,4612172457768168833068),(1256,56631426277455),(1257,508967237811044429),(1258,9261373529272213880982),(1259,495452590638030889),(1260,68726255394893),(1261,125355130912784),(1262,9445872508951535780027),(1263,558497487125069900),(1264,135254360121522),(1265,4161200147),(1266,14429905077),(1267,633902378470248625024578281678),(1268,4501460462632102674469),(1269,12818825270),(1270,45633893752854),(1271,9445872497403442348204),(1273,558498586838024268),(1274,463924642386993193),(1275,463926291654434857),(1277,3221561380),(1278,9445881522749269713084),(1279,139103053660364),(1280,990910679371653253),(1281,14967038156),(1282,572019281996062790),(1283,4169419068205819101221),(1284,454893802491289620),(1285,69822679752751),(1286,567488191557648428),(1287,77380587593328776247156777),(1288,1148550408748531872),(1289,1148557009710989502),(1290,130299712094288),(1292,77380587633869974691815598),(1293,8523395679932774531204),(1294,1787959291991605252),(1295,567488191758975020),(1298,981903480117117076),(1299,68725651243067),(1300,9408965508355497582782),(1301,14429642884),(1302,69827176046639),(1303,69825296998447),(1304,140204713017532),(1305,633902378211985201893505482950),(1306,1824027674583752780),(1307,1783495277937418316),(1310,136903963369620),(1311,167679415926828),(1312,4132331908230449299472),(1313,486444287844851717),(1314,314470621930798349222781698064),(1315,140202162446514),(1316,103366375415956),(1318,1148557009912430780),(1319,139100503318692),(1320,234198726703366148),(1321,118209782145156),(1322,30239858483222),(1323,12685058172),(1324,247725470584791078),(1325,2662705),(1327,77078245480477032680317118),(1328,139100503318676),(1329,16174760113),(1330,138000857333908),(1331,77380661380308928101482672),(1332,56628540153892),(1333,454917444944371744),(1334,1153061709319905485),(1335,96114288681857373186736174),(1336,9076798001593969721415),(1337,9445881516150925017278),(1338,9076798001593969074199),(1339,584376917884796147473245946020),(1341,68726255534157),(1342,130307430326404),(1343,6375989316),(1344,463924644199129120),(1345,2990405),(1346,463901001544548359),(1347,255033179546539802133392408580),(1348,56631426162767),(1351,563017029805056045),(1352,131407076188294),(1353,123709890871500),(1354,15101305038),(1355,1013428677508710596),(1356,6510329873),(1357,100616454529047),(1358,104465885880343),(1359,140204444491992),(1360,563012083211083824),(1361,6510133265),(1363,9445872513900143747292),(1364,140203907670193),(1365,1139543212379906212),(1366,139104933036248),(1367,74357424381469331744276614),(1368,62129319985231),(1369,4990064567963310287404147288637574),(1370,8412530547011919970436),(1372,855787294904549521),(1374,6752080356856761688151),(1375,8892375604550803300525),(1376,572025879736918108),(1377,140754200436967),(1378,9187550532977523703905),(1379,1085497268072390820),(1380,1153058410315260133),(1381,1121526065091354820),(1382,12282159236),(1383,9187519006128649724039),(1384,77380661420846272550281435),(1385,1148557009711145141),(1387,1121527164602982497),(1388,140754200355045),(1389,16980582615),(1390,224855966539780),(1391,3468393257657849970692),(1392,9445881522745243041965),(1393,138003475005509),(1395,140204511797470),(1396,7583858705),(1397,17114800353),(1398,1121522765952377038),(1399,7583875089),(1400,140200014946439),(1401,136904097587350),(1402,8117513251720191443078),(1403,1139547610493452469),(1404,9408852879875328360488),(1405,1153061707239112815),(1406,9445881521099398504670),(1407,441397847553171511),(1408,9445881516150522241214),(1409,8523368657784919343254),(1410,1153061708313141438),(1412,140754603090127),(1414,77379554490087314904318097),(1415,118761350340756),(1416,136904768757976),(1417,1108007568621101254),(1418,9076798002144061571207),(1419,136904097587335),(1420,9076838537839242788999),(1421,9335137996365948010660),(1422,119859250946183),(1424,47832917008437),(1425,47832447057928),(1426,74357129229057803783684231),(1428,1130525566757953671),(1429,9445881507354093682848),(1430,1139548159779504309),(1431,1153061706366836926),(1432,74357129233564152391417988),(1433,77380587539285588571783374),(1434,609136020754362200886062203014),(1435,1135039063399170237),(1436,9076798003793396162695),(1437,136904701575337),(1438,9076798003793396162710),(1439,1153061709319626935),(1440,9335137994716412084412),(1441,1148557009375502556),(1442,13503584177088541343783),(1443,140204713124056),(1444,98966181159044),(1445,9445872508950931742894),(1446,14905541203348301398060),(1447,1040432131183288470),(1448,30829748465705265861550086),(1449,8560320698775277699221),(1450,423386197419933718),(1451,616566079210716088431220105252),(1452,136349106503689),(1453,1040435979809603750),(1454,9408911461862038323398),(1455,2535603286540910613948541442342918),(1456,9408924972660920205478),(1457,38386715538020300621275180),(1458,71335183677961894102401192),(1460,1044962114592628775),(1461,118478530806414892184436742),(1462,1040457421293019305),(1463,563017031214538822),(1466,9445872513898734149806),(1467,77380661150558818061180966),(1468,563000534513369133),(1469,131957436235919),(1470,391858251249393671),(1471,100617059352726),(1472,463918595073040425),(1473,116010624778388),(1474,1031427681043259561),(1476,59928753053766),(1477,3320801288470640820242),(1479,1148554810687889640),(1480,9261373532570748764310),(1481,17114800343),(1482,572025879535558743),(1483,17114800360),(1485,140202833797270),(1486,75264155684703895750516887),(1487,131399223705680),(1488,139104932913321),(1489,51682885427238),(1490,1153058409308422313),(1491,136904768684215),(1492,508963389251969065),(1493,4132331908230315040784),(1494,9445746396616225054880),(1495,125908712800453),(1496,139103322169492),(1497,81917307691044),(1498,309518861699869851828346978320),(1499,463926290647785513),(1500,454892702778163205),(1501,56627600588807),(1502,74357719601440902302277839),(1505,454892702778335252),(1506,6912925715),(1507,33539064520742),(1509,60480052543575),(1511,47832446959624),(1513,9445872508950931742893),(1514,62129185644621),(1516,1148557009912447198),(1517,53332421533776),(1518,62127776063527),(1519,139103322169540),(1520,999917878961823879),(1521,999917878961578119),(1522,1040455223477985427),(1524,69826371084375),(1525,38386900045993434027507756),(1526,140204712927415),(1527,53332622811168),(1528,1121522215793647785),(1529,30829305680793252013326340),(1530,8781695141205171814550),(1531,247606143699950350403966746630),(1532,1153058409374793782),(1533,62129789739056),(1534,495452587550883862),(1535,572013781216305199),(1536,1044931881915957381),(1538,432396697558696012),(1540,572024230469533775),(1541,1783478785128718412),(1542,990907379897245829),(1543,572025879736934462),(1544,454892702644117512),(1545,572025878663061566),(1546,116011228913830),(1547,1148550411634647206),(1548,47832447131668),(1549,463904850171043881),(1550,4686036006804967432240),(1551,463901001410486280),(1552,2147647505),(1553,37783101318059662709833774),(1554,463901001746030614),(1557,56630687957060),(1558,9445881521099398504638),(1560,549493036447842323),(1561,54432134520902),(1562,47833453936695),(1565,31131795439656287464644612),(1566,30225285519868054475153412),(1567,135802303979684),(1568,126457663250599),(1569,34156250045217882449068076),(1571,4612194981816908029993),(1572,69827377856572),(1573,572019281995948087),(1574,508963389252026455),(1575,2576175538225075449395465706487852),(1576,123314603001751481291939888),(1577,572019281996062807),(1578,60480052510807),(1579,55531847393350),(1580,255033179546553315131432206357),(1581,140749770719392),(1583,563003286044237904),(1584,27203708975707365268570116),(1585,68723436593188),(1586,14647174208971610841094),(1587,572024229798355023),(1588,310776963134562310),(1589,1013430876867526816),(1590,309515537338333352333466976260),(1591,69825901322327),(1593,53331481591816),(1594,222657547345936),(1595,283753167957860360),(1596,143617668984422448746939432964),(1597,68726725271643),(1599,68726724976693),(1600,309517654139239919536151314476),(1601,15101255863),(1602,27203708975711765798461486),(1603,62129789599789),(1604,47834124582919),(1605,633901773564576422045146325158),(1606,30829748429675369062522886),(1607,563017031214809165),(1608,13221224527),(1609,563012083210911821),(1610,62125561405457),(1611,896320791733649543),(1612,140754603065569),(1613,995365344221339735),(1614,67627347927078),(1616,508950742586228783),(1617,56631426015279),(1618,508950742452011053),(1619,62128917299292),(1620,121503618965598),(1621,47831507435527),(1622,15089900570890291265540),(1623,572025878461669447),(1624,727939572700690847966047551493),(1625,9335079445721897148584),(1626,123616428434603792144596998),(1628,1040433780786299047),(1629,441397847553171506),(1630,74357498236005667501957255),(1631,12819292332),(1632,1107986125593870486),(1633,62129655373895),(1634,1837538475210555468),(1635,490917101146767368),(1636,1126035161941237938),(1637,9335083949869669654692),(1638,69825297096763),(1639,1148550411634647238),(1640,3763586205431351590988),(1641,1783487578738401321),(1642,37480722248671019093499948),(1644,141304223744096),(1647,1153061709118423223),(1648,2662693),(1649,1085497268072390852),(1650,626467786025566774630070681732),(1651,906210194089666827543739220009),(1652,1085491217536819360),(1653,69827377356839),(1654,237713202851774116047855476780),(1655,1318928),(1656,141304357847136),(1657,140200551882933),(1658,1319008),(1659,74355948493304299130757207),(1660,270245118056177705),(1661,508963388110798895),(1662,10847144917140509089798),(1663,83023128215684),(1664,100066363441206),(1665,8264956577926615924790),(1666,139103321907369),(1667,508967235126427693),(1668,1044962122512277637),(1669,572024230469156911),(1670,51132458631176),(1671,9076870067983295496291),(1672,572019282331172911),(1673,1139541013222342862),(1674,100615448477828),(1675,628947897750361596845895303334),(1676,490925898380771374),(1677,4095668111361614233652),(1678,140754200354985),(1679,74357830281905344559308966),(1680,47832447057940),(1682,1121528813467664553),(1683,623994323909329235073576566948),(1684,29319956398883712532529156),(1685,572024230469533743),(1686,508963389318815791),(1687,279805279438555332391464910852),(1688,1148555360443424943),(1690,5369282577),(1691,1476558855),(1692,79171347095574),(1693,9408915964910768808070),(1694,77682892794679635771465878),(1695,77682892871240829436764310),(1696,60480052453398),(1697,572019281995948054),(1698,1121531562515169449),(1699,38083487882363923601915926),(1700,311987186287242951571613777942),(1701,1153058410315161769),(1704,255033179546521786635035754500),(1705,9482766000939929952343),(1706,238718270792957957),(1707,558479892791279653),(1708,558480992504234021),(1711,1153058409374597174),(1712,140204712960191),(1713,77380661434362020241383646),(1714,9445881522749001294014),(1716,1076464776828543126),(1717,1080995317645164711),(1719,74357498236005667501695111),(1720,1139537711600148649),(1721,819743649310629911),(1722,9445872508951535780017),(1727,1153060608063275196),(1728,29139474219027),(1729,51682885648391),(1731,77380587588826834210062496),(1736,140204712976604),(1737,8560320698775479451781),(1738,77380587498733948458238097),(1740,8191286718314249896081),(1741,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c1b5817d0e99 0x9b20bec5cf093e 0x5f60be856f074e 0x1b42136c5cf0e21) (w 0x9b40be836b81fe 0x3fc493871a893f 0x1c8228fc26d02fa 0x9b424f851f02be)) (q (w 0x106c1b5872082bf 0xdac0af871886d7 0xe9c136817d00ee 0x122a0afc56f04da) (w 0x216a0bec331065a 0x8ee308823b0816 0x1292136c2e710bd 0x1d2414e88cd153a))) (q (q (w 0xb9c394873911f2 0x57c0108cd90a0e 0x3c07f80448663 0x2cc05888a7159a) (w 0x1d24681829d0152 0x141c209833111fa 0x842df8cd90326 0x1da40af82e70e52)) (q (w 0x8611d815f0ece 0x1cac08b8c530e69 0x2be2022c72f02be 0xcc630985bf0e7a) (w 0x11a41b28a1510f9 0x104c5e5810908c6 0xcc439a81930a0e 0x1cbc1738613008a)))) (q (q (q (w 0x165411d84d30e5a 0x118a022c0210816 0x64c629841313b6 0xd9438d837b0e42) (w 0x57c17381171096 0x8411d87190816 0x1b6c0774117808a 0x4467240ef82be)) (q (w 0x12942348143062a 0xb4418f834f1796 0xb9c1368bc51096 0x1c8438d850717d2) (w 0x134c08b871901de 0x11401085950476 0xeaa008c0210c26 0x3e2022c0210816))) (q (q (w 0x177c20981090516 0x27bc28381930106 0x102c39a831d1016 0x229c07f83d48107) (w 0x3b404180a90506 0x13e427d871b0162 0x168c3e080450912 0xa0c49985b30b6a)) (q (w 0x84008840b165a 0x32fc12940838476 0x3064070874d016e 0x11424484fb0152) (w 0x15ac041872d00ce 0x102c1418b2d1266 0x8430980110042 0x860af87148023))))) (q (q (q (q (w 0x4601088c90021 0x25a2022c9ed0d8d 0x17c4c04083832a 0x45e00d830a81df) (w 0x8ee05f82ef0791 0xbbe1738bc50cd5 0xcc6466823f0949 0x30d43cd85db1199)) (q (w 0xd7c07c436b8182 0x4dc14584b706c2 0x84c122824301da 0x15c4102857b042a) (w 0xd8637c83c881f3 0xee21d3c0770021 0x6a42ba8501066a 0xa0c3198b2d0baa))) (q (q (w 0x32ca1eac40b0c26 0x841d384898816 0x147e0c78b4a893f 0x42c600804100d9) (w 0x6fc0ff87d31916 0x183c5e9851f10d6 0x8420580110982 0x2222036c49f074e)) (q (w 0x6fc1ea80ff1ae6 0x84008815f1ae2 0x1b6036849f074e 0x175427c84fb0555) (w 0xe9c20586130506 0x86008806d0042 0x1df43c18d530325 0x183430885bf0f7a)))) (q (q (q (w 0x1cbc0c9873480db 0xef4394872d115a 0x1c34391871882bf 0xe9e010871c8557) (w 0x16042eb89eb0a95 0x8403683a70142 0x106c0c940a18556 0x264c3a7875507ab)) (q (w 0x1b41d389c5099e 0x1c5405082ab0042 0x27142678d5e8143 0x1b4050877d0ece) (w 0x28638782ab0042 0x84155c54f0e61 0x845078774893f 0x28424f854f0c1e))) (q (q (w 0x2fb4629878a893f 0x1e0c01087230ea2 0xaac2a780210eea 0xaae050849f0042) (w 0x84155854f0ef9 0x153c3a042ab8142 0x28601080a10556 0xaae050827f074d)) (q (w 0x2f643638505077d 0x3041dfc3c90826 0x57e173815f0e4a 0x2e043a488490e9d) (w 0x133c1d3899302be 0x8403682e70556 0x1b605084890e32 0x19c59140a180ee)))))) (q (q (q (q (q (w 0x182413f807682bf 0x183401a807684ff 0xd603683a704fe 0x1b62d6828d0bc1) (w 0x2fe213fc35b0a5d 0x2572155c4c31a7e 0x1524280449f8166 0x293425a84870352)) (q (w 0x121e4c9895f10d2 0x12d61ce83d90799 0x1892280c51d1309 0x4e463c451f815a) (w 0x152e20183b48a93 0x10b6216840308bd 0x30ca22fc32709cd 0xbea2acca890682))) (q (q (w 0x94428e83cb11e6 0x28722b7c4af0966 0x81c05580ad0a92 0x24244aa89768b9f) (w 0x1b2c1c6460b931a 0x41c22e83190636 0xc32083c40508c2 0x3821c6c0e314ea)) (q (w 0x13412a4633816e 0x19ae14285d48c83 0x184c21483d9020d 0x1b2e2158cde8cdb) (w 0x258a336c66d0e25 0x1c1c3c186d383b2 0x32fc4d28927059a 0x184c2a7877d0f16)))) (q (q (q (w 0x1bde4548d428db7 0xa1408486cb0db5 0x10143e680770ba2 0x8433686130b66) (w 0xa5449e44058cda 0x184c14a80a18142 0x4b465f82c88cdb 0x1bda365ca4f0506)) (q (w 0x64c209846306ae 0xf7c3be87830f16 0x344c65f8b3f175a 0x2a9c2e885cd050a) (w 0x1b2c03b80210816 0x64e30984050cda 0x184c2bb856b123d 0xb2c369870686af))) (q (q (w 0x1e2c3c18cbf1b2a 0x12145a084fb0efa 0x8420583570baa 0x184c36580770b62) (w 0x184c14a80a10326 0x842a787ba80ef 0x24ba03bc0770896 0x80c313824d0ad6)) (q (w 0x4b465f82c71aea 0x293c10882830c26 0x24ca050c489134a 0x33041428bdf14fa) (w 0x2c3098593019a 0x2e03b87130432 0xf6404280b512f5 0x1dc0058713073a))))) (q (q (q (q (w 0x6cc0bb400b8142 0x28608a8067113e 0x2ccc21783a51661 0x164c1ce83d9010a) (w 0x2c30984050e26 0xc72005cd0500ee 0x32e425b4077866a 0xd4418e419388de)) (q (w 0xd462178b0c852b 0x2752083c429020d 0x178a1abc5cd0ad6 0xbfa1d2c41d0a1a) (w 0xbcc5ae42ff8796 0x9f407544058a4e 0x63c10140eb8b6a 0x13460b418f831a))) (q (q (w 0x10241d9404d999e 0x12261398cf8890b 0x16d609789491129 0x128a2e6c3fb0629) (w 0x5b407180310066 0xd441c389048063 0x1961bd806482db 0x123a1a8c37513a5)) (q (w 0x74c5fa43758976 0xe1e0c5815d0d32 0x178e2d485a71845 0x1f7a313cc430a7d) (w 0x2a4318466d8c2e 0x1b2e07180e5016e 0x1c9a369c8750fa1 0x6640b846db803e)))) (q (q (q (w 0x1292088c1110d12 0xf0a37bc2e716ee 0xc8237cc39507ca 0x1efc2114321864a) (w 0x16c42fb89368e17 0x1c9e1a287d88e4b 0x1cb60a482eb0949 0x141c6078a9b1199)) (q (w 0x1cd617183c88e63 0x2a406e89470525 0x1cf651f81e48e73 0x9a3a0c28d0c75) (w 0x22fc5dc402787f6 0x253a08dc0ad0236 0x107c6c1474389ae 0x2ac1ff862b072a))) (q (q (w 0x2caa3a2c6c5015a 0x9523c5c6070212 0x14c23cbc0d3053a 0x1e8e25984ad03a2) (w 0x17bc166897d0591 0x1ee605489148f5f 0x20fa3dec1151361 0x1efe13582730232)) (q (w 0xee61fc880b0771 0x2f2a3e7c6190b39 0x31ec1e147d18a0e 0x105422a47d3872a) (w 0x10a458a47db86ee 0xf1e2af83c68fc7 0x9a23f4c21112b9 0x3322053c0a70742))))))) (q (q (q (q (q (q (w 0x2ac31147ed8b6e 0x1fee39187548fef 0xbbe02f805705dd 0x20561b783fd08b5) (w 0xa2280c2f30a01 0x185c5644029805a 0x13bc245402d8b0e 0x206620c83c889df)) (q (w 0xc72412c0ab17e5 0xa52242cbaf090a 0x118423284030812 0xd6c1af83ce852b) (w 0x15c01b80e2879f 0x147e055851e88cb 0x104c41fc0670719 0x21966b7816290b7))) (q (q (w 0x21ae2c782f311c5 0x152a43eca950051 0x15c443454b873a 0x221e14587ac910b) (w 0x1522444c46f0de1 0x2ac056889f84e2 0x9143ea88350912 0xc7c16b48a9840e)) (q (w 0x22c62148b3c915b 0x2eba1bac46f06e9 0x2c41da48bf887a 0x65411648e38742) (w 0x2a7c3b648f9832e 0x180c5334905968e 0x2e8c49483c89213 0x20e416749158182)))) (q (q (q (w 0x169426c8c1d03b2 0x20e6204831c859f 0x2fd248fcd611ac9 0xe1e1e5838711ea) (w 0x286a493c0cb001d 0x2405a49299456 0x24be1c2831c816b 0x1184233842906fe)) (q (w 0xdfc485883886ff 0x2a7a1bfc37f0806 0xf641bf446187ba 0x25a40ca868888cf) (w 0x80462d490b89ba 0x206e40d8ce68403 0x24f62c089411589 0x16624a0c20d0a91))) (q (q (w 0x24624a3c617098a 0x185c56149198c2e 0x7860f08546929b 0x1aba4a9c58713c1) (w 0x25fc6ba4955869e 0x163c280495d83e2 0xed40158cfe8a03 0x121420188b10fc6)) (q (w 0x100e2c7839d10d6 0xe8e1d18b3905f9 0x1216069859307ad 0x1f8e02f80570c49) (w 0x136667804d05f5 0x914121866719f9 0x257e3028afc9163 0x258e2c283db1625))))) (q (q (q (q (w 0x259618d842915d9 0x25724b3c4e91509 0x162c48f495d8c22 0x41403d81aa923f) (w 0x162c6b141ab83de 0x17ec48f49758bf6 0x15f412483d6923f 0x25de55c86988493)) (q (w 0x1782280c4b90a01 0xd1c18346cd8d9a 0x260620e83670bba 0xbc24c2c5f714d9) (w 0x2636183830f0066 0x95c2e28d1b120d 0x263e2d287911022 0x2661f680991715))) (q (q (w 0x9424cac2f91605 0x266e2c98219019a 0x24fa4cec611134d 0x33fc57949a58826) (w 0x3444ca49a7962e 0x66c24149b7873a 0x270665185de8907 0x241c0e08ccd0521)) (q (w 0x1abc34a85a50bc2 0x2d600680b48d2b 0x26ba3d2c1010f49 0x2e7c2f949af8b6e) (w 0xb7414949c5854a 0x27563028a7293a7 0x17b45ba81d31041 0x269c51e49db8b62)))) (q (q (q (w 0x269e1ce83db0056 0x1ac24f0c0d11649 0x2b43fb49ed8fc6 0xcfe19f85588fef) (w 0x68e13181a3038d 0x5605680150fa9 0x2a0c45641c7911a 0x740ce847b08be)) (q (w 0xbec1ac8a5e84c7 0x15660e9825486b3 0x22362c8815d11f6 0x292247dc0cd05f5) (w 0xe842bf82650162 0xe86108846f0b22 0x6b44f7c0b10469 0x5740c8812d091a))) (q (q (w 0x27c61d0821108de 0x27c4108809f04a1 0x6b411a409f8b22 0x22320d6c12d091a) (w 0x27c0d6819111f6 0x27c437884af06b6 0x11bc2c8800d0742 0x13bc18e409f8422)) (q (w 0x99c2bf839f175e 0x12ac17d804b04aa 0x5ac55f81910422 0x99e28e859108de) (w 0xe7e0b0812f001d 0xe7c1d0c895001d 0x99c259839f82c2 0x99e2c8846f013e)))))) (q (q (q (q (q (w 0xe86007812f0741 0x27c237839f095d 0xea4247439f8b22 0xaa42bf812d035a) (w 0x223412a88f50bce 0xe840b086f10096 0x164404f821108de 0x6b61cf8267073e)) (q (w 0x27e237809f0741 0x9562c882f91979 0x27e23781ad013e 0xd94182887308c5) (w 0x84414e8b5a835b 0x156204fc09f0952 0x16440c8819302ba 0x29c43c809f0422))) (q (q (w 0x11bc2c880b10422 0xc6c29840a78192 0x4b443441938b7a 0x74c133ccbf10ea) (w 0x11bc2c88161096e 0x27e1088407013e 0xc1629387ed0639 0x27c00780b30fd1)) (q (w 0x3544ab409f814e 0xe7e0968cca814f 0xdd21d4cbaf0915 0x11bc5d783a909fa) (w 0x85c3f944a98976 0x172412b8d18896f 0xa0c30988d489df 0x72405144fd8212)))) (q (q (q (w 0x19aa051c18f0406 0x159c4c8418f89fe 0x25bc5a287b68393 0x253c1918b888407) (w 0x70448344ff8642 0x17ec59f451d8f22 0x179e3028b088ab3 0x1cda335c4bd1a11)) (q (w 0x125400846f18c0e 0xbfe02582fe8023 0x3aa2dac0b30b69 0xf642a540eb852e) (w 0x99e14d8266852f 0x182a14dc5f5090d 0xb8c40c44878c36 0x182e0558d808a97))) (q (q (w 0xbba2b7c5910add 0xc6c07c42ef80ce 0x1960b3806481f3 0x1cde30185b715a1) (w 0x15cc42281c5095d 0x33442b441c58b12 0xc5420f86cc8fd3 0x20d23f6ccc50dda)) (q (w 0x1fce1398c49033a 0x1b0461183ff129d 0x185c2cd46c18ce2 0x169c1f285c89033) (w 0x223665f824c90e7 0x90a0b8ca5902e1 0x2c5246ac25904ae 0x1d3247dc58b0862))))) (q (q (q (q (w 0xd1465749578b26 0xd0c1a0890692df 0x85c27881908683 0x4438f43438af6) (w 0x6e40e084a48023 0xc34456830a894b 0x1d4c1ef8ba689e3 0x1e324c8c7610182)) (q (w 0x112c1ef890518a6 0x132c3bf87850eee 0x1ccc4c884c30992 0x35043b049918ec2) (w 0x1dfc482878d0a0e 0xf7c69287851676 0x24164c887330896 0x1f724c8cc830ea5))) (q (q (w 0x1f76482844b0f62 0x1d82482c5291089 0x1f763ee872311c2 0x160c22587b10b39) (w 0x16761ef87dd0efe 0x1d4c1ef87b10fbd 0x1e8a2cec44b0b3a 0x12743e547a385f6)) (q (w 0x3041b5841b0f97 0x15be0ac856e86d7 0x74c17d804b07ed 0x20647a835b0102) (w 0x24f20b1c2fb02c5 0x17b21fbc5fd0a36 0x23a3eec5b7087e 0x1814533408f8676)))) (q (q (q (w 0x1f7e10888088677 0x392404c28515c1 0x1472296c0df0a5a 0xa944ea493d8836) (w 0x11544b5854493e3 0x1f8c332830c92d7 0x145c37186e50cea 0x185630a88ba8a2f)) (q (w 0xc3a240c5630901 0x1002332c2d313b2 0xb6c1dd440185c6 0x27662b289f485b7) (w 0x8e415583cb16d9 0x244431742ab8bae 0x14bc42285f29223 0x1694277894e93f3))) (q (q (w 0x283e01e8d1489df 0x20f60c888451079 0x12ae1eb84ab0be5 0x11523a1c3f90e85) (w 0x134a4d6c3fd135a 0x122e24584910256 0x5e00b801d02ed 0x132248c4e103c1)) (q (w 0x2a4512404d8bce 0x2d8a50ac3e11832 0xdac5aa4a178922 0x286e04381e486d7) (w 0x12d20b2c03f02c9 0x2f469b4a1d85c2 0x26be18d89ae9443 0x14fc2a281990e79)))))))) (q (q (q (q (q (q (q (w 0x11f6060847c8333 0x21d2023c35d008d 0x23c4531435d91b2 0x23660ff828312ba) (w 0x5c2478c7d71385 0x240438741718272 0x270e43a870e9203 0x1c7a192c32510c5)) (q (w 0xa3413048638042 0x2afa511c5ad041a 0xb2a25cc46f0972 0x17b2515c28103f2) (w 0x266251cc5890b6e 0x2d4c11b41c98392 0x183c4004a3b928a 0x28fe13281909003))) (q (q (w 0x3a524c3250fb1 0x102416d4995932a 0x83e107894085b7 0x26ea17bc9c705ed) (w 0x2ab4141860d11a2 0x23ae30c88ea91a3 0x2ed24a0c43b135d 0x217642e81770912)) (q (w 0x5ca4d7c9c9146d 0x2f43ce87d501b2 0x207c612828d0172 0x4345d949bb8282) (w 0x51c0e781c2938f 0x292e14781bb0a26 0x70a526c1c71391 0x9c451341c39416)))) (q (q (q (w 0x22a608a88a89417 0x90c46a81b91aad 0x1b841dd4a4f848a 0x17ca370c3f90b86) (w 0x6e46a8473f8e7e 0x296610387ad048a 0x28c43e089b9046d 0x843c247c18506)) (q (w 0x28c61058c309373 0x1c3a4acc9590e1d 0x9bc450427984f2 0x5e00b89be9143) (w 0x23c250cca190e1d 0xa0e308834d0506 0x8b21a6c6910521 0x9cc6248a5d833a))) (q (q (w 0x298e010875a94bf 0xd32533c3fd189d 0x29b63c8834d8cde 0x29ce30b86010a61) (w 0x12ec2378d2706e9 0x2e543aa4a798262 0x215e25d885694fb 0x2a0e48b83df0e91)) (q (w 0x2e5a542c0ad18c1 0xf6c3a38a7d0976 0x141442b8753122e 0x12ec2378a83158a) (w 0x5ac1a1856e90af 0x2b3a0b5c46f0976 0x2b2a1a1c161192e 0x364c41882dd0672))))) (q (q (q (q (w 0x2fda2b7c4bb08de 0x244a53ec2290156 0x12a418e4913973a 0x22bc0c985b710b2) (w 0x6340c5846f0b06 0x2d920c9c09f14f2 0xaac1c34a838a06 0x5645f88b6d1226)) (q (w 0x2fc2155c4bb08de 0x64c007416b82d6 0x23d418b8acf1062 0x183425d846f14e6) (w 0xbea0c9cad90c02 0x14ac0e988df0686 0x245c1ed819302ba 0xc5c00487a282bb))) (q (q (w 0xdd441381a90262 0x12ec23785831596 0x6342de88ae8263 0xbec541800f0636) (w 0x12b416c82dd02c2 0x160c0ae8131095e 0xb404f84bb08de 0x225c56c86010c1a)) (q (w 0x1db2098c8570976 0x10ac51c415d8b3a 0x4c40b582aa8327 0xf2c489413190ae) (w 0x9340b5c57b0de6 0x5642c18d3d0bca 0xaae2618993174e 0x160c126816b0495)))) (q (q (q (w 0x5ae2618ba702b2 0x264c0ac85830575 0x283c0c042bb8986 0x2d3c0ac82bb1802) (w 0x74c47a86f30af6 0x5ae26182ab02d6 0x56415d8c011a29 0x1fd45fa804b0986)) (q (w 0x5ae261815902d6 0x24420e9c6011a39 0x1c42155c0ad0156 0x2a4370416b82d6) (w 0x26a408a89b10dae 0x4dc45542bb89b2 0xaae155852c8687 0x2fbc1fd8367062a))) (q (q (w 0x26521b3c45708b2 0x1004411438794a6 0x15f444c83d28797 0x5843ff43d38496) (w 0x20221c3c387001e 0xa741e9442b853e 0xf6c069858312a6 0x7c38743d38e22)) (q (w 0x21dc49588748a57 0xec5a8452d8422 0xc3445581770366 0x167608a837700ce) (w 0x16722dec1310e2d 0x12544d4827104e6 0x72c38f459d8e36 0x16f42ce821f0e26)))))) (q (q (q (q (q (w 0xfec4aa43d387a6 0x22dc22a867707fa 0x33a2cec3770b4a 0xf4c38645bd853a) (w 0x5842de43d382d6 0x14b455a80b1001e 0x4c41e9870f0422 0x237438a871102d6)) (q (w 0x18645d24131929a 0xf4e10a89ee82d7 0x5ea156c4150559 0x2172296c15503d2) (w 0x19c08a820702e2 0x136443841718182 0xe741ed83b28bcb 0xb6459b8a3a8dc3))) (q (q (w 0xb66237848d06ea 0x3a404e87e30795 0x106460583150c9e 0x894169855f078a) (w 0x31fc01388b50b96 0x136408d89b10bca 0x4c410380c106ee 0x4c42c1891481d3)) (q (w 0x46c39a8ade86eb 0x4a416c411b89b2 0xf2e0e9872085b3 0x31606282e90791) (w 0x14342afc26b1901 0xfec1fe8b950a1e 0x106c2d2837708aa 0x186445d445589b2)))) (q (q (q (w 0x90c10782468bcb 0x10d629384348de7 0x1cd61138273113d 0x1e8e4698cf3119d) (w 0x12a22cec41b0b39 0x874182c3050632 0x1ebc5734319831a 0xeae30683aa8953)) (q (w 0x11623d7c18b14f1 0xa45c147f593e6 0x238c0078a010166 0x13640f0859c8053) (w 0xa3438d83770e2e 0x78620d870d0f22 0x200c38f87210db6 0x12fc59d81310756))) (q (q (w 0x15f455a43ab8976 0x30643ab459d9396 0x2a409883ab0e52 0xa400484bb0b3a) (w 0x167c01489b71676 0x1c3c2c187cf0b06 0xeae2c187ce8053 0x1d920f0c1e10261)) (q (w 0x7843b4859d9582 0x245c4688b3b0e3e 0x7864018721129a 0x234438f8ac10ed1) (w 0xeac3b283f9129a 0x1b6e4018721122e 0x7c3958ac10e5d 0x245c39081e10db6))))) (q (q (q (q (w 0x253446888030e3e 0xa41d583f91676 0x16ac385401f8e1e 0xbcc43283ce8053) (w 0x149c220882083c3 0xf3e41b87648757 0x2062598081095d 0x1c3c4a682d9003d)) (q (w 0x2c40ad800e85b3 0x25143698d170166 0x7a369c52d10ea 0xf6c38946db90ce) (w 0x14145ab47cf803e 0x1c6c36d84d9172a 0x74c369810d0796 0x1c3c4a687cf0986))) (q (q (w 0xb6438f87170b06 0x1c8216cc4c31742 0x1b6c3e78b97121e 0x248469c46d38262) (w 0x165c09880c10e1a 0x1b6c00f87cf0da6 0x317a00fc70f05b2 0x72c38942d9882a)) (q (w 0x58a2cbc01f043e 0x19ae23780090cd6 0x36422cbc3db0b2d 0x42c0b646d39356) (w 0x165c2c18aac82db 0x1b6e51b806c8b2f 0x9123e7c0ad1785 0x269a39ac2070e6a)))) (q (q (q (w 0x10cc1ce886b152a 0x20262cb871e8fff 0x209e1ed89190e35 0x272c05486d70e19) (w 0x13641ce83db003e 0x1ef438646d79012 0x136436b802b07f2 0x20241ce83db003e)) (q (w 0xf6c59d88270e2e 0x7843d78a728daf 0x12ec56b88b90ade 0x4c411c858308de) (w 0x24642cb801f043e 0x78636b83db1676 0x5540f481350a59 0xf743ff41358316))) (q (q (w 0x4dc5b0452d8e2a 0x1c4c0f0852c8adf 0x15c3fb88b083c3 0x30410380e301be) (w 0x78424a815f0a5b 0x5aa0afc01f0262 0x243c1e5416b87be 0x1ebe2c185e48daf)) (q (w 0xd6c18247bd8976 0x8740c588df1a2e 0x165c0048a79031a 0x2acc006801f043e) (w 0x11bc0f083bd0976 0x20bc09882390b06 0x4c426186d6860b 0x1ef63de87288fff))))))) (q (q (q (q (q (q (w 0x3062413c16b0ec9 0x91409c86730b9e 0xb5a418c2070182 0xdec48e8547064e) (w 0x1ac242bc10303c6 0xddc20085191926 0x1a6c29c839510ae 0x187c32986e30d7a)) (q (w 0xa343fb86250c56 0x19c1038b211332 0x61c60c80ad0156 0x14e633889248a33) (w 0x81c24485191061 0x7c0f08131092a 0xf2c386451982be 0x4c428c84bb121e))) (q (q (w 0x1caa338c71703c2 0x1cae3388519104e 0x352c30c882f0101 0xef400f82070b06) (w 0x11bc09881e10182 0x2062eb87bd0976 0x74c45c83df0e51 0x1cac04087210c02)) (q (w 0x3fc29a85190ce2 0x20bc68b408182be 0x87c2c181d3026a 0x4c4060801f040e) (w 0x20423981e10a6a 0x7c22a83ca826b 0x113c07441d383c2 0x4d43d7872906ea)))) (q (q (q (w 0x2040af81e1003e 0x104c1fe811a826b 0xb643908ae701d2 0x4c4060837708aa) (w 0x15cc04081e1003e 0x179439440e9826a 0x5ac074c58301d2 0x20407481d30e2a)) (q (w 0x46e261870c81d3 0x2ac2a440e981d2 0x12243e78bc304e2 0x20407489a91156) (w 0x20600f8131040e 0x1f3c08a80ab0e69 0x3418c40e99786 0x2164335816314f2))) (q (q (w 0x81c0b38304801b 0x14d409880c1003e 0x2040ae8ad703c2 0x1b5c39941358b2e) (w 0x78409884bb026a 0x4d62cb808102ba 0x165c04087ff02b9 0xab4411415f83c2)) (q (w 0x1f3c055840106ee 0x57c39980671786 0x2040ae81350eee 0x3042cb801f040e) (w 0x18da040c13103c2 0x12fc25d87730f9e 0x3041038495121e 0x7c0f0841b0102))))) (q (q (q (q (w 0x46c48741358262 0x4d60f08131026a 0x57e10384891061 0x19ca0b1c5830c29) (w 0x81c244880d0b9e 0x4d40b1871482d7 0x1ebc3b441638e42 0x1c8409a808102c6)) (q (w 0x46c0748772826b 0x4d4074c4bf0976 0x784060801f040e 0x46e40480810262) (w 0x30400f820701d1 0x78440480810262 0xf2c0b8872e81d3 0x4c400f811b0bae))) (q (q (w 0x4d6040880903c2 0x1dcc237800d15ad 0x87c11c8583026a 0x3a404083bd0b2e) (w 0x175c1e58131003e 0xfda006c1e10236 0x3a408d800d054a 0x25342ff8768801b)) (q (w 0x2042c180e9001a 0xd544d5400d8236 0x13b44ae855b0aaa 0x206262801f8f66) (w 0x258a074cbaf0765 0x1cea08dc3dd052a 0x8ba098c4d909be 0x1b8209ac12d0502)))) (q (q (q (w 0x20820b1c9ab175e 0x162c220879906b6 0x74e1dc870e82e3 0x1c3a0f0ca551941) (w 0x2b40704305889a 0x3014560431980be 0x143c517854486eb 0xee605482928767)) (q (w 0x20021e5c5a91461 0x111435f4385870a 0xfde5e289ec87bb 0xe8a226c5f10e1d) (w 0x1c3a1d1c31b0876 0x2f143f14215842a 0x12ee329810288ab 0x12fe2878a2d0a89))) (q (q (w 0x9c4104853b14f9 0x25a2261c5a504d6 0xdc41874519833a 0x48c3874583864a) (w 0x87610f821c8247 0x1c3a117c22f0e1d 0x94c38742338466 0x8c6118870e84a7)) (q (w 0x1c3a13dc27b0e1d 0x8d438742818502 0x8de11b870e846b 0x1c3a058c0b10e1d) (w 0x49c38740b38166 0x846108870e824f 0x1c3a109c2130e1d 0x4b438741298252)))))) (q (q (q (q (q (w 0x4be097870e825b 0x1c3a143c2870e1d 0x18c4387459790d2 0x17964b9870e8b9f) (w 0x1c3a2f8c8790e1d 0x258438745ff9052 0x18c64a2870e8c2b 0xa22335c9490e1d)) (q (w 0xfbc3874289843e 0x19c6530870e87df 0x1c3a258c4b10e1d 0x295c38746bf93ca) (w 0x1ca6405870e8daf 0x1c3a395cad30e1d 0x25e4387472f9242 0xe2e1c5870e8e67))) (q (q (w 0x1c3a3cccaf50e1d 0x1f34387416f82de 0xad615a870e8f5f 0x1c3a3d9cc0d0e1d) (w 0x340c38747bd987e 0x1f3e5c2870e8f9b 0x1c3a0dfc1bf0e1d 0x2bdc38747ff99d2)) (q (w 0x72e10f81ca9003 0x1c3a404ca770e1d 0x1b2c38740f981f2 0x16d62da870e8d97) (w 0x1c3a243c4870e1d 0x87c5a4429b8536 0x1f863f0870e9017 0x1c3a411caf10e1d)))) (q (q (q (w 0x99c387409f813e 0x13f627e870e84cf 0x2d21d0c3a10e1d 0x127c38740b5843e) (w 0xe7e1cf870e843f 0x1c3a24fc7df0e1d 0xd7438747df94ca 0x209e515870e86bb)) (q (w 0x1c3a414ca3b0e1d 0x236438743d387a6 0xa0e141870e905f 0x1c3a418c8f10e1d) (w 0x1f0438744b98972 0x1e8e3d1870e8f83 0xc3209ac1350e1d 0x382387c34112de))) (q (q (w 0x165403248579392 0x43c11648598a6a 0x1e76146879c90bb 0x2032432c0ad1aa9) (w 0x28b4642486784de 0x30242a08c7b04ae 0x323c48389891892 0x2eb418e45418b4a)) (q (w 0x20da434c6131296 0xe74074483784de 0x6ac4e140e987b2 0xa8c15f81d68357) (w 0xafe2c586a88547 0x1dea354c02b1015 0x1dfc3c087711582 0x50423e8bfc90e3))))) (q (q (q (q (w 0x9064ec824088fb 0xaf62f482bd0be5 0x17a243acb631311 0x10ee2c585b70876) (w 0x35c3128bef0d61 0x26443b045e9815a 0x2eb403b48778eda 0x4244bf8613020e)) (q (w 0x1d1c1ec8bdf0816 0x218c43b87150016 0x8ca03bc1b1051e 0x50412048798ae2) (w 0xa2c57d88fc8483 0x17ec21542418482 0x22660878cc68857 0x139a44fc4d7158d))) (q (q (w 0x81411944e78652 0x222c0d18554840b 0x6f40e0881e9117 0x16a426c8c3c8383) (w 0x22be2e48b790b96 0x22c60ee81c10a89 0x318c63f811509cd 0x42424344e7830a)) (q (w 0x171e2b085c6890f 0x190245ac1dd19f5 0x1f2c15c46418096 0x106c0608ba310a6) (w 0x11f23e5c0ad0573 0x15b4347447d8182 0x1a3e4d686948adb 0x23a154c2a90bd5)))) (q (q (q (w 0x270c0d581ef00f6 0x294c1f7408f820a 0xbb446583c28357 0x2c020f7c4190a12) (w 0x30414843c38c06 0x1fb41ca8697078a 0x7042ef4419903a 0x2a64209838c8d2b)) (q (w 0x58e0b881628d2f 0x17fc0c8812d0b2d 0x1a944c646158c2a 0x12fc5ee8c9c8fdb) (w 0x6cc64e48b78a0e 0x344b241b3945a 0x22ee09782349173 0x235412381451059))) (q (q (w 0xdc3d64145817a 0x19d43f648cb903e 0x233e4c086b08fdb 0x1c4a241c19f0905) (w 0x4245d648d1874e 0xc3246cc6130816 0x118c1b2838116b2 0x72c3be82e70f4e)) (q (w 0x102c18d83170ebe 0x23641ef83d90c26 0x8438943178212 0x23641ec83170637) (w 0x1e9e2a788d0862f 0x23b42ab84a706ad 0x2d4405832f09e6 0x41c4bd81f1063a))))))))) (q (q (q (q (q (q (q (q (w 0x2141ce83d9133a 0x1e9c18b8613081a 0xc744338334810b 0xf644bd81070152) (w 0xc5c3098bdf073a 0x1d7a0f8c0210e26 0x2324386432f8a9e 0xcbc0e5877d0e46)) (q (w 0x361a0e5c54f03e2 0xf640838b330212 0x21418b86130396 0x298c1aa8bbc810b) (w 0x1d8c21b816908c6 0x135418e875f0eba 0x13ec0c780350eb2 0x24cc26b8d7f100a))) (q (q (w 0xf640df870d0ad6 0x6bc084886907be 0x21420587af0b66 0x25b437e418f8c26) (w 0xc7427c80350eba 0x36540ec80a3086e 0xf640c787b50596 0x6bc49984d710d2)) (q (w 0x184c20587af0b66 0x20c40428109037e 0x6bc3098109037e 0xd8a01ac40b010a) (w 0xcd416f40a38a0a 0x63e205840f0ba2 0xd220dfc28f0d29 0x72e1a085110842)))) (q (q (q (w 0x1c320f8c88f0b91 0x21144b542df8f9e 0x2e405e861e862f 0xa3c3f98b4c865f) (w 0x12bc69d84b2866b 0xd5e01c86468693 0x1d1a1b1c1af0461 0x1132206c0350016)) (q (w 0x1f02207c7331a2a 0x60c38644378e56 0x6ae13381aa8307 0x8ca094c1290e19) (w 0xddc1954463842a 0xfbe65f83ee8657 0x1c32118c5770461 0x180425444a79a8a))) (q (q (w 0x12ce1ea87848953 0x1c320f8c1f11019 0x15cc4af417f82fe 0x270a220c441080a) (w 0x27c2279c2c71256 0x1a5602684f9888a 0x231c19d8b2f0639 0xa942f585b71552)) (q (w 0xcee302851b0b12 0x13cc17d83431285 0x16242f58577080e 0x28543a442fb8e1a) (w 0x2aa438685e705f6 0xa942f585b70aea 0x1d94302851b0b12 0x3427c87570d2a))))) (q (q (q (q (w 0x224217dc33b0982 0x12b425782e1026e 0xb842b7433b8182 0xa2c61a82470687) (w 0x146c060833b0ada 0x95c31d44078b12 0x25e1a58096895b 0x2432279c0771a15)) (q (w 0x137c31f44f986ee 0x15be2d889fc8adb 0x3aa31dc0210e8d 0x3457640eb8436) (w 0x9262b882488437 0xeaa34ac58b1281 0x162c1d143ab8b12 0x1cae2d889748747))) (q (q (w 0xf723d3c2111119 0x163415443dd8b16 0x5b6083816c8553 0xd220d9c1b70365) (w 0x162425543498b12 0xe1e52983868957 0x222a161c2c306b9 0xbb40e5435d8bee)) (q (w 0xc623580308397 0x15dc2f88a3f0461 0xbb6265870c8463 0x1c320f9c1f30e19) (w 0x7dc38641f583ea 0x48e091870c83ef 0x1c320f4c1e90e19 0x7fc38641fd83fa)))) (q (q (q (w 0x1326264870c83ff 0x1c32263c4c70e19 0x130438644bd897a 0x7b60f6870c8983) (w 0x1c320f5c1eb0e19 0x1a4386406b80d6 0x49e093870c80d3 0x1c320a8c1510e19)) (q (w 0x554386415382a6 0x56e0ad870c82ab 0x1c320acc1590e19 0x4ac3864125824a) (w 0x55e0ab870c8257 0x1c320bdc17b0e19 0x604386417982f2 0x4ce0b381328303))) (q (q (w 0x134a265c16709a9 0x59c26744d382ce 0x19629a806482cf 0x3122129c26704a5) (w 0x123a267c2731132 0x7fc0c044d58252 0x17de28989c08be3 0x31b2386c4c709a9)) (q (w 0x2846088c63006e 0x1ebe03381151156 0x1f0614e81590495 0x1f3e50480d71151) (w 0x5dc0b9825f1755 0x185c176859a82ef 0x20c62c08b8e900b 0x225a433c2ed0b41)))))) (q (q (q (q (q (w 0x32b4376486985da 0xb9c3808203072a 0xd1c20c4203978a 0x2e5442989ad00da) (w 0x169420d8c13127a 0x1b2c07f8958868f 0x2fca20cc58d0c0a 0x1b2e01d82e70632)) (q (w 0x8e011899b001d 0x1cc0fa806b0125 0x24e0ac87c480e7 0x7b60fb81ed0321) (w 0x235a0fac1591269 0x1c06173870716b2 0x1cea383c6a109e1 0x18bc35886a106d2))) (q (q (w 0x1cee02f80570fc6 0x214e2f789050bd9 0x304441849b10a1 0x1ba4261488b8ac6) (w 0x22361388001015a 0x944145857b0c95 0x5642fc80b70496 0x6408f45f98b22)) (q (w 0x9c41048c630452 0x92a325c65d0cde 0x1702447c15701aa 0x3841058c3b006e) (w 0x19c08a8bc30fde 0xe407045c19156 0xa7c16640338066 0x1d941b687689123)))) (q (q (q (w 0x20de086883686db 0x28a20b1c39d02c5 0x27d428285650b76 0x22522ddc14111fa) (w 0x4ae25e846f0256 0x230a44ac9a5162d 0x59c44b48a985ba 0x2aba464c00d0cda)) (q (w 0x10447448d1873a 0x12dc0c048d7807a 0x60a128c24b04a2 0x7a40c841f783ee) (w 0x2a840de882a896f 0x6c3ea482b83ba 0x31fc50648d9803a 0xfc246ec4d90f7e))) (q (q (w 0x218429f43f184e2 0x1a7416b48df8922 0x23b65b78cec91c7 0x5fa046c0690119) (w 0xbb4418425184a2 0x9340d1817a9063 0x241c65187268347 0x11ac47b85df0f6e)) (q (w 0x106c11d47278b4a 0x270c0a887a68477 0x48c0c147b78502 0x23c60a9803f0322) (w 0x54c1d688d702f1 0x84c00785d11432 0x8dc11780b30aee 0x7fc0d783d30f7a))))) (q (q (q (q (w 0x13040aa8d1e8ba3 0xeae1d586d291af 0x267a369c14110dd 0x4a4249486f885e) (w 0x23ec59a4493898e 0x80a47ac58b0862 0x29ec077830d067e 0x3be23582e705de)) (q (w 0x146c48485530389 0xbbe08587a2838b 0xa5437882310579 0x23d447d835b0e52) (w 0x162c1ce83d9096a 0x1c8c3a942318862 0xd6c47a42958efe 0xe741ec84b50bde))) (q (q (w 0x7f416642bd8862 0x1bc65878a928aa7 0xc723d1c729076a 0x7520c9c4350326) (w 0x10d62c481f50aee 0xdfa478c8f102f5 0x2b7a1bfc3d90212 0x1e3c2b3839510ca)) (q (w 0x13ec092848c8f1f 0xa1c0918596824b 0x13ee0cb8ca4850f 0x5e40c081290999) (w 0x2ca454883cc8303 0x162c2f685ef0aea 0xf9e1f383e8879b 0x256a1f4c55d12cd)))) (q (q (q (w 0x1f7418e455d826e 0x52a1e1c6030786 0x7a418b414b837a 0xc5e16281d903e6) (w 0x23d615284450799 0x16e447ec1f3096d 0x246a2dcc5ed0596 0x1414514405b80b6)) (q (w 0x7cc0f48bfb108a 0x26ca422c2c503b2 0x189a00ac8d9002a 0x170e1fd83fd0b86) (w 0x30ac186832507ed 0x7be173837703de 0x7da1fbca4d01bd 0x11a446041f78246))) (q (q (w 0x1a542b7831c8c4f 0x15be0d785fb123e 0x2de42e483e914f9 0x9cc61e43e9840e) (w 0x1a5640687d507e2 0x15cc0e28405125d 0x1cdc301843115fa 0x541bb8d2e838b)) (q (w 0x15ec215883c880b 0x5640fa8983182a 0xc72215c5fb053e 0x146c302843b0882) (w 0x10ee2c48a328863 0x146c26088c70861 0x13a218c1ff0c0a 0xbe40ad806901a2))))))) (q (q (q (q (q (q (w 0x14fc0db81e4809f 0xb5c26c88330f7e 0x1a743538683131a 0xbe61bb86b10d5e) (w 0x110640a8c0b102d 0xd24020804b04a1 0x162423784bd1112 0x7b427b425182b2)) (q (w 0x10e445987930876 0x1cdc260851b0b12 0x7ac0eb41ed8c06 0x14a40aa82b300f6) (w 0x75e19b8b3682ab 0x62c1578d691189 0x28a413f82488317 0x1620f5c24b0fce))) (q (q (w 0x62c0f540598286 0xb845c885ec8287 0x3094120828b016e 0x211a0c5c58b1836) (w 0x15dc0a141eb85d6 0x90627d8a1e8287 0x15dc3e2857d0955 0xc72124ca4701a6)) (q (w 0xa94429427f90d6 0xace1098448855f 0x212c2a284cb16d1 0x78c1bd8859117a) (w 0x1ca445d43498b2a 0x10ee10880d514a6 0x482224c3fd1369 0x1bc19780d90cb6)))) (q (q (q (w 0x1364661855e80df 0xb640a744ab9056 0x187a0a7c37717ba 0x1a6c314846d0796) (w 0x5cc0ee811305ae 0x19c0a788ab117a 0xba417383770922 0xb662a188de829f)) (q (w 0xb9c0a784df18fe 0x19c42486350802 0xe5c3f4414f86ee 0x4e410783270bc6) (w 0x151c0098a510802 0x22f431a84911066 0xddc60c80670392 0x2832009c0c1055a))) (q (q (w 0x8361238245041a 0x83e6618c050b89 0x1222123c2b10ea5 0x67c2e24397840e) (w 0x215c339419f8b92 0xf4405b88868797 0x12261ce858b079a 0xb841818855057d)) (q (w 0x1a4035800e857f 0x310402483d680d7 0x2bc15f81168997 0x162c07180e5071a) (w 0x17ec4f340af873a 0x20341f885c2822f 0x7a415289f8857f 0x1040c0438d83e6))))) (q (q (q (q (w 0x602020c2fd1882 0x1041eb84cb007a 0x2fec1c780a28997 0xf40c081d903fa) (w 0xbd41eb80490086 0xf61ce858b0b2a 0x1c7a021c6070461 0x2a8c37a4049822e)) (q (w 0xa9407d81050e2a 0xb8402382fd0096 0xfe405489d28097 0xfa438b8695001e) (w 0x237412080cb01a2 0x214438a814706ee 0xc6438887190f5a 0x12402583d7016e))) (q (q (w 0x1c6c2c5839d0bae 0xf5c052821c8093 0x11c414c835b0afe 0x247c2fd8a131042) (w 0x12e1ce858b0b62 0x2102051c0490e3e 0x36c06c88f9057e 0xb84098830d0a8e)) (q (w 0x2dc19783d70d36 0x541bb839d0b16 0xbe40a4862e814b 0x22bc1fe83fb062a) (w 0x90434a88350156 0x1eb442881e111ba 0xddc10385d70f4a 0x29438c4147802a)))) (q (q (q (w 0x1c5419e83bd028e 0x1c6c02480a30e22 0xf3424489ea8093 0x175c02483d90c0e) (w 0x162c0a1824e8093 0x126024829f01a6 0x276c21b83ad02e1 0x162c2b785fb022e)) (q (w 0x4a41e740a3873a 0x1f84119826f021a 0x1c7a052c0b1042a 0x13320a1c0490146) (w 0x5ec26b80250916 0x14140e8853f02f2 0x1f7c33589c30be6 0x3c0598127046e))) (q (q (w 0x10426583d70196 0xe742c58595071a 0x1ca44364025854a 0x34c44e1414785c2) (w 0x2cc09387990fbe 0x51c1eb80cb001e 0xddc012803d0822 0x28c021839d0b16)) (q (w 0x1ac161403d8092 0x49c37f82370e5e 0x3c1b2837b0166 0x16541c684cb004a) (w 0x96021839d0b16 0x5bc16e826f06d9 0x3c3d980b305a2 0x29401289e10822)))))) (q (q (q (q (q (w 0xe742c58143007a 0x1c6c02480a30086 0xf60808c20804b 0x278c40f88cb0809) (w 0x1262fd83aa8087 0x2ebc14989c7091d 0x286c186406b897a 0xd2c661867d102e)) (q (w 0x14fc0e088610cde 0xddc26c883318fe 0xea419c806a8147 0x4dc39f406b897a) (w 0x2dc3d688510516 0x162c29382f307ae 0x12438f40a5873a 0x7920a3c0250287))) (q (q (w 0x29f433e80bd0f4a 0x15140da82410c96 0x17cc27084d90a0a 0xddc10385d7138a) (w 0x1c5a05ec0430516 0x9ac18e80a300d6 0x2f42b985a30b6e 0x1254052858b0bae)) (q (w 0x1c4438d8147004a 0xcb422e406b8e2a 0x181c0c98409152e 0x21ac38887ad0516) (w 0x2dc012839d07b2 0xc2a035c06b1736 0x1fd422d40a38fc6 0x9414f8248814b)))) (q (q (q (w 0x3244213406b80d6 0x116c22483e503a6 0x270a0a3c377102e 0x40442286f502aa) (w 0xef438f814701fe 0xa94024806b0bae 0x162c1ce80251632 0x5544e182c48093)) (q (w 0x51e15281fd020a 0x12638d80490e29 0xf6447d886b0f45 0x940358049073a) (w 0xbf458e80fc804b 0x1ca023c04705fe 0x3c37a8cef0712 0x2dc06880cb0f4a))) (q (q (w 0x1f7418e804707ae 0xe7415285e711ea 0x162c361818d0c0a 0x2142024c715004a) (w 0x10c4024406b9392 0x1c463f4049804a 0x3c415e4073830a 0x3c426081c481e3)) (q (w 0x1243018b9b08ce 0x16ea012c58b004a 0x16c42c58c2514ea 0x1263b687490ece) (w 0x2122025c04b022d 0x1dfc3c28c2514ea 0x162c024804b0ea6 0x19da024c025073a))))) (q (q (q (q (w 0x2ac1fc862b1416 0x2dc18c80e10e72 0x124441f88b507ae 0x7ac1bb806705c2) (w 0xe743a7874d1092 0x1ce41fc8a0a8097 0x2dc3d680e1141a 0xb8441f88b107ae)) (q (w 0x175c424837700ce 0x941cb839d0b16 0x1b642738a0a81e3 0x2e44e481cf150e) (w 0x504612806702ea 0xe5c43280f10ef6 0x942c5804b040e 0x3c40a180490e2a))) (q (q (w 0x12638a871b0e22 0xe7442482e10909 0x1c5438d80250092 0x1c440c587188093) (w 0x1244f88605004a 0x63402384848097 0x337c2db858b0d86 0x17bc29089d5079a)) (q (w 0x1241ce8605053e 0x1cac38f40478096 0x11c01283bd0a56 0x12e0f08a0c8093) (w 0x78450f8a271419 0xa4c00d83f90de6 0xf5c05b838b01c2 0x26cc24882e105a2)))) (q (q (q (w 0x162c2eb83771092 0x3c60128067073a 0x940338061015d 0x1c44078871a80c3) (w 0x2842024c0470092 0xa04388806101fe 0x11c2c586c303f6 0x1c5402386bf0092)) (q (w 0x38405488e4808f 0x9442f806705a2 0x12d41708b9b016e 0x96222858b008e) (w 0x2032023c29d111d 0x10a024c7d51aae 0x1863a0828d0a0e 0x1a2a057c15112fd))) (q (q (w 0xb9448140f1895a 0x2fea07ecc670a22 0x8aa08bc50f03ba 0x26020a1c2291ab2) (w 0x44c038869f05ae 0x139c63188130dba 0x6141048c7f04e2 0x5261fd83fd0b4a)) (q (w 0xc720aac4e9018d 0x15542b9852502fa 0x2d4468416f8ab6 0x12f424640b59016) (w 0x5f6264859a82e3 0x1b840c0c443117d 0xac05a418b934e 0x341ce83db147a)))))))) (q (q (q (q (q (q (q (w 0x64e1fc80b58b0a 0xe14083886f0639 0x1aa41da41078c1e 0x73e30b8866838b) (w 0x5be55384ed02dd 0x17aa0e8c27310b9 0x1f9c12585771ad6 0xb941758a8483d7)) (q (w 0x64e0c9871c83f7 0xb5a0b7c5b302dd 0x4ac007421d803a 0x8c61ce858f1632) (w 0x8aa124c58f1631 0x87616b821d015a 0x93e01a800b0ea1 0x3a6214842f01d1))) (q (q (w 0xcca14cc61b08cd 0x3ac03e819100f6 0x4ac092800f0f6a 0x1f60fe84bd08de) (w 0xa3c0dd8bdd0385 0x92c05782c68377 0x19ca057c0d3053a 0x5d20e1c27104e6)) (q (w 0xec186424b9482 0x102c0748106857b 0x9c4611410787b2 0x4f40d98174857f) (w 0x2e46a389e2827b 0xbd6300817c8587 0x21c217cc3db0e39 0x13e438b42fd801a)))) (q (q (q (w 0xbfe2c284a70e42 0xbfc2c28aad0e3d 0x161455684a705fa 0x1c7417c81930e36) (w 0xbf45c9871c85fb 0x269c208821a85fb 0x58e2fa816285ff 0x18cc2c2884d11d1)) (q (w 0x1a041db432d80ce 0xddc1ce832d0152 0xbe438e82fd0e36 0xcce56d871c85fb) (w 0xe8c3e1816302cd 0xce62c284a682c7 0xcf6470859d0edd 0xd6e3b38c830e99))) (q (q (w 0xce60ae83390679 0xce619c88e10ed1 0x2d420884450435 0x2e4c19c40b58e3a) (w 0x64c17c82fd0666 0x33d408d43338e3a 0x20e4074411b8c32 0x3a638e811b085e)) (q (w 0x3a208dcc830e21 0x1c7417e87151172 0x1d9456087b081d3 0x166430c87690ede) (w 0x16140c980e902ce 0x3419982fd05f2 0x340b140e98e3a 0xbe419980e9016a))))) (q (q (q (q (w 0x1c7407484610e3a 0x3a64d283d0816b 0x58e38e88690169 0x5960bd81650305) (w 0x1c5a0c9c00d0e31 0x1c742628193176e 0x1c4217cc163016a 0x58c38e83db1192)) (q (w 0xbe405a871d098a 0x1c7405a86171086 0x141c2ae8730816b 0x1084483416385ce) (w 0x40c15542f98a1a 0x20341f882908557 0x14743c88adf015a 0xd32148c6ad0d26))) (q (q (w 0xbf620f87910a3a 0xcce2d2834d0f41 0x2ac3d487e31911 0x152c6058d21062a) (w 0xce60608377089e 0x3143d4854b0629 0x3522062c0c1101a 0xcf613980c1040e)) (q (w 0xdb620a83fd0671 0x135c0b8c46f02e1 0x56425e84ae870b 0x46441a438d88de) (w 0x19042b98358871f 0xac45b084af0f3e 0x21c39e435982b2 0x11ec29f85470a1e)))) (q (q (q (w 0x93c3c440878232 0xe8e1ea878c872f 0x60c24681f30a05 0x1c641ea872083e7) (w 0x1c4c00683a98e36 0x1d221d5c71d016a 0x1c521dbc7671896 0x3cc0f543ab8756)) (q (w 0x337c14f85590da2 0x16c42fa8581001a 0xefe17383be83d7 0xefc06081eb0e21) (w 0x2d4389800d0e32 0x116a0f5c3ab0e3a 0x3041bb879b06da 0x154a1b6c00d0e32))) (q (q (w 0x40430086f5054a 0x1c64391836d01fe 0x34d4677436d801a 0xddc22c84130952) (w 0xa7c006871905ce 0x2d4389836d0e22 0x14bc15443bf8e3a 0xa2422381f904ca)) (q (w 0x24c425482cd05ee 0x404300829f0dea 0xdb438883bf01fe 0x2d4389871d001a) (w 0x7ac1d5871f0e36 0x340416741eb8e2a 0x16843aa84c90e96 0x1d3422583df1006)))))) (q (q (q (q (q (w 0x303a0fcc619001a 0x1c42132c5070662 0xb3a042c0850016 0x1c84264871719ea) (w 0x1c642258a9f0b42 0x1c8c1ef8619001a 0x3438c88eb0e22 0x2d438980850e3e)) (q (w 0x2160f5871b0e3a 0x10742af82bf1019 0x2ffc1bb856d082e 0x4c20f5c93f0b4a) (w 0x28dc0fd863f0d3a 0x24fc1bb856d082e 0x55c2de413183d6 0xb9c13241eb801e))) (q (q (w 0x9ac0fd86e884cb 0xddc45a85a5082e 0xcac69a428985d6 0x2d4389429f8e0a) (w 0xaa62c082f4816b 0x27ac3f58b7b1609 0x64c38e42bf8eaa 0x21441887208327)) (q (w 0x106c1b542cf8e3a 0x64c427871485eb 0xbb44c98711016a 0x185c167871d010a) (w 0x73a167c0850e3a 0xb3c042871d07be 0x5be0b78aa6859f 0x2f644ed852113fd)))) (q (q (q (w 0x1c42195c9850b02 0x2d41b5c7190e46 0xdb6167871d001a 0x25c409b898701c5) (w 0x80437a43ab80ce 0x1c5c1d580ff0202 0x21438e8617005a 0x64c05a82cf06da)) (q (w 0xdb44758714810b 0x1c1a042c71d010a 0x6f425140b595ba 0x144065807c8327) (w 0x8c41248cef0dea 0xb440c084771366 0x1c6425e846f091e 0x1c7c03ec39d0e36))) (q (q (w 0x16541f087170e2a 0x6f60428835021a 0x1e144d980dd1081 0xed416883f900fa) (w 0x1c54054839d1186 0x4340de87130e2e 0x1f61038229106a 0x1c8438c83851891)) (q (w 0x30f20dec835021a 0x10c3f98201851e 0x1dcc3bc876500c2 0xb3c0de807c859f) (w 0x20d4114801900fa 0x326c3b6407d840e 0x7c41da87850f1a 0xec5be83c70726))))) (q (q (q (q (w 0xf8412281b917e6 0xef401080c11642 0x642ca847300fa 0x8a405580a9106a) (w 0x1d920dec085040e 0x6403e87790572 0x6f41038229106a 0x189415e824480fb)) (q (w 0xa3c33989c90fc6 0x81c03083770086 0x6438d8721037b 0x81c11480ab106a) (w 0x11ec35988ce83e3 0x16941fe83fb04ea 0x20d410388111892 0x20d408c81f08573))) (q (q (w 0x80203ec71500fa 0x466021801500c2 0x41407d807b0321 0x8c438280cb01d6) (w 0xb440c087b508ee 0x12f4237848f024a 0x43408c877b0eba 0x1ee103822b0336)) (q (w 0x2b41bb84fb0379 0x49638d80eb8156 0x464115407b80f6 0x3ae1bb80eb09f6) (w 0x1ee103807b0f0a 0x1b9a0dec7cb0185 0x23642b489810d6a 0x46435c86ed0006)))) (q (q (q (w 0x19cc0c486790d2a 0x16940df87f3037a 0x13c208cc2070456 0x1f8c12281f18076) (w 0x19cc34e86251392 0x46405680ab0403 0x1fcc2d28271037e 0x81c39081bd00f6)) (q (w 0x1dcc075877880f7 0x1ee38a820700f6 0x199c0c3814d178d 0x2e4343862304ee) (w 0x3ae0cd8a4f065e 0x70c035cc8d00d5 0x3ac2d28271037e 0x28841158bb90336))) (q (q (w 0x1ec09280eb840e 0x7040da8bfa80f7 0x1e1c1bb80430482 0x1ac339407b80f6) (w 0x1ee03d871480d7 0x46610381c10375 0x2a1a03dc07b00f9 0xddc0308507190e)) (q (w 0x2ac41a80191496 0x193203ec2070452 0x105c3d680e71392 0x16b4036828d04c2) (w 0x8a405588350032 0x1f438d4125840e 0x18427d868a80fb 0x81c525813106ee))))))) (q (q (q (q (q (q (w 0x4c627f8a3480c3 0x5364e48c73146d 0x1c8403e80610e35 0x2a1c0ce808280c3) (w 0x20d411480190156 0x292c024407d840e 0x20e2838741040e 0x323c26c821d15d1)) (q (w 0x20c2d285410206 0x195c339869d07ee 0x292c28387410cee 0x292c339851f040e) (w 0x141c3a0872d040e 0x61e0cb8d068107 0x292c3a0807d0106 0x1843b4876f0a0e))) (q (q (w 0x31a030c07b040e 0x106c070830d0066 0x8a4105887f0fc6 0x314203dc64506ee) (w 0x26cc080807d83ca 0x1ec05587e318e6 0x19ec3fe83a50d5e 0x19dc33c8629069a)) (q (w 0x7942a3407b8ce6 0x2634323847b0f4a 0x188c352867d06ee 0x1d4c2fc877e833b) (w 0x6d604280210836 0x89c00c819d14f9 0xe6a0ddc2290156 0x196c236856917b6)))) (q (q (q (w 0x2f6c43d41c1823e 0x11e42a3856903ca 0xe43d282d308f6 0x6ec02b89b3061a) (w 0x8a400c80ab0382 0x1ec2d68209044e 0x10742ee403986ee 0xff414841bb8a1a)) (q (w 0x106c45181b518be 0x1ec2d681bb0072 0xd4418a403986ee 0x89c00c862f14fa) (w 0x335200cc2290156 0x6402b89b308f6 0x10742b085a5044e 0xecc25f8353082e))) (q (q (w 0xe61bb80390a1e 0x1c5c38885910719 0x137423f41bb8e32 0x1fc411385650376) (w 0xddc01c8c870a0a 0xbc4351865a8073 0x29402f8321023e 0x9061bb80e51082)) (q (w 0x98602f801d1365 0x19fc080807d1319 0x198c32f82410d46 0x70408f80050cb6) (w 0x984286850f06ee 0x1a1435540058456 0x315c2a382f103ca 0xddc61080a509b6))))) (q (q (q (q (w 0x27a203ec50d0a1e 0x90607089b30136 0x1a9c0f28a071319 0x2f5435786b10d06) (w 0x40412080db013a 0x143c1bb819d00fa 0x1f611582610a1a 0xce02b80330619)) (q (w 0x96c3fe807d0009 0x1a2c2d6825704b2 0xcc01c84fb036a 0x2632002c50f06ee) (w 0x1a9c3fe8c131492 0x169413881c3069a 0x13ec287850d000a 0x2632002c3770072))) (q (q (w 0x47c193865b0d46 0x11ec3f6403389d6 0x8ac130803306a2 0x12fc20b841d0ac2) (w 0x13ec0da868b0766 0xce256835306ee 0x16944c484bf0699 0x14256803300fb)) (q (w 0x161bb803909f6 0x1f8c2a3867f03c9 0x294639832900c6 0x151a019c3771082) (w 0x1a0c2b481e508ea 0x26cc16986af0132 0xcc06e81010376 0x16b412b8ccd0ffa)))) (q (q (q (w 0xddc27d81b50d16 0xe400282210156 0xce286850f0a0a 0x1f8c3fe85830fb1) (w 0x169413881c3069a 0x13ec287850d0066 0x1405583770072 0x1a8c193898c800b)) (q (w 0x1a1c346841d146a 0x6d434582770766 0x12b403e837709f6 0xe427d800506a6) (w 0x34c3e0400586ee 0x184002871a8067 0x15c18640058e42 0x6203ec2eb0073))) (q (q (w 0x82446d8c67082e 0x321c45b807b0b5a 0x661bb807d0a0e 0x6425683330d15) (w 0xddc28388b7190e 0x18400287210e36 0x53440b40058e2a 0xbda00cc0671136)) (q (w 0x248c13e82850f6a 0x2ac643854880c3 0x90c070828d0bb6 0xe741eb80b7048a) (w 0xb841bb80670826 0x1ee00a82071092 0x1b41fc83b90091 0x1c642c7807b194e)))))) (q (q (q (w 0x45c03389b305a2 0x1c7c04280210e26 0x4940b5407b800a 0x26447181c28133) (w 0x1ec2d285830f9e 0x19c4d980150032 0x205a00cc005022e 0x1c4203dc37710b6)) (q (w 0x10744ef40198032 0x205c4208c73082e 0xa144bb409980ce 0x1bd414e80d30d32) (w 0x26408080ff0e32 0x1c7c04280210e26 0x14e204cc019000a 0xd34255809d911a))) (q (q (w 0x26cc653879107f6 0x160c1bb8491022e 0x21244b785a500ce 0x12ac04e87d881a7) (w 0x160c4b780d3082e 0x8e404c85a50922 0x26cc1bb88490032 0x1c84002811700ce)) (w 0x16ac4ef40198e36 0x212417288db194e 0x26cc2838353064e 0x9980ce)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1144046261780258856),(3,220453289377796),(5,16980385975),(6,2040039),(8,68177841938519),(9,2535581005736524759302284861898793),(10,508960087898234885),(11,255036504203215198506912636946),(12,9372026976507169349685),(15,9445872513350387957989),(16,16979533911),(17,7932924201697455186054),(18,17114521721),(19,68726725288027),(20,38387933104204405648506956),(21,120960776290437),(22,136905372770487),(24,56631627087879),(25,127008022913064),(26,16980385847),(28,5369282567),(30,6509723665),(32,614090803521155618943298601000),(33,34155917976787563340800040),(34,463918594536169494),(35,118209782013992),(36,4575053769298483200020),(37,311995045006082753008345907222),(38,1148550411634647254),(39,1040449721154461736),(41,62127104729095),(42,47831507533831),(44,56628070391815),(45,62126970511365),(46,29139809861637),(48,17181941905),(50,1117018609252900881),(52,79723788034088),(53,2068949397241713069117247093522436),(54,69825297080375),(55,30225174866423560580292629),(56,33853944789827131569438764),(57,309518863434048459936100737077),(59,4686031507602916499503),(61,74356870952069440016293920),(62,6912868359),(63,4685981958108659130390),(64,1153060609539842277),(65,38387564200848676524302380),(66,983093),(67,172882219789998662607313889890397489209353),(69,572024229395554336),(70,6493974569610130808872),(71,995409879542931508),(73,1148544910854635560),(75,33854018585813373099032620),(76,38387970074258145517748265),(79,127008962437172),(80,55528894357545),(81,218257756291090),(82,4575229423429523963936),(83,1040449723704950919),(87,9445872494654797512744),(88,10000425012),(89,10000310324),(90,3689740666393942097924),(94,347129557624247957012525263222428429361192),(97,3763527634444456624148),(98,240188780698930505336805056565),(103,104465886920839),(116,4990007617582793320976827873632359),(117,314467601313403815575058448404),(119,38085775508339036284182582),(120,4686031501553253597228),(124,571990867366727629550089830422),(126,69825901371471),(131,1139543212245655767),(136,463926289976598566),(140,4685981945464275509295),(141,15101255734),(142,10773132750418941878293),(144,88255274414892394825711620),(145,95118829191208),(146,4685909876875389755445),(147,90718635196456),(148,125905154768936),(149,127008962027560),(150,125905692565556),(151,125905155432500),(152,14942434725583399936070),(153,1026915284114505769),(154,125906028175412),(158,572013780679335944),(161,4575076286196907098132),(162,2287671014957313785863),(163,1148544908303695912),(164,314474553042857119792132169769),(165,33549831559837081724575750),(167,311998673001179844090882596905),(168,100617059360808),(169,96218475716648),(170,84024144933895957916082194),(171,100616522227752),(172,127005875298344),(173,127004801294376),(174,138555176222816),(175,4612077863484497764393),(177,6752080356857432825943),(178,70126183859674299409661992),(179,1080992019110461481),(180,4685981960860659916841),(181,37781145733485025370161193),(182,9445872500154570563729),(183,633901773564580930594052374703),(184,1062976521021718568),(187,309518863470797812551794163720),(188,792724804889280552),(189,1044931881714614312),(190,1153058410315161640),(191,1044926384022028328),(192,125909048418501),(193,1044931881580167208),(195,62129789444141),(196,220455974060076),(197,136904567390423),(199,9445872501804441993404),(201,499956190064197679),(204,34156213048129349400985616),(207,68727664771117),(209,609136623999638260204197675048),(211,140752589291685),(213,1031442524449833012),(214,77379554490089505471111188),(215,16980090932),(217,69825900978223),(221,1071912793118523432),(222,38387158345452509347618856),(223,572024226576769071),(224,1360484308933389308519641613150380963592814596),(225,1783494176009527342),(226,990910679371407413),(227,30240126795781),(228,47832447131655),(229,572025879065714767),(231,136905372663848),(232,562979093499682836),(233,945863682880675892),(234,140204511772897),(235,1135039063399112893),(240,4169324483266855952406),(244,11879702568),(245,100615112917032),(246,1148550411634614312),(247,37783433377474536092155991),(248,11953940541167540166660),(249,5111761501465225093726586990034984),(250,1148544910854864936),(251,8892375573758436868136),(252,75263934125567694665596968),(253,3800434644936837996565),(254,11879456808),(255,16174686248),(256,247605539310827520483997663236),(257,311994743623349229471994052612),(258,90169886015539),(262,4648827229846032924694),(263,309521886228293917115322826823),(264,12282388532),(265,12550823988),(266,12013690932),(269,136904097587406),(270,11953940561512599298098),(271,125906027847732),(279,103366039732276),(280,8523427208428700975144),(281,97867541938228),(282,846774597487591476),(283,103365100077108),(285,572013784035155975),(291,1148556456263385142),(292,1040453574143393927),(293,277316099921608229407858753544),(295,139104865755256),(296,9408879935014238085160),(297,1108011414696673332),(298,8560329705974398378119),(303,68726255132717),(304,62128916832261),(305,504463087085592613),(306,4686036006804967317559),(307,125906900672564),(308,1108009767241474203),(309,563017031214342189),(310,56630687858729),(314,37782953708079925550268453),(316,1148550411030290484),(317,12685107252),(319,69823768099481484590203084),(320,12684992564),(321,1139543211641331764),(323,1139511322648936488),(324,172884213875438208930596318144694418055209),(329,120960709066900),(330,9298194941127789568041),(331,123709756727444),(332,132506252402848),(333,1148557009911996468),(335,1080943082923106374),(337,77077802501888243615932558),(340,140204444524584),(341,123623290812575686355918864),(342,53332421566486),(343,9445881518899704086700),(345,9076816018191838306356),(346,105015642824756),(348,2576175535202539489872269002842130),(349,7969556451925133008937),(351,633897844149807262387011567670),(353,4648854256392002174995),(364,20937876514619975096159613612529623048),(365,1013428677172691077),(367,1031427681042202664),(374,136905372803112),(375,1153061707440070708),(378,4685936918815998140438),(380,572025879736803407),(381,1148550411634606176),(382,38388006868658302424105004),(383,1135044010329227479),(386,103366039478324),(394,224306412503116),(395,42374132308880732105166596780568739880),(396,3556950021),(397,16980295801),(402,68727664648261),(405,9445881522749202899166),(406,75263602232786557453279252),(408,4058747614811174461495),(410,14905541237433698803765),(412,2292152474295679837296323021168693),(413,74357719601440902301278263),(414,4649142504361078218805),(415,56630687965263),(416,69827377635407),(417,9408924972660919164967),(419,38388006963242143553609783),(420,8855477553422544478225),(422,283758665985802284),(423,69826572378191),(425,62129789829217),(427,3173159765939943784452),(428,5172623588277066692124414475427880),(429,1035946118641090614),(430,631425893670518148126872502461),(432,4169419075903608242180),(433,139100167503924),(435,37782510954693658648322080),(437,126456051720233),(442,314474553079768623989408776268),(446,1044961022799544429),(447,140753663434967),(448,123709689569425),(451,8523368657783106977924),(453,118207634645044),(455,454896551404675117),(456,69825095983126),(459,136354542354552),(463,9335083949869669654580),(464,8560320698770512724020),(465,76776087263050585321775191),(467,16980574295),(468,1144046262183272535),(475,69521499588911158178611287),(480,59380405968901),(481,9408947495606456778942),(483,67625804152854),(485,17531453733450004541014020),(489,103365100068916),(494,1153061708514386092),(499,53882311630898),(501,432396696753373211),(503,968374536742551604),(504,68723436593172),(505,999917878962077719),(507,1787959292192882708),(512,53332153065480),(513,1040457423105229015),(514,2292164854299133481697757454548998),(515,77077913376038259933241399),(518,139103322161238),(519,1121500773101895732),(520,138553499295951),(524,1148550408411971592),(530,4649011904371877331020),(531,4649007398023202455628),(533,1148557008704036904),(534,1013430327178821792),(538,1148544913673478184),(541,8449577163045234466868),(544,14610384318460303433760),(550,1121500773102043188),(554,218259971039241),(559,13429734148748914237484),(561,90169886793780),(562,2617507847),(571,6510116881),(574,572013783363805225),(576,55530907574277),(577,55529901105197),(579,16175079476),(584,563012081197359145),(585,8892393618947298459688),(591,968374536339898420),(594,56629546967087),(598,69826370838587),(600,125358822285364),(601,76171181644902347901247575),(602,1108009218291196102),(603,102266461061160),(604,1085494519158644788),(605,215510721765392),(606,128108608659496),(607,572024230469304367),(608,132506789404712),(609,38388006967722100727808006),(611,132506789388328),(612,136904835899432),(615,4686035973815725793288),(616,4685981958111276490793),(617,1117024664621465641),(618,8560320698773867495464),(627,110016861775403971802210345),(628,56631425687559),(629,37480722248671019093557292),(631,4686035995257410584622),(632,1459221259547115524),(633,38387970114800438842490927),(638,16980385844),(639,69827377602630),(640,1085494519158989007),(651,311994743918447590107106361362),(652,4685981958108189401125),(654,69827377741871),(661,1026874047126208553),(662,3763527634444456624160),(668,3689754181594427990020),(669,572025879736918076),(672,572025879736991852),(678,1148553161084838065),(679,16980582625),(687,2535603291982183741980529763196974),(694,4686036006804967260237),(705,563017031214538760),(715,103366375276596),(727,1153024870982221999),(730,127558717841460),(732,633902378211913121206837182504),(736,3726485526409218695188),(739,68726724984883),(742,15053106167432971141196),(743,1107986123714625588),(744,77380587593323282916868136),(748,140750106321072),(754,140200014692404),(756,1967626491485306554722645574828038),(760,1085495064686297128),(763,572024229798363183),(764,8523219990610918957096),(767,139100905914420),(773,3557064723),(778,76473634920136141930938420),(783,213856219611140),(784,103366375375008),(786,218254266122244),(787,1044961018638082147),(788,213858904293420),(789,222652312633348),(790,3318039),(792,124807187562548),(794,5369266217),(795,38387527302855832113430532),(796,33853944789819433645621292),(797,1139528365683712054),(798,9298167939327409668244),(801,3186967),(803,3173083187703512612868),(804,1153060608666992819),(805,118781573913544846685339688),(807,3350811),(811,3318049),(812,3350817),(814,3219749),(815,3252517),(818,68726255362056),(820,3252519),(822,136905372663991),(824,139100503048244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(834,3350833),(836,59380540940324),(837,558479892791279660),(839,2576175541549400078894363406999606),(842,309515234996215998633901981700),(843,609131486839280785672988925960),(846,3252549),(847,3318085),(855,222657145061452),(856,217709342736460),(857,1787978535861379090),(858,1801492083522560018),(859,3320801288466613714948),(860,218259904036963),(861,216060880781411),(862,222108194734179),(864,2576175538829280073252304631316526),(866,3318109),(867,56630687973398),(868,3318111),(869,215423027224516386889220145170),(870,110621398517234025747955790),(871,3285359),(873,495452588020785193),(875,12684591156),(877,14610393316862055637047),(883,110621398472192531379150926),(884,18135842856281025699545094),(885,141295700902000),(887,158880638222340),(888,8302030247448297455764),(891,9445881488104787468326),(892,51133398310982),(896,9150233644884560765015),(901,3542202753600629358668),(902,8892362092100639424552),(903,69827377618952),(913,56630687752233),(914,1148557009375502524),(915,314474552710833739215743172652),(916,10000318516),(919,17181057076),(921,1121500773101920308),(922,309501634506904309066553769988),(925,34155844158293768698740745),(928,69826370822199),(929,130306959990909),(930,1002769818758124531896023425045),(965,140202833838288),(967,31133308234818612279812137),(968,69827377741886),(970,1153061699252314167),(971,1108003718115508390),(973,56631157776406),(974,314455812589526081664652034054),(978,6509740049),(979,1107986125191168052),(980,224853684822022),(981,43985028784149),(982,34088551882774),(983,37782658343973372821651460),(986,1564844),(987,1107989424463314984),(988,118760409899029),(989,136350247354464),(990,135802303840308),(995,140200014921878),(996,9076811512942943682583),(998,8264807945942893772852),(1000,572019281996038231),(1001,563009333156831302),(1002,30240126828564),(1003,9445872508951536042172),(1004,3320765255823988736044),(1005,508960090381574231),(1006,1153061708849963198),(1008,12617670708),(1009,26642366473),(1010,120960776331412),(1015,55528894136325),(1017,572025875844210733),(1019,216057591799814),(1020,140204713124072),(1021,9371765713852779126825),(1022,69825498669118),(1023,1085491217536647220),(1024,1139547610493452340),(1025,17114800344),(1026,136905708412968),(1027,572019281996005438),(1028,584376917884796147473044504628),(1030,32989040254996),(1031,1108009218291196054),(1032,69827377725500),(1033,454896551270432809),(1034,68725986926624),(1035,62128917299232),(1036,136905708413160),(1037,2555863417153749640113457493278761),(1038,33854018585810625662386222),(1041,140200014569524),(1042,252555787978608090124245843972),(1043,9445588744786985230388),(1044,8560320693825529217076),(1046,274751466596843564),(1047,139104395599924),(1048,140204444622888),(1049,563012082606932016),(1050,32989040255012),(1051,851271047671849061),(1052,123709890969806),(1053,824228557710172247),(1056,62128917282848),(1060,62128917102633),(1061,5369282601),(1064,30240126844950),(1071,4698177577),(1073,8322490455),(1074,29140413915141),(1077,8523409190731657134287),(1081,68725852823612),(1082,314474552969038610054706028588),(1083,1134975282261442614),(1084,135800693096500),(1086,1013428677239939205),(1088,104465417109565),(1089,47834259308599),(1090,3691249671),(1093,463925193283657781),(1096,1153061704621752480),(1097,47833453879334),(1098,75263564979018138305568871),(1099,16712007895),(1100,490921499461754888),(1101,2751725590),(1102,571987392802971689),(1103,1085494519158571117),(1104,103915861745684),(1106,53332622442513),(1107,2751725588),(1108,1031443076353261701),(1109,55528894308390),(1110,1459221260285812740),(1112,4169324478868675223593),(1114,508963388110790697),(1115,572019281995890735),(1118,3221561382),(1126,495452589698629654),(1129,1153061704957165713),(1130,33539064520726),(1131,9076883578784056729640),(1132,37936842579973),(1136,16711950551),(1139,9076811514592278274246),(1140,1108004270018969750),(1142,170161456479554950114239618792342096896044),(1143,60480052568102),(1144,70124560519167615516966952),(1145,1107994922022486151),(1147,38387490413869084560539692),(1148,29140346839060),(1150,12483698728),(1151,572019281996062758),(1152,140203907088436),(1155,69827377872990),(1157,572019281996062765),(1171,118207634522244),(1172,1040453574210543748),(1173,127005875388591),(1174,633902376145341804362129260566),(1179,9445872513900143747260),(1180,1080981565830127687),(1181,9076843046387410083975),(1182,572025878663061551),(1183,572025879736934494),(1187,1121531563320582360),(1191,69827377856604),(1192,8892371100950437871782),(1195,1112515566226948150),(1196,1153054008040226868),(1197,60480052453414),(1198,139104396026033),(1203,463924641380319239),(1206,62129655119889),(1214,1148555909729329329),(1215,16980091054),(1216,572024229395554372),(1220,69827377872958),(1221,56631627382820),(1223,572025878461775924),(1225,140754200363191),(1227,1787976885586771972),(1229,118209782268051),(1232,17114603735),(1233,1153061708514443439),(1236,4612194980714644938793),(1237,16980353230),(1238,563017030140936269),(1239,38386973868998525683163140),(1241,62128917086216),(1244,1080932088410931287),(1245,572013781216305193),(1246,17181909207),(1247,31131979875570177766735876),(1249,12685000756),(1252,218256749289476),(1254,4685981958111746252841),(1255,4612172457768168833068),(1256,56631426277455),(1259,495452590638030889),(1262,9445872508951535780027),(1264,9076798001593970188423),(1265,4161200147),(1275,463926291654434857),(1277,3221561380),(1281,14967038156),(1282,572019281996062790),(1285,68725651234869),(1291,21104030014087648602418576122127507497),(1294,1108009218291195975),(1296,3691151367),(1297,571990141984759834),(1298,981903480117117076),(1302,69827176046639),(1306,1824027674583752780),(1307,1783495277937418316),(1310,136903963369620),(1312,4132331908230449299472),(1313,486444287844851717),(1314,314470621930798349222781698064),(1317,572013781216280623),(1321,118209782145156),(1324,255033179546553311831286497284),(1325,2662705),(1326,490925348289355796),(1327,572025875709927444),(1329,1139537163924217958),(1331,314474553005990655443782287404),(1332,56628540153892),(1333,454917444944371744),(1334,38388006882153158119112748),(1335,96114288681857373186736174),(1336,9076798001593969721415),(1341,68726255534157),(1343,6375989316),(1344,463924644199129120),(1347,255033179546539802133392408580),(1351,563017029805056045),(1360,563012083211083824),(1365,1139543212379906212),(1367,74357424381469331744276614),(1368,62129319985231),(1374,6752080356856761688151),(1376,572025879736918108),(1382,12282159236),(1389,16980582615),(1391,3468393257657849970692),(1393,138003475005509),(1396,7583858705),(1397,17114800353),(1399,7583875089),(1407,441397847553171511),(1416,136904768757976),(1418,9076798002144061571207),(1421,9335137996365948010660),(1424,47832917008437),(1435,1135039063399170237),(1441,1148557009375502556),(1452,136349106503689),(1455,2535603286540910613948541442342918),(1457,38386715538020300621275180),(1461,118478530806414892184436742),(1463,563017031214538822),(1468,563000534513369133),(1471,100617059352726),(1477,3320801288470640820242),(1481,17114800343),(1482,572025879535558743),(1483,17114800360),(1489,51682885427238),(1492,508963389251969065),(1495,125908712800453),(1496,139103322169492),(1500,454892702778163205),(1501,56627600588807),(1506,6912925715),(1509,60480052543575),(1511,47832446959624),(1519,139103322169540),(1520,999917878961823879),(1521,999917878961578119),(1522,1040455223477985427),(1525,38386900045993434027507756),(1529,30829305680793252013326340),(1538,432396697558696012),(1540,572024230469533775),(1543,572025879736934462),(1545,572025878663061566),(1547,1148550411634647206),(1548,47832447131668),(1551,463901001410486280),(1553,37783101318059662709833774),(1558,9445881521099398504638),(1571,4612194981816908029993),(1572,69827377856572),(1574,508963389252026455),(1577,572019281996062807),(1578,60480052510807),(1580,255033179546553315131432206357),(1585,68723436593188),(1586,14647174208971610841094),(1587,572024229798355023),(1588,310776963134562310),(1589,1013430876867526816),(1591,69825901322327),(1593,53331481591816),(1594,222657547345936),(1595,283753167957860360),(1597,68726725271643),(1599,68726724976693),(1603,62129789599789),(1607,563017031214809165),(1610,62125561405457),(1612,140754603065569),(1617,56631426015279),(1619,62128917299292),(1620,121503618965598),(1621,47831507435527),(1622,15089900570890291265540),(1624,727939572700690847966047551493),(1626,123616428434603792144596998),(1629,441397847553171506),(1631,12819292332),(1632,1107986125593870486),(1638,69825297096763),(1641,1783487578738401321),(1648,2662693),(1649,1085497268072390852),(1653,69827377356839),(1654,237713202851774116047855476780),(1655,1318928),(1656,141304357847136),(1659,74355948493304299130757207),(1669,572024230469156911),(1670,51132458631176),(1671,9076870067983295496291),(1672,572019282331172911),(1684,29319956398883712532529156),(1685,572024230469533743),(1686,508963389318815791),(1690,5369282577),(1740,8191286718314249896081),(1741,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac10484ad1025 0xc9c04c84170fb2 0x26cc2838353190e 0xb940338377116a) (w 0xa2204cc7211092 0x24fc2b6834d04ae 0x22d442489bb181e 0x26439083770922)) (q (w 0x1c5438d80050032 0x18ac0f88172800b 0x172433b82250d3e 0x31dc68540199416) (w 0x9418d409983ba 0x1b2c01c409d810a 0x2ac12281e1080a 0x81c02180c30182))) (q (q (w 0x9404e87530ec2 0x298a01cc08506ee 0x21401c80250856 0x2f201cc0050e3e) (w 0x109c2c48a7f15c6 0x942eb875b0e8e 0xfe440b8413102a 0x276042884107f6)) (q (w 0xfec40b88150671 0xf8404e87111082 0x1401285950072 0x94389409d810a) (w 0x2de402540bd810a 0xddc10380430182 0x175c22787111416 0x1401c809d017a)))) (q (q (q (w 0xff419e80c48087 0x10c3888ca707f6 0x1401c85d7017a 0x7d42be81c48087) (w 0xf8438c804b8126 0x10c2ca8005004a 0x24e042884107f2 0x9bc2e584d90e2d)) (q (w 0xac42c68251062e 0x27607f8025089e 0x27465383f90095 0x1401283e10e32) (w 0x21401c83770b2a 0xe638d80930086 0x94021c31b0e3d 0x802025c085000a))) (q (q (w 0x24e103816b0586 0x2761f887b91415 0x124445880150125 0x53c3a3401586ee) (w 0x53c3894015802a 0xaec04e80150472 0x175c4d982d10096 0x1654002802507c2)) (q (w 0x56042803900ce 0x1541b380ab1a51 0xe602e88a7102a 0xc5417481131969) (w 0xff41fd830d15be 0x19c200844f08a6 0x5438d40558072 0x110406d83c6802b))))) (q (q (q (q (w 0xc3420a845503de 0x1c6c1738377189a 0x14012804b0e26 0xc62002c085002a) (w 0x109200ac003018e 0xf241b48371072a 0x6e4365830d1106 0x2c8405580dd10a2)) (q (w 0x1c52025c0c30182 0x1bbc0814005800a 0xb8c1b4884a80bb 0xe5413588ec8127) (w 0x220c3cd83c71562 0xb9c0608b211116 0xb9c496879a818b 0x34e1fd87da818f))) (q (q (w 0x2dc06f882510a1 0x4642c78433101e 0x71c01a878d0efe 0x163c4ab4117910a) (w 0xb6c52987528233 0xc7406f80a91762 0x12d4474842f016e 0x5e20a6c3d911ce)) (q (w 0x7f44cd838710fa 0x1d4c384886b02b2 0x1441688bdf0efe 0xb84577830d060e) (w 0xf6408b8119029a 0x10b441c4117873a 0x1c24435810b18d6 0xe741ec80350efe)))) (q (q (q (w 0x2a45d8871e829b 0x1bea06fc0df029f 0xf64309800b02da 0x4643e480de82d7) (w 0x45c1b2837b029a 0x1f5206fc39d07b2 0xc3414680dd010e 0x2dc17083070486)) (q (w 0x8c440784b50eee 0x1dfc2c78be50866 0xf6410380350f1a 0x5ac1688ae8810f) (w 0x112c43b811797be 0xd941bd814c82d7 0x37c002816b010e 0x10343b04087800a))) (q (q (w 0x21e002808701bf 0x10340028035022d 0xb84473416b800a 0x5b61b283811096) (w 0xf640b6814d10ed 0x163c1a487090896 0x21c042877f0ec2 0x1aa043c16b000a)) (q (w 0x22140e381bf0986 0x6ea0a6c5a504d6 0x28b4688853109b2 0x46a0b5c5a50362) (w 0x40a0a6c721029a 0x1ac32b88d900b6 0x1fcc1f88a210cee 0x31d202dc5a5037e)))))) (q (q (q (q (q (w 0x2fcc19a803b00a6 0x2ac06b88510486 0x16940df805b015a 0x112c3908053840e) (w 0x104c50e8aee80b7 0xd3432b87910206 0x12ea0b6c44b0cee 0x14ec168864b15d2)) (q (w 0x5ac0b68271013a 0x21ac08c85a504d6 0x112c0a6805b06b6 0x1d5204ec3d9073a) (w 0x16c1ad809d0066 0x1aa019c14d0896 0x16e4068a2104e6 0x21c00280330e25))) (q (q (w 0x102413f87188067 0xf641ce82970fca 0xf2a04ec8a70152 0x4fc3ce411987e2) (w 0x35c42882430e6a 0x81c43281190156 0x264135811b0233 0x1404e80670b4a)) (q (w 0xce39080870066 0xffc0b9822307cd 0x189436284f10076 0x19cc33b869d0d72) (w 0x9ac00c80ab00ce 0x21e05580670b06 0x21da019c0330e25 0x201a04ecbb10106)))) (q (q (q (w 0x13cc1b483710052 0x8b2014c8b700ee 0x61c0a788f90a32 0xd342ef40778a0e) (w 0x3c411485610412 0x112c01485070106 0x112c04e4029810a 0x37c03b80290152)) (q (w 0x1d52014c033000a 0x1e3403bc0350016 0x1292014c0050052 0x20c1a688b70606) (w 0x9ac60783f101ca 0x1cec186409d8b4a 0x24fc38581fb0682 0x150426c85a5191e))) (q (q (w 0x38a072c0ab0a0e 0x129417583030c8e 0x21cc138834d116e 0x2b4055808301ca) (w 0x9ac49f8c0f013a 0x5408f409d8b4a 0x194432e8643002b 0xbac081822b0ca6)) (q (w 0x328c252837b0aca 0x303c041834d116e 0x150426c85a504d6 0x46e1f8809d0a0e) (w 0x12941bd82eb00b9 0x21cc138834d116e 0x46c05680ab01ca 0x1694135809d0106))))) (q (q (q (q (w 0x112c3908c0f127e 0x17601980050052 0xd32041cbb101bd 0xf9400c409d87e2) (w 0x27405680ab01ca 0x26ec2d2826b0132 0x311c0338c0f127e 0x112c02e80290e42)) (q (w 0xa605e8033000a 0xce3348cb10c49 0x17604288630051 0x301204ec0210f19) (w 0xd3c4088c4909be 0x160c611820e817b 0xdec0318aef097e 0x85c47e40e58b4a))) (q (q (w 0x46e14e824d058a 0x1c44677859102b2 0xbf405e826f01ca 0xfc4225834f14be) (w 0x46c450824c817b 0x16440ac8109053a 0x30c38c80bd0eaa 0x40c64a88bc817b)) (q (w 0xcc32a867319a6 0x306465580e10176 0x19c019c8a703a2 0x2ee1f8844b017a) (w 0x303c52f84a50699 0x314173872107e2 0x1402e844b0176 0x14c29640bb8052)))) (q (q (q (w 0x1ac44cb830a80a7 0x2fc26140bd8a72 0x1694135839105fa 0x46e2c180bc81cb) (w 0x1ac433984df1a55 0x9ac02b87e30986 0xdd408d413f8b4a 0x14c072813f0b06)) (q (w 0xf9a029c34f0b4a 0x21c3a282090d7a 0x2ac05680190236 0x160c04c826b069e) (w 0x157a043c5a500ce 0x13643d7836118f6 0x19c04c8583010e 0x169405580ad00a6))) (q (q (w 0x12c2964053869e 0xb8c1b4830c8097 0xb62043c665180a 0x2f42d4837109be) (w 0x39604980670236 0x1c8209fc3e506c1 0x174002844b00a6 0x46a029c0290176)) (q (w 0x314c63784ff0e76 0x1c8417385a5069e 0x2b4055805d00a6 0x3262029c0290176) (w 0x46e28280bb8c0e 0x53638884350e31 0x5320a7c5c70451 0x142eb844b0096))))))) (q (q (q (q (q (q (w 0xca025c02900a6 0x1bd2019c06707e2 0x12c04287190692 0x17241fc878a829b) (w 0x3941f185a70702 0x175c469826f1352 0x112c01980ab015a 0x12c0a6810b0c0e)) (q (w 0x14014805300ba 0xafc05b80c68067 0x31424a85d7054a 0x112c014805d0066) (w 0x224400280530c0e 0x181c37a810b03fa 0xb9c577800500a6 0x2d2025c0290066))) (q (q (w 0x5c4ad40b581b2 0x9ac29b853d1416 0x10942d387d30df2 0x24c42583710f1e) (w 0xb9c5e2804b04da 0x14c2eb805d0066 0x16002844b0052 0x5e01a800b0e9d)) (q (w 0x462014c249001d 0x25c4c44033913a 0x1c6a025c34d0f22 0xdcc1844005800a) (w 0x139a029c3250206 0x57c3d48a0b0dbe 0x2d7a02ecc190392 0x5d411282230276)))) (q (q (q (w 0x1474516842113f6 0x25e2d280ab00ce 0x139c19487450db9 0x19c00c804b18fe) (w 0x169405580ad00ba 0x2fac31b4019812e 0x4543d7866518c6 0x19c04b84cf0032)) (q (w 0x262200cc0ab015a 0x297c47b87d9094a 0xb9c0e58c6f09fe 0x2de4393409787e2) (w 0x301405e85671416 0xc540568455195a 0x31bc27f80970d62 0x2f65e282e70396))) (q (q (w 0x31608083790d2d 0x1c4c38a839d0b1e 0x184403040c780c6 0x1c6406386f50e3e) (w 0xdfc3894061800a 0x1403080c78c36 0x1e04012875a80c3 0x396012872081b3)) (q (w 0x1d52085c713010a 0x29a08cc747004a 0x5ec01182550af6 0x56426081ff0be2) (w 0x38c1ab830a8047 0x536005877e8277 0x57e3c680250ec1 0x1840b5c8630109))))) (q (q (q (q (w 0x4dc170895080c3 0x434168817310be 0x19c2768aab19c6 0x61e18c863682db) (w 0x1b3428a841710e9 0x22e2d288150116 0x2b405584530381 0x169440688351022)) (q (w 0x1b9a0cec7f3040e 0x6d635986b50626 0x6d400180ab00b5 0x70c0c486b90ad2) (w 0x1b8c045819d04e2 0x6fc3f982070c96 0x1fdc1fb40038b4a 0x22c44286e30dca))) (q (q (w 0x22e2d281bf0fe6 0x2e406b80eb0571 0x28d41a086cc8173 0x37401d84ff061a) (w 0x19e402d806b0dda 0x1eb4428828d066a 0xc04580b90632 0x1c542d281bf0fe6)) (q (w 0xe00280610a6a 0x312201dcb8b04e9 0x1c4202dc27309ca 0x8c38940038006) (w 0xe00280030e32 0x19c26780330115 0x284631804a8047 0xce03384cf022a)))) (q (q (q (w 0x1429a80230e21 0x8e38a800300c2 0x16945168ceb02e9 0x12c0a48a0a80d7) (w 0x22e033806b099e 0x318c63f810d113d 0x133c019804b0eca 0x22c3b3806700d6)) (q (w 0x18411c80338a6a 0xe0018023000a 0xc011c0c70009 0x195c02b80528007) (w 0x1194365842119da 0x21440c383350c56 0x6fc05680ab0722 0x30c3f980c11642))) (q (q (w 0x14d438885a5037a 0x14e0018061000a 0x12e52f83f10095 0x1c5438c841b0bf1) (w 0x5ea045c0530006 0x1c642608159034e 0x14c045861b03fe 0x1740194053800a)) (q (w 0x6402540338a6a 0x112c02e806700d6 0xc03080530066 0x312001c0050a6a) (w 0x394389401980c6 0x12e001810a8067 0x14e3ab80250edd 0x111c21f85791449)))))) (q (q (q (q (q (w 0x30c203833b0152 0x1ae28d85890982 0x146c03583590e21 0xf8438c84c10b12) (w 0xef404280050b2a 0x7b438c406b8096 0xc002872100d6 0x22e08a817680d7)) (q (w 0x22c002804d0e2d 0xe402a81011416 0x1c6439082fb00ce 0xc025805d077a) (w 0x14030806b0a6a 0x1c8428d80ba8073 0xc00280390e32 0x26ac0b785328007))) (q (q (w 0x13b42aa855b06aa 0xfdc36d4039898e 0xf9c22b404b8092 0x1ea43128315146e) (w 0x2a04535804b0156 0x11ac4b38a4b038e 0x1adc57f404b840e 0x8a43f789e30ffa)) (q (w 0x12610380490286 0xb2c543826f071d 0x35c3d6828b051a 0x3fc02480ad0156) (w 0x1c5c23589670096 0x125438f86110072 0x7fc1038a4b0bae 0xe638a8003000a)))) (q (q (q (w 0x7fc30880af0e21 0xe400287130e3e 0x8e04280330046 0x316201cc2710249) (w 0xe643934049840e 0x1a542358a7b0ad2 0x1694024831914b2 0x12e1038a4b0fe6)) (q (w 0xdbc2298639129d 0x36c46c8bb9061e 0x1241fb804b1392 0x1fcc1038a4b0ce6) (w 0x125c1f340398072 0x18e463d894f120e 0xc3c17283730d5e 0x40c46c8bb90616))) (q (q (w 0x195c1fb89c901b6 0xfc433b86730096 0x12e3f982071496 0x288c194851107d5) (w 0x9c463f8a0b0e82 0x1fcc01c804b0092 0x5201cc2071496 0x253c1b784e300fa)) (q (w 0x26243c88a67146a 0x19cc1a6862d0cbe 0x5652f83f10cee 0x18b43f1815501c1) (w 0x15942fb86770ce6 0x8a2024c60b0456 0x26242b2828b1102 0x12400a85130bee))))) (q (q (q (q (w 0xe40ff85a519de 0xfc401e80050a6a 0x56011800314be 0x18ac3c882eb0261) (w 0x1eaa024c677069a 0x12e1b78815064a 0x241c252841703f5 0x169402585131312)) (q (w 0xfec01d807280ab 0x8246318c7f1416 0x1ac429c80a28077 0x16c54783fb03f6) (w 0x12c05580ad18ce 0x15401d80490b4a 0x12c05580ad18ce 0xe400a803b8b4a))) (q (q (w 0x1429a80030046 0x42c00280c70e2a 0xbac01884f0802b 0x19cc34f862b0fc6) (w 0xe617584f08047 0x19da024c69f0c56 0x843b640238046 0x21404b88628097)) (q (w 0x1e6c28885e880ab 0x2f1420d823b18aa 0x2f40b5405b98de 0x1d4a02ac05500b6) (w 0x15c278405b8c76 0x196c330861f0d3e 0x1b1c01b814a80af 0x15942b38bcb0946)))) (q (q (q (w 0xde173811f0456 0x203418c819b14b1 0xfc45e280c10faa 0x2f2c0a584a280bb) (w 0x8b411582730aca 0x402f830b003a 0x53a000c3f105ce 0x15c01b827314ba)) (q (w 0xfc402e80ef0002 0x14d40b58bc505ce 0x274428b400180aa 0x1e6c46684a5072a) (w 0x304590888b1106 0x145a01bcbc505ce 0x158c1ca834b0326 0xb9c3cd86c7119a))) (q (q (w 0x1fdc5b54057978a 0xdc02b80bf016a 0x14d402a8001015a 0xc002801505ce) (w 0x6cc47c868a8003 0x21944fd822d0412 0x125c65d40158226 0x8a408780f10d16)) (q (w 0x191c105860b0136 0x4f44dd80e1002a 0x262200ac2eb00ce 0x29041a68175093a) (w 0x26ec00a83f103a2 0xde01e8067027a 0x29042b28ccd0451 0x1a2a02ac05909d2)))))))) (q (q (q (q (q (q (q (w 0x15602a86e9199a 0x17608788f913f5 0x114402a83f114d9 0x229c01e80371096) (w 0x4f44dd805d01c2 0x16ac211403780ce 0x8a42b284e880ab 0x2240ba405f8dd2)) (q (w 0x15a432c84990206 0x1c2c45683ed0d42 0x82412e8ccd10ca 0x229c078868b0a22) (w 0x4f402f80370b82 0x19c070805d1376 0x5442f884b063e 0xc4431c8c7a802b))) (q (q (w 0x177c36485110846 0x169433b834d0bc2 0xdc02f801504e2 0x3844dd813d0b82) (w 0x14d4019805d00ce 0x40018005010a 0x87452d81e6802b 0x4ec1bc80590062)) (q (w 0x31cc10480a50c8e 0x19c09e889b0046 0x92a011c0fd1376 0x1ad42b44031937e) (w 0x127424d85dd006f 0x1c33e81e702ea 0x16b410482eb0fee 0x2b4055813d0062)))) (q (q (q (w 0x79c02c400780ce 0x1a6c350861f0d0a 0x1144666881309e2 0xc410480071096) (w 0x2b401d80230202 0x26ec033813d0156 0x19dc4558048800f 0x2ac0568067137e)) (q (w 0x21dc04187148047 0x26ec29a80070152 0x187c34f8038800f 0x204c27386d50dba) (w 0x82400382711416 0x2ac05685350046 0x29ba003c067027a 0x1a442b084f1093a))) (q (q (w 0x1ea43fb82270d42 0x2eec0b98689032e 0x614087889913f6 0x4f44dd80ad000e) (w 0x54042803300ce 0x1e0008003000a 0x1e3c20d80bd0021 0x212c19f826d063e)) (q (w 0xf0a008c08505ce 0x16340108409048e 0x16c375809d035a 0x561de85350096) (w 0x18e432c81db0555 0x98c36f89fb07e2 0x14d400a87d308be 0x109402e831f010a))))) (q (q (q (q (w 0x229c02e84510b82 0xc7c3c784130e46 0xb9c425833f04da 0x80c05a40158022) (w 0x4402b8015015a 0x9b4425833f063e 0xc000800705ce 0x3302000c0050a6a)) (q (w 0xe2c980cd0432 0x163b2800b0eed 0x1d5a003c6bb006d 0x1dc3b7401181be) (w 0x560af8011004a 0x8e3bc80250eb1 0x42018c4431b31 0xff42e640378042))) (q (q (w 0x64400082b28073 0x140446b870d175e 0x42c7846f0972 0x1f1c10f8acc8077) (w 0x2d2024c0010422 0x229c17380e30036 0x3a025c06704da 0xfc02bc72908c6)) (q (w 0x7fc2da817b0306 0xfe0008129098e 0x7cc3f0893b001d 0x4ac26a8337166e) (w 0x163c23784bd02e2 0xaba02cc0010252 0x17621c82a5104e 0x8d202fc6110ba1)))) (q (q (q (w 0x6bc00085d30762 0x131c58d85730af6 0x409484ed0926 0x1041cf84b680c3) (w 0x2c544f083d7075e 0xe742ca8a0301a2 0x84c3188d9b0f7a 0x8dc059800f045e)) (q (w 0x409481af07a6 0x56c49d817e8083 0x2cc0078041097a 0xf4c31887bd046e) (w 0x1840008129035e 0x1342020c0430e3e 0xa2030c07f135e 0xa61ce82dd0302))) (q (q (w 0x110c0188249124d 0x1ce05981aa80d7 0x3dc21e826901d9 0x25740d782c680ef) (w 0x1c62041c29d0c22 0x15cc404810d14d2 0x6bc3eb89370c92 0x21600084ed0c22)) (q (w 0x16bc2ab83830df5 0x202409681910a4a 0x15ac2b989ab0032 0x277449b86490baa) (w 0xe74308895d035e 0x5b4042800109da 0x182042c0410e3e 0x26cc1308353064e)))))) (q (q (q (q (q (w 0x19c534871b0a0e 0x2dc07c823480c3 0x26ac0358031025e 0xc6000839d0526) (w 0xf5c035c07900ed 0xc4058838b0e52 0xb84168839f0f6a 0x1bd442489b3020a)) (q (w 0x163c23780190e36 0xe740d780610e32 0x94a00cc00100ce 0x4388843b0b26) (w 0xcc0008019035e 0x10438f8021010a 0x17542b988088033 0x18440d789370c92))) (q (q (w 0x42768a69021a 0x184041874880c3 0x64083816d0ece 0x186000871f0082) (w 0xf4c07d80790741 0x2dc209828b08d2 0x134c36984a1021a 0x504534807f09a2)) (q (w 0x42ca84950a0e 0x217c0658a7080ef 0xe7416881810052 0x1ac124407f8b1e) (w 0x2cc070800f016e 0x163c1ce80a90162 0xbcc4d5406b8002 0x1ed403580310526)))) (q (q (q (w 0x1d9c237807f073e 0x19437f810500ee 0x165401a81af0ed2 0x6402080670e3e) (w 0x1f32018c00100c2 0x106000874900e6 0xc40208117002d 0x54030871f0032)) (q (w 0x10c38f80210032 0x66000805e802f 0x1c72018c0b31151 0x1c7c56d8017802e) (w 0x4dc028817e8083 0x1e12021c893061a 0x1c4c01f82a90746 0x343bf815d0082))) (q (q (w 0x12414a403f802e 0x5c00680410e26 0xb414a4049807e 0x1243c684b3001a) (w 0x340ae877f007e 0xb602080170e26 0x7e2648609003d 0x26aa01fc6090101)) (q (w 0x2d0c195835d06be 0x160427684c50e4a 0x7340d140498bea 0x84416f840f0bfe) (w 0x426481290b0e 0x1862eb83a880bf 0x17c03083b70ed1 0x34264801f0b6a))))) (q (q (q (q (w 0x5c2a780410e26 0x182039c001005a 0xa9c30a4061801a 0x84410f8acd089a) (w 0x1d9c39187490b0e 0x34039803f00c2 0x5c2a780410e26 0x1e0201fc001005a)) (q (w 0x7c02489930ff6 0x7e0068609098a 0x1fe43c383770085 0x7c39181290992) (w 0x1d52021c00105ce 0x13242da87f900be 0x21243c340498002 0xa6c5d4874e80bf))) (q (q (w 0x7c021804900be 0x1c4c016803f05ce 0x7e00080170082 0xa6c3a4872302f9) (w 0x7c3b785810bea 0x1c4c016803f0a9e 0x1c6400080170082 0x121a00bc017001a)) (q (w 0x75c247401f8002 0x5c2df84bd02e2 0x270a016c0010252 0x1ef40bc803f83d2) (w 0x458a8be317c2 0xa61e980288083 0x10e10a80b10465 0x5ec0b2815300ad)))) (q (q (q (w 0x8e426381ff0b6a 0x1c6c024c0010252 0xec0244057892a 0xec02c877a8077) (w 0x1c4c02b80170b7e 0x1e94634803c8077 0x66401ec00108ee 0x303c283807d051a)) (q (w 0x1262d28377097e 0x12f4016802909a9 0x4a4024871908de 0x1c540008535002e) (w 0xa6019803b0e26 0xee06082f5068d 0x2f3c12280a90409 0x60c0bd8051026e))) (q (q (w 0x30409484c703fe 0xa4024c71b0002 0xb9c1e381ee80a3 0x1cbc30e81470e32) (w 0x16fc15687a50dea 0x14d401480c1002e 0xa638a800100a2 0x4407872910f1)) (q (w 0xc6000803080a3 0x10402880cb001e 0x1461ce83d90866 0x401481290e26) (w 0x1ca41da40498092 0xe741ec83f90082 0x104c000871309de 0x4a4607893f051e))))))) (q (q (q (q (q (q (w 0x1c4a020c001002e 0x5c2df871900b2 0x142020c5350082 0xb22028c0010252) (w 0xa9430382cd007e 0x10408480510ec6 0x30140cf403f8002 0x2dbc1ca850919da)) (q (w 0x1143638331078e 0x23c2020c2e70f36 0x140c1d0818d034a 0xb426a833707a6) (w 0x16fc23784bd02e2 0x429a8129002e 0x1060208718805b 0x102022c60705dd))) (q (q (w 0x12401f80c1005a 0x1c7400b80290896 0xb600080428053 0x1a01fcb5901c5) (w 0x1e4428a86e30d9e 0x1e2d2870f1312 0x8f40a0813901b2 0x38c04a806f047e)) (q (w 0x1060008067114e 0x307c09e81951489 0x10e033814114d2 0xc940908ce105ad) (w 0x10c0448635003a 0x19c0a08a69183e 0x10438c80010b4a 0x760198473002e)))) (q (q (q (w 0x8f460b80070e41 0x1bc09b8139047e 0x11cc45380e3012a 0x7424a8067002e) (w 0x1d0c14940078002 0x1ed403f806b19c6 0x11bc03380170dea 0x408080ff0972)) (q (w 0xa6438a40418e26 0xcc07f80410e26 0x100a003c01d000e 0x1c38d401d87b2) (w 0x150431384a0800f 0x5045348507021a 0x134c00b80070e32 0x10601480070a6a))) (q (q (w 0x13bc0a28c65146d 0x10e0008811131e 0x113c01c806d0cf1 0xddc42484910086) (w 0x160c04c870f00f6 0x1c52021c0670b4a 0xe742c78043003a 0x1c4c24a8017000e)) (q (w 0x1e01980290082 0x7660283251a19 0x1c419183250c69 0x742d2894f033e) (w 0x11cc033870f0076 0x5c06083910b4a 0x304c1bb8a16803b 0x40c33a86528083))))) (q (q (q (q (w 0x19407185830082 0xe4400e82f900ce 0x1c06080290b4a 0x134390401d802e) (w 0x1c8c38c871b077a 0x1060038029003a 0x14e41fc84df139d 0xb4400d83bb03ba)) (q (w 0x26cc1f084910026 0xef422582ad06ee 0x24c39180670182 0x4e0008c190152) (w 0xa400380410e2a 0x1bd200dc473002e 0x1c842c4860700ba 0x1c8c00e801b0e32))) (q (q (w 0x19c07180ff00ca 0xa400380410182 0x112003c71d0002 0x1c388401b8002) (w 0x1504234837c800f 0x141c3e884d305a2 0x7aa00ec49504da 0x4a4108821f005a)) (q (w 0x35400740298002 0x4d41f78003043e 0x1c00082110e26 0x106441d87208007) (w 0x2ea400087190e36 0xa400180670e32 0x1060008007013e 0x1c6c02580ff0ffd)))) (q (q (q (w 0x11cc00087190e2a 0x1c82021c001013e 0x1c5437a801d0036 0x19429a809f0e32) (w 0xc02080430002 0xe00b80070052 0x2aba003c585128d 0x1a00ec895124e)) (q (w 0x1e389800307b6 0x1ef4160827b11e1 0xa6000859f0b42 0x9ec4e181e911e1) (w 0x16d400780291052 0xc09484c9005a 0x7438d40298002 0xc40068585073a))) (q (q (w 0x1c6400b800307b6 0x1e1a00ec003001a 0x18f40548803065a 0x62c208821b07ea) (w 0xf6c1ce85bf0896 0x5e00e80170006 0xa016c8030edd 0x5c016403191c2)) (q (w 0xa4003801d0062 0x1c8c389800307b6 0xc00687190052 0x1ccc00740078e22) (w 0x161c13382530192 0x1c0018211043e 0x1c3c40e40038002 0x5e0738a22800f)))))) (q (q (q (q (q (w 0x76000872f0e11 0x8ca014c001045d 0x414040318002 0x10e00082368083) (w 0x2ca022c0010161 0x410840498002 0x13600081ae8097 0x173a028c0010b2d)) (q (w 0x44e140578002 0x17600085e480b3 0x19c202fc00112b1 0x425840658002) (w 0x1b6000827880d7 0x14aa037c0010dad 0x448040718002 0x1de000830480e7))) (q (q (w 0x20b203dc0010569 0x4400407d8002 0x20600089ce80ff 0x1f82041c00103a5) (w 0x441140858002 0x22e00084fc8113 0x127a04ac0010f4d 0x427740978002)) (q (w 0x26e00087288133 0xa0a04ec001105d 0x4397409f8002 0x23e000808e8143) (w 0x49a051c00106c5 0x409140a58002 0x2b600082868157 0x472057c00103ed)))) (q (q (q (w 0x43db40b18002 0x2ce0ae87888003 0x3a029c0530ed5 0xc205ac08500ee) (w 0x15a024c049014a 0x1240078045019a 0x1162c9804b008e 0x1340ff8611058d)) (q (w 0x11c05587b4808f 0x29402140198032 0x2ac0b24043801e 0xb1426682a10f6a) (w 0x33bc37a81fd009e 0x13e001802f007a 0x13c02bc09b0085 0x1bc042871f0032))) (q (q (w 0x2bc03a4019808a 0x187404885510712 0x7f403c8069011a 0xf467786f50142) (w 0x10a004c009005e 0x278c00b402f810a 0xc545b187d90c9e 0x20c27282d11302)) (q (w 0x31240d883fb07fa 0xbc13780590b92 0x1c5c38880090136 0x16fc022839d0b4a) (w 0x2600c80030bae 0x1c5200bc08500ad 0x1c5400180710012 0x13d432480288013))))) (q (q (q (q (w 0x184402387b50156 0x243894019809a 0x1614402871a8013 0x344074871e805f) (w 0xe742c28a3d0136 0xbfc2098ca907b6 0x24017800d0e32 0x3a4068809a807b)) (q (w 0x16141ce83db147a 0x1d9c0ae8ac107f2 0x34017803d0eca 0x2456d80030012) (w 0x185c0b3402f8e26 0x2400689bd112e 0x4ca004c003005e 0x1c4017403d8342))) (q (q (w 0x2600180090eae 0x33a017c15116fd 0x25fc00b404382ae 0x1dfa022c15102ae) (w 0xbd43be404788fa 0x11e06080470042 0x1762027c05b0ea1 0x15e0268611013a)) (q (w 0x1c7c01080190f05 0xf1424086368033 0xc060841b0eee 0x11e0238495074e) (w 0x1c7a02dc9b90f05 0x16c023804f00ae 0x6600483bd0032 0xee00c803b0011)))) (q (q (q (w 0x1c44025804903d5 0xef401d83e100d6 0x1a023c0030012 0xfec3888abd00ce) (w 0x24f43c889ad0132 0x11c2d2841b172a 0x1e00480190076 0x6603f83ad0145)) (q (w 0x3420d879b0e31 0xee00480070182 0x15c42c380190ea5 0x6640281cf05da) (w 0x11405685870129 0x6600c87850e9e 0x11604f83ad00c9 0x3fc20d88a50039))) (q (q (w 0xdac336805f008a 0x264a00ec617001a 0x1e140b3874f0c1a 0xc0068019003a) (w 0x6601d8009000e 0x155a00ec0030e2d 0x32fc1b280510352 0x1164282807b056e)) (q (w 0x12c20d8b9519ee 0x185c02f80ff0b0e 0x3400e87110e32 0x1c01d80190e36) (w 0x9c34740078012 0x169420d8c090a76 0xe9c38f401989b2 0x14d403040278012))))))))) (q (q (q (q (q (q (w 0x9e0048007004e 0x3043d280a10de9 0x14d42df85d70c3a 0xee0048007004e) (w 0x2401d80190039 0x1c6200cc027000e 0x9c00c800d127e 0x1c5400380090836)) (q (w 0x2602c80b4800f 0xaa00cc01f000d 0x24a4435809b0de2 0xf641ce84330492) (w 0x6600c871a804f 0x112c015c0370e3d 0x2ca01dc3bd006f 0xee225803b049e))) (q (q (w 0x1d2a022c027000d 0x112c3bb8005006a 0xd1402a40058006 0x1c22588070bbe) (w 0x382023c0190a0e 0xc04181898b0162 0x1bc162404f8a8a 0x8fc084804f03b2)) (q (w 0x1b2432d80470516 0x34b43a086770c52 0x23bc502890b08d6 0x642838007000a) (w 0x11c0458752808f 0x9c3bf4047800e 0x11c01ac0df006a 0xf640c74047800e)))) (q (q (q (w 0x1d4c309804d01be 0x1c023804d8006 0x25c0248a52808f 0x23fc00c404f8096) (w 0x4dc0ac814d00ab 0x37c0028047009e 0x27340264047800e 0x1c0028019008e)) (q (w 0x11c01a8006808f 0x1e5a01ac007009a 0x164c0258055026e 0x1c00280df006a) (w 0x24ac0538008800b 0x12c002800b0efe 0x1600380df006a 0x141c00e84d90a81))) (q (q (w 0x1c62002c0050032 0x163898005008a 0x141de8037000d 0x1f419284828013) (w 0x3024003844b0d82 0x2426c85a51a56 0x3041c888d50032 0x2400c84d91892)) (q (w 0x2e00e8711000a 0x3c02c80c9005d 0x12414e8043002e 0xbe005800f8096) (w 0x1dc014803d0c41 0x1dc2014c0030096 0xa402c892b02c6 0x2c02580070212))))) (q (q (q (q (w 0x640178009000a 0x343c23f40298006 0x2d4086816111e6 0x12c38c80510b22) (w 0x5a400585410a0a 0xa429d826f09b2 0x2600c8009005e 0x112c059854f072d)) (q (w 0x1c72005c009000e 0x99400c40098012 0x3438c800b000a 0x6400381f90012) (w 0x2c42002c0090016 0x6429a83df02ce 0x1c004800d000a 0x400b40058006))) (q (q (w 0x2e00780048003 0x1c30c81670b35 0x161c00680190a6a 0xc00580050012) (w 0x2e8c1a183c8800b 0x30426084070826 0x2663d8424800f 0x1c0a005c0050e41)) (q (w 0x181400387950142 0x1c4406087a50e36 0x1e00580250e26 0xa941ee8041058d) (w 0x3e00581ff0c0a 0x3fc08280c1007d 0x1e0c039800f0ebe 0x1e00580070ea2)))) (q (q (q (w 0x3e16a83c11365 0xe200bc0050065 0xd2c0f280810d0a 0x14fc0db825f06c2) (w 0x13643d28833001e 0x1c7c38880c10e2e 0x1c1bb80170042 0x1d9a003c71d0006)) (q (w 0x7c3a482fb0f2a 0x2c67880250e26 0x1ca007c0070e36 0x2c00787830f76) (w 0xec008400f800e 0xb5409f80868023 0x14fa00bcae900c6 0x6c37e837b0236))) (q (q (w 0x94011875709b2 0x20200cc003000a 0x25b400b825f03be 0x136438a801b0dea) (w 0xb344be85b8802f 0x10e415280bb03aa 0x1c4406080168053 0x940158019003a)) (q (w 0x5e00780070016 0x1dac30387bb0051 0x1c043be85890016 0x1dac00d89a10ebe) (w 0x2c003800f002e 0x16340448000800f 0xa7a000c00b000e 0x1da45c989390142)))))) (q (q (q (q (q (w 0x1804418800d0ef6 0x1bd2003c0010016 0x430080a11a6a 0x2e4c38982e706ee) (w 0x400687190002 0x28437f400f8016 0x1d5c173860115de 0x400687671726)) (q (w 0x1e003800f0016 0x40038aeb0015 0x400180708003 0x1b40798072800f) (w 0x15d431e400f80ba 0x2a42c48c2d0fba 0xa943918c190e32 0x16541f087110c0a))) (q (q (w 0x1c4c0008021004a 0x1bdc3a64017804a 0x3d415181371746 0x16429189a30826) (w 0x2064152854d058e 0x342c085fd00e6 0x1e00b80070e3a 0x1d9c1ed87230e25)) (q (w 0x1d243b582fb005a 0x140058017000e 0x1c6c005800f0002 0x1dd2003c71b003e) (w 0x3e00280030046 0xc002807100a5 0x6643180178002 0x26c05a88370061)))) (q (q (q (w 0x1402587210112 0x7e003801b803a 0x400380130e95 0x199440d40138006) (w 0x2124173801309b2 0x24c03380d306ee 0x4e0028001000e 0x26521800906c1)) (q (w 0x136433280c1179e 0x6400987650e92 0x5c03380070126 0x1c740018001000a) (w 0x1c7400380190036 0x112c43180148027 0x83200bc0050026 0x142c08882e107e6))) (q (q (w 0x1e040a089d713ee 0x1d8c1ec8433004e 0x140078013000e 0x23c3c540198002) (w 0x78c1b282cb0dfa 0x1414550853f03b2 0x9430380bb054a 0x46426c81090032)) (q (w 0x5c0098007001e 0x3062007c0050002 0x199438880c10012 0x4c225801d09b2) (w 0x5c003809300ce 0x260008005001e 0x52007c44b0021 0x4c004844b003e))))) (q (w 0x7c0074005800a 0x140098009077a 0x59c5cb40058e3a 0x1400680070a6a) (w 0x580010006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h28 h36 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1228 96),(R (R Z2354 u14 14) u42 42),(R u96 Z3297 96)⟩,⟨(R u79 Z343 79),(R u96 Z1537 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3548⟩,⟨(R u12 Z795 12),(R u36 Z1819 36),(R Z2802 u117 117),Z3910⟩,⟨(R Z1040 u92 92),Z2046,(R u121 Z3026 121),Z4153⟩⟩,⟨⟨(R u65 Z62 65),Z1294,Z2399,Z3318⟩,⟨(R u65 Z440 65),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3641⟩,⟨(R Z908 u17 17),(R u37 Z1907 37),Z2840,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3104 u92 92) u122 122),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2425,Z3417⟩,⟨(R u12 Z522 12),(R u96 Z1647 96),Z2680,Z3742⟩,⟨Z945,(R u37 Z1960 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4047⟩,⟨(R u21 Z1144 21),Z2188,Z3166,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z158 12),(R Z1470 u157 157),Z2484,Z3495⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1765,Z2768,Z3818⟩,⟨Z982,(R u101 Z2000 101),(R u57 Z2925 57),Z4131⟩,⟨Z1195,(R (R Z2274 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),(R u106 Z2366 106),Z3301⟩,⟨Z373,(R Z1551 u78 78),Z2586,Z3601⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2812,Z3916⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2053,(R u121 Z3036 121),Z4165⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3323⟩,⟨Z459,Z1592,Z2630,Z3649⟩,⟨Z924,(R u37 Z1913 37),Z2850,Z4025⟩,⟨(R u85 Z1109 85),(R u106 Z2152 106),(R u57 Z3112 57),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1381,Z2429,Z3428⟩,⟨(R u79 Z550 79),(R u96 (R Z1655 u92 92) 96),Z2688,Z3755⟩,⟨Z956,(R u37 Z1971 37),Z2886,Z4056⟩,⟨(R u85 Z1158 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1158 85)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),Z2488,Z3501⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1774 36),(R Z2777 u53 53),Z3823⟩,⟨Z990,(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩,⟨(R u96 Z1213 96),(R u37 Z2284 37),Z3258,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1265 121),(R Z2379 u78 78),(R u96 Z3305 96)⟩,⟨Z404,(R (R Z1574 u15 15) u32 32),(R Z2592 u122 122),Z3608⟩,⟨Z896,(R u37 Z1875 37),Z2823,(R (R Z3945 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2063 u100 100),(R u121 Z3040 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1337 u92 92) u122 122),Z2414,Z3328⟩,⟨(R u106 Z495 106),(R u79 Z1598 79),Z2643,Z3665⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),(R Z2856 u117 117),Z4031⟩,⟨Z1129,(R u106 Z2161 106),(R u121 Z3132 121),Z1129⟩⟩,⟨⟨Z141,(R Z1391 u92 92),Z2444,Z3469⟩,⟨(R u79 Z556 79),Z1712,(R Z2697 u100 100),Z3769⟩,⟨Z967,(R u101 Z1985 101),Z2902,Z4062⟩,⟨(R u85 Z1168 85),Z2219,(R Z3207 u122 122),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1507,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3519⟩,⟨(R u79 Z756 79),(R Z1791 u33 33),Z2792,Z3866⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R u121 Z2938 121),Z4141⟩,⟨(R u96 Z1217 96),(R u37 Z2291 37),Z3262,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),Z2387,(R u96 Z3309 96)⟩,⟨(R u1 Z415 1),(R u96 Z1583 96),Z2607,Z3613⟩,⟨Z901,(R u101 Z1891 101),(R Z2832 u53 53),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1080 21),(R u57 Z2083 57),(R Z3099 u122 122),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,(R u79 Z2418 79),Z3384⟩,⟨(R u12 Z515 12),(R u96 Z1640 96),Z2674,Z3697⟩,⟨Z941,(R u101 Z1939 101),Z2863,Z4041⟩,⟨(R u21 Z1140 21),(R (R u106 Z2168 106) u122 122),(R u121 Z3144 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1452 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3475⟩,⟨(R u12 Z567 12),(R u106 Z1755 106),Z2764,Z3813⟩,⟨Z971,(R u101 Z1995 101),Z2910,Z4125⟩,⟨Z1182,(R u106 Z2250 106),Z3226,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1526 u14 14) u32 32),Z2551,Z3525⟩,⟨(R u79 Z774 79),Z1811,Z2796,Z3901⟩,⟨(R Z1036 u92 92),(R u36 Z2029 36),(R u121 Z2942 121),Z4147⟩,⟨(R u96 Z1222 96),Z2329,Z3293,(R u96 Z1222 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1231,(R u106 Z2356 106),Z3298⟩,⟨Z345,(R u96 Z1539 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3550⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1825 36),(R Z2803 u117 117),Z3911⟩,⟨(R Z1041 u92 92),Z2047,(R u121 Z3027 121),Z4162⟩⟩,⟨⟨(R u65 Z64 65),Z1296,(R Z2404 u15 15),Z3319⟩,⟨(R u65 Z443 65),(R u96 Z1588 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3642⟩,⟨Z920,(R u37 Z1908 37),Z2841,Z4017⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3105,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3422⟩,⟨Z528,(R u96 Z1648 96),Z2682,Z3746⟩,⟨Z946,(R u37 Z1961 37),(R (R Z2882 u52 52) u184 184),Z4048⟩,⟨(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u85 Z1475 85),Z2485,Z3496⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u36 Z1770 36),Z2770,Z3820⟩,⟨(R Z983 u81 81),Z2009,(R u57 Z2926 57),Z4132⟩,⟨Z1201,Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R u106 Z2367 106),Z3302⟩,⟨(R Z375 u136 136),Z1553,(R Z2588 u122 122),Z3602⟩,⟨(R u96 Z823 96),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2813,Z3917⟩,⟨(R u85 Z1060 85),(R Z2058 u100 100),(R u121 Z3037 121),Z4166⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3325⟩,⟨(R u12 Z462 12),(R u79 Z1595 79),Z2639,Z3651⟩,⟨Z925,(R u37 Z1914 37),Z2851,Z4026⟩,⟨(R u85 Z1110 85),(R u106 Z2154 106),(R u57 Z3117 57),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1388 u92 92),Z2435,Z3443⟩,⟨(R u79 Z551 79),(R u96 Z1656 96),Z2691,Z3756⟩,⟨(R Z957 u17 17),(R u37 Z1972 37),Z2889,Z4057⟩,⟨(R u85 Z1159 85),Z2205,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1159 85)⟩⟩,⟨⟨Z179,(R u85 Z1493 85),(R u57 Z2490 57),Z3505⟩,⟨(R u79 Z656 79),(R u36 Z1775 36),(R Z2778 u53 53),Z3824⟩,⟨Z992,Z2019,(R u121 Z2935 121),Z4138⟩,⟨Z1214,(R u37 Z2285 37),Z3259,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),Z2382,(R u96 Z3306 96)⟩,⟨Z405,(R (R Z1577 u15 15) u32 32),(R Z2593 u122 122),Z3610⟩,⟨Z897,(R u37 Z1879 37),Z2824,(R (R Z3951 u14 14) u78 78)⟩,⟨Z1076,Z2064,(R u121 Z3041 121),Z1076⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1338 u92 92) u122 122),(R u79 Z2415 79),Z3372⟩,⟨(R u106 Z505 106),(R u79 Z1599 79),Z2644,Z3666⟩,⟨(R Z932 u81 81),(R u101 Z1935 101),(R Z2858 u117 117),Z4032⟩,⟨(R u21 Z1130 21),(R (R u106 Z2164 106) u122 122),(R u121 Z3137 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z148 36),(R Z1392 u92 92),Z2450,Z3470⟩,⟨(R u79 Z557 79),(R u36 Z1724 36),(R Z2698 u100 100),Z3773⟩,⟨Z968,(R u101 Z1986 101),Z2906,Z4063⟩,⟨(R u85 Z1170 85),Z2220,(R Z3209 u122 122),(R u85 Z1170 85)⟩⟩,⟨⟨Z285,Z1518,Z2541,Z3521⟩,⟨(R u79 Z757 79),Z1808,Z2793,Z3868⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2024 36),(R u121 Z2939 121),Z4144⟩,⟨(R u96 Z1219 96),(R Z2299 u173 173),Z3263,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1280 121),Z2388,(R u96 Z3310 96)⟩,⟨(R u1 Z421 1),(R u96 Z1584 96),Z2610,Z3632⟩,⟨Z903,(R u101 Z1895 101),Z2837,(R (R Z3957 u14 14) u78 78)⟩,⟨(R u21 Z1081 21),(R (R Z2086 u33 33) u42 42),(R (R Z3100 u92 92) u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1353,Z2420,Z3412⟩,⟨(R u12 Z516 12),(R u96 Z1641 96),Z2675,Z3701⟩,⟨Z942,(R u101 Z1940 101),Z2869,Z4042⟩,⟨(R u21 Z1141 21),(R (R u106 Z2169 106) u122 122),(R u121 Z3150 121),(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1455 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u12 Z570 12),(R u106 Z1756 106),Z2765,Z3814⟩,⟨Z972,(R u101 Z1996 101),Z2911,Z4126⟩,⟨Z1188,(R u106 Z2252 106),Z3231,Z1188⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1527 96),Z2560,Z3545⟩,⟨(R u79 Z775 79),(R (R Z1813 u97 97) u100 100),Z2797,Z3902⟩,⟨(R Z1037 u92 92),(R u36 Z2030 36),(R u121 Z2943 121),Z4150⟩,⟨(R u96 Z1223 96),Z2332,(R u96 Z3294 96),(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1235,Z2358,(R u96 Z3299 96)⟩,⟨(R u79 Z346 79),(R u96 Z1541 96),Z2579,Z3551⟩,⟨(R u96 (R u79 Z811 79) 96),(R u36 Z1831 36),Z2806,Z3914⟩,⟨(R u21 Z1046 21),Z2051,(R u121 Z3028 121),Z4163⟩⟩,⟨⟨(R u65 Z65 65),Z1305,(R Z2406 u15 15),Z3321⟩,⟨(R u65 Z446 65),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3644⟩,⟨Z922,(R u37 Z1910 37),Z2842,Z4018⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R u57 Z3106 57),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3425⟩,⟨Z532,(R u96 (R Z1653 u92 92) 96),Z2684,Z3747⟩,⟨Z953,(R u37 Z1969 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4049⟩,⟨(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1482 85),Z2486,Z3498⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1771 36),Z2771,Z3821⟩,⟨(R Z988 u81 81),Z2011,(R u57 Z2927 57),Z4133⟩,⟨(R Z1203 u32 32),(R u37 Z2278 37),Z3246,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),Z2369,(R u96 Z3303 96)⟩,⟨Z400,Z1566,(R Z2589 u122 122),Z3603⟩,⟨Z883,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2814,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R Z2060 u100 100),(R u121 Z3038 121),Z4167⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3326⟩,⟨(R u12 Z473 12),(R u79 Z1596 79),Z2641,Z3661⟩,⟨Z927,(R u101 Z1932 101),Z2852,Z4027⟩,⟨(R u85 Z1111 85),(R u106 Z2156 106),(R u57 Z3118 57),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1389 u92 92),Z2437,Z3445⟩,⟨Z554,(R u96 (R Z1657 u92 92) 96),(R Z2694 u100 100),Z3765⟩,⟨(R Z959 u17 17),(R u37 Z1974 37),Z2892,Z4058⟩,⟨(R u85 Z1166 85),Z2217,(R Z3205 u122 122),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1496,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3506⟩,⟨(R (R Z669 u69 69) u78 78),Z1782,Z2790,Z3825⟩,⟨Z995,Z2020,(R u121 Z2936 121),Z4139⟩,⟨Z1215,(R u37 Z2287 37),Z3260,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1271 121),Z2383,Z3307⟩,⟨(R u1 Z408 1),(R u96 Z1580 96),Z2594,Z3611⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2829 u53 53),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3052,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1339 u122 122),Z2416,Z3373⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1634 96),Z2645,Z3668⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2859,Z4033⟩,⟨(R u21 Z1131 21),(R (R u106 Z2166 106) u122 122),(R u121 Z3138 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1393,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3471⟩,⟨Z558,(R u36 Z1728 36),(R Z2699 u100 100),Z3810⟩,⟨Z969,(R u101 Z1987 101),Z2907,Z4064⟩,⟨(R u85 Z1171 85),Z2221,(R Z3210 u122 122),(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1521 u14 14) u32 32),Z2547,Z3522⟩,⟨(R u79 Z759 79),Z1809,Z2794,(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,(R u121 Z2940 121),Z4145⟩,⟨Z1220,(R u101 Z2304 101),Z3291,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1282 u81 81),Z2390,Z3311⟩,⟨(R Z429 u137 137),(R u96 (R u79 Z1585 79) 96),Z2613,Z3635⟩,⟨(R Z904 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838,(R (R Z3958 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2093 106) 121),(R (R Z3101 u92 92) u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1355,(R u79 Z2421 79),Z3413⟩,⟨(R u12 Z520 12),(R u96 Z1642 96),Z2677,Z3703⟩,⟨Z943,Z1958,Z2875,Z4043⟩,⟨(R u21 Z1142 21),Z2170,(R Z3155 u117 117),(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1456 21),Z2482,Z3489⟩,⟨(R u12 Z576 12),(R u106 Z1758 106),Z2766,Z3816⟩,⟨Z980,(R u101 Z1997 101),(R u57 Z2923 57),Z4129⟩,⟨Z1189,Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1189⟩⟩,⟨⟨(R u79 Z335 79),(R u96 Z1530 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3546⟩,⟨(R u79 Z776 79),(R (R Z1814 u97 97) u100 100),Z2798,Z3908⟩,⟨Z1038,Z2031,(R u121 Z2944 121),Z4151⟩,⟨(R u96 Z1225 96),Z2343,Z3295,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1239 57),(R u106 Z2361 106),(R u96 Z3300 96)⟩,⟨Z370,Z1544,Z2580,Z3598⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2811,Z3915⟩,⟨(R u21 Z1050 21),Z2052,(R u121 Z3029 121),Z4164⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3322⟩,⟨Z455,(R u79 Z1591 79),Z2626,Z3645⟩,⟨Z923,(R u37 Z1911 37),Z2849,Z4024⟩,⟨(R u85 Z1107 85),(R u106 Z2150 106),(R u57 Z3111 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3427⟩,⟨(R Z538 u15 15),(R u96 (R Z1654 u92 92) 96),Z2686,Z3752⟩,⟨Z954,(R u37 Z1970 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4055⟩,⟨(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1488 85),Z2487,Z3500⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1773 36),(R Z2776 u53 53),Z3822⟩,⟨Z989,(R u36 Z2016 36),(R u57 Z2928 57),Z4134⟩,⟨(R Z1206 u32 32),(R u37 Z2281 37),Z3252,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1251 57),(R u106 Z2372 106),Z3304⟩,⟨Z403,Z1571,(R Z2591 u122 122),Z3604⟩,⟨Z894,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2815,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),(R Z2062 u100 100),(R u121 Z3039 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R (R Z1336 u92 92) u122 122),Z2413,Z3327⟩,⟨(R (R Z484 u14 14) u42 42),Z1597,Z2642,Z3663⟩,⟨Z929,(R u101 Z1933 101),(R Z2855 u117 117),Z4030⟩,⟨(R u85 Z1112 85),(R u106 Z2158 106),(R u57 Z3124 57),(R u85 Z1112 85)⟩⟩,⟨⟨Z139,(R Z1390 u92 92),Z2439,Z3449⟩,⟨(R u79 Z555 79),(R u96 (R Z1658 u92 92) 96),(R Z2696 u100 100),Z3767⟩,⟨(R Z962 u17 17),(R Z1983 u167 167),Z2896,Z4061⟩,⟨(R u85 Z1167 85),Z2218,(R Z3206 u122 122),(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1500,(R u121 Z2516 121),Z3517⟩,⟨(R u79 Z751 79),Z1785,Z2791,Z3854⟩,⟨Z1001,(R u36 Z2022 36),(R u121 Z2937 121),Z4140⟩,⟨(R u96 Z1216 96),(R u37 Z2290 37),Z3261,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1274 121),Z2385,(R u96 Z3308 96)⟩,⟨(R u1 Z411 1),(R u96 (R u79 Z1582 79) 96),Z2606,Z3612⟩,⟨Z899,(R u101 Z1889 101),(R Z2830 u53 53),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3095,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u92 92) u122 122),(R u79 Z2417 79),Z3376⟩,⟨Z512,(R u96 Z1635 96),Z2646,Z3670⟩,⟨Z936,(R u101 Z1937 101),Z2862,Z4034⟩,⟨(R u21 Z1133 21),(R (R u106 Z2167 106) u122 122),(R u121 Z3143 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3473⟩,⟨(R u12 Z566 12),(R (R Z1737 u33 33) u42 42),Z2753,Z3811⟩,⟨Z970,(R u101 Z1988 101),Z2909,Z4124⟩,⟨Z1180,Z2222,Z3211,Z1180⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1524 u14 14) u32 32),Z2548,Z3524⟩,⟨(R u79 Z771 79),Z1810,Z2795,Z3900⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2028 36),(R u121 Z2941 121),Z4146⟩,⟨Z1221,(R u101 Z2317 101),Z3292,Z1221⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1288,Z2394,Z3317⟩,⟨(R u65 Z434 65),(R u96 Z1586 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3639⟩,⟨(R Z906 u17 17),(R u37 Z1906 37),Z2839,(R (R Z3959 u14 14) u78 78)⟩,⟨(R u21 Z1085 21),(R u121 (R u106 Z2096 106) 121),(R (R Z3102 u92 92) u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1358,(R u79 Z2424 79),Z3415⟩,⟨(R u12 Z521 12),(R u96 Z1646 96),Z2678,Z3706⟩,⟨Z944,(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4046⟩,⟨(R u21 Z1143 21),Z2181,Z3158,(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u21 Z1458 21),Z2483,Z3491⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1761 u97 97) u100 100),Z2767,Z3817⟩,⟨Z981,(R u101 Z1998 101),(R u57 Z2924 57),Z4130⟩,⟨Z1192,(R u106 Z2261 106),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1192⟩⟩,⟨⟨Z336,Z1533,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3547⟩,⟨Z777,(R (R Z1815 u97 97) u100 100),Z2799,Z3909⟩,⟨(R Z1039 u92 92),Z2045,(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨(R u96 Z1226 96),(R (R Z2351 u14 14) u42 42),Z3296,(R u96 Z1226 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
