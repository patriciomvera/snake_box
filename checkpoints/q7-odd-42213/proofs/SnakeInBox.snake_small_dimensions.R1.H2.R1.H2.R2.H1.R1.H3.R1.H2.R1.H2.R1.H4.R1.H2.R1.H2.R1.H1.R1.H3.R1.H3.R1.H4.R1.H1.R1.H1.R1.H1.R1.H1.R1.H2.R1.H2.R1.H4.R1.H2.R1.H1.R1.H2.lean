import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2737106 : Store4 := (node (node (node (node (node (lf 57349) (lf 10994736881380318609442) (lf 51682885550102) (lf 98965710602256)) (node (lf 11342520453) (lf 3557187603) (lf 16712016101) (lf 11275165736)) (node (lf 18143619768341) (lf 4094124085) (lf 16712130791) (lf 17046683744)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 3211543) (lf 99517413531813))) (node (node (lf 1597587) (lf 12685025453) (lf 69825364418639) (lf 92369177608216)) (node (lf 97316510998665) (lf 32988905898004) (lf 62129722662989) (lf 136351522422836)) (node (lf 12550627475) (lf 69823216705591) (lf 136905708339384) (lf 16643981419)) (node (lf 56628540153895) (lf 5436448837) (lf 3326251) (lf 56628540153895))) (node (node (lf 1543577607) (lf 7449600047) (lf 15504023779) (lf 11275624488)) (node (lf 1243006692703223812) (lf 9076653869361651925158) (lf 110620845065368920025317422) (lf 14362894422)) (node (lf 999903581619568782) (lf 4161241120) (lf 2089087) (lf 999903581619568782)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 3227975) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 3288703017) (lf 60480052314150) (lf 1925283)) (node (lf 118207768879251) (lf 1116994424628740264) (lf 811091) (lf 14362083414)) (node (lf 811043) (lf 1613957) (lf 3162371) (lf 811043)) (node (lf 101716705222821) (lf 14027448465) (lf 3228003) (lf 101716705222821)))) (node (node (node (lf 155655) (lf 1532079) (lf 1108007568553951382) (lf 117657408552976)) (node (lf 11342651529) (lf 92484965266054652776169490) (lf 1117020816129425576) (lf 11275305000)) (node (lf 13745371906056) (lf 8389107765) (lf 17114783959) (lf 15301738596)) (node (lf 125905424130181) (lf 114362498449544) (lf 3227941) (lf 125905424130181))) (node (node (lf 2483101701) (lf 11611185293) (lf 14967038159) (lf 13087473688)) (node (lf 7674638256168252850316) (lf 101167217918116) (lf 68726792429645) (lf 13087719478)) (node (lf 10805764239) (lf 140200551866551) (lf 8389615707) (lf 17046683755)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 3178813) (lf 88859811084653856798556166))) (node (node (lf 4764917767) (lf 11879702671) (lf 55531914428452) (lf 12215148598)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 140203773452463) (lf 15302418532)) (node (lf 53328528744465) (lf 1597507) (lf 69827176415294) (lf 53328528744465)) (node (lf 26940786663433) (lf 16040845519) (lf 3195211) (lf 26940786663433))) (node (node (lf 22541666230281) (lf 7583703081) (lf 9076870068535266394310) (lf 1015843)) (node (lf 100615582834823) (lf 4228358203) (lf 2056439) (lf 15772336214)) (node (lf 1859747) (lf 56630687948871) (lf 3252619) (lf 1859747)) (node (lf 101716705222793) (lf 1761491) (lf 3285391) (lf 101716705222793)))) (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 8255168603) (lf 9664552976)) (node (lf 94567664820356) (lf 12550856883) (lf 876643) (lf 13087703092)) (node (lf 828750302635278472) (lf 12685107381) (lf 16577650871) (lf 15435915366)) (node (lf 125906229436549) (lf 127557309071496) (lf 3227943) (lf 125906229436549))) (node (node (lf 4630814725) (lf 1433647) (lf 53332689952801) (lf 126454038577176)) (node (lf 1543675923) (lf 34638307581975) (lf 1957999) (lf 126456051843126)) (node (lf 12819062935) (lf 17114325175) (lf 114248139091603012690067514) (lf 17046683760)) (node (lf 100616656707719) (lf 6375989319) (lf 3350935) (lf 100616656707719))) (node (node (lf 11208302727) (lf 16040452263) (lf 1044961022799544484) (lf 1597603)) (node (lf 47832447000599) (lf 101717107875993) (lf 62129856946225) (lf 1925315)) (node (lf 1319065) (lf 811075) (lf 9445881521099734106302) (lf 1319065)) (node (lf 26391030841352) (lf 1712209) (lf 3178833) (lf 26391030841352))) (node (node (lf 9731907719) (lf 97318524493969) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 14429642899) (lf 8254906427) (lf 2056419) (lf 139652339056726)) (node (lf 29139809902597) (lf 14430101703) (lf 3178761) (lf 29139809902597)) (node (lf 8560118009301034123400) (lf 1720516) (lf 3187075) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 53332690001999) (lf 9664692240)) (node (lf 13892706439) (lf 33538661720085) (lf 1925347) (lf 126455917625396)) (node (lf 828750302635278472) (lf 8523341883) (lf 136905775456441) (lf 15436054630)) (node (lf 1368103) (lf 876623) (lf 3195179) (lf 1368103))) (node (node (lf 11074117765) (lf 4228243495) (lf 6510215200) (lf 136349643374616)) (node (lf 14161207443) (lf 34088551759894) (lf 69826572574799) (lf 136351656640566)) (node (lf 14966841487) (lf 4228259873) (lf 8389607532) (lf 14966841487)) (node (lf 127005875364007) (lf 7449731087) (lf 3293509) (lf 127005875364007))) (node (node (lf 11208417415) (lf 1450033) (lf 61029808136231) (lf 1335392)) (node (lf 10256777027746147745798) (lf 136901614280873) (lf 62129655382064) (lf 1015875)) (node (lf 1335331) (lf 1859779) (lf 9408965512754617893054) (lf 1335331)) (node (lf 101716705222823) (lf 53331750395921) (lf 3293521) (lf 101716705222823))) (node (node (lf 84122371432581) (lf 97318457409680) (lf 128108608659625) (lf 117659019165736)) (node (lf 14429905047) (lf 12550824091) (lf 1859763) (lf 1925216)) (node (lf 55528894275589) (lf 14430036103) (lf 3178773) (lf 55528894275589)) (node (lf 385059) (lf 52232641372183) (lf 83572547584016) (lf 385059))))) (node (node (node (node (lf 155653) (lf 1433773) (lf 122609976533143) (lf 100065222246416)) (node (lf 92919001391241) (lf 3959873587) (lf 136904835899561) (lf 15771959336)) (node (lf 13745439023113) (lf 8389107771) (lf 16712130775) (lf 126459138850916)) (node (lf 95119098552453) (lf 15637995717) (lf 3227927) (lf 95119098552453))) (node (node (lf 873787397950718084) (lf 11879686285) (lf 12913153249393756520526) (lf 98966247473176)) (node (lf 6493974569610265067656) (lf 101716973740197) (lf 62129722662957) (lf 12080611380)) (node (lf 1269901) (lf 69823216672815) (lf 140754200363192) (lf 16644923512)) (node (lf 56628540203047) (lf 7315529805) (lf 3211569) (lf 56628540203047))) (node (node (lf 2617319431) (lf 4058562945784431820814) (lf 1876069) (lf 12080021539)) (node (lf 1243022086067363858) (lf 9076653869361651925142) (lf 110621361578709332567638062) (lf 786499)) (node (lf 999903581619536014) (lf 34088887386144) (lf 69827243532351) (lf 999903581619536014)) (node (lf 1384489) (lf 14966972615) (lf 3293511) (lf 1384489))) (node (node (lf 13745036271623) (lf 3288702993) (lf 128108608413863) (lf 917539)) (node (lf 10268893319) (lf 1116994424628740248) (lf 811059) (lf 125358687682646)) (node (lf 1351843) (lf 15369543813) (lf 3187075) (lf 1351843)) (node (lf 97318121808009) (lf 1728595) (lf 3342701) (lf 97318121808009)))) (node (node (node (lf 286727) (lf 1925295) (lf 1108003719927611542) (lf 9664462864)) (node (lf 9731940485) (lf 12282405043) (lf 1925227) (lf 139649252048936)) (node (lf 17593863946248) (lf 8389107757) (lf 17114783927) (lf 136354743648356)) (node (lf 99517413499013) (lf 1044949476048404616) (lf 3309861) (lf 99517413499013))) (node (node (lf 4630585349) (lf 15906218149) (lf 17114587351) (lf 117657945423896)) (node (lf 7674638256168252850312) (lf 103366241173668) (lf 68726792429613) (lf 117659958689846)) (node (lf 12819112087) (lf 17114325179) (lf 8389615675) (lf 17047576702)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 3277117) (lf 88859811120685952352403462))) (node (node (lf 4765048839) (lf 16040468655) (lf 59380406452260) (lf 548899)) (node (lf 47830433718291) (lf 101717107974313) (lf 140203773255855) (lf 15435874371)) (node (lf 6509830169) (lf 565315) (lf 69826371108926) (lf 6509830169)) (node (lf 26940786647049) (lf 14966972559) (lf 3244363) (lf 26940786647049))) (node (node (lf 9739988966106397196292) (lf 62125695639569) (lf 9076870068535266394278) (lf 1335420)) (node (lf 118207768879239) (lf 4094124083) (lf 2023651) (lf 14362214486)) (node (lf 1351717) (lf 56630687883271) (lf 3293443) (lf 1351717)) (node (lf 128105521225897) (lf 1728659) (lf 3309935) (lf 128105521225897)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 1826911) (lf 15771762704)) (node (lf 9731956871) (lf 12282388627) (lf 1007723) (lf 117659824472116)) (node (lf 87971199107208) (lf 12685058221) (lf 2039929) (lf 15772467302)) (node (lf 6641602578041397330052) (lf 745549) (lf 3309863) (lf 6641602578041397330052))) (node (node (lf 2508919334607006007301) (lf 3288719399) (lf 6510329936) (lf 10201423896)) (node (lf 3422724115) (lf 34088551858214) (lf 69826572574823) (lf 12214689846)) (node (lf 14966841499) (lf 17114325167) (lf 17114816699) (lf 16644014200)) (node (lf 127005875314855) (lf 7449731143) (lf 3178821) (lf 127005875314855))) (node (node (lf 13355786375) (lf 16040583343) (lf 1062975421309026468) (lf 14362001443)) (node (lf 47832446984211) (lf 136901614297257) (lf 62129789829200) (lf 917571)) (node (lf 1319057) (lf 1614019) (lf 9445881521099733975230) (lf 1319057)) (node (lf 26391030824968) (lf 62128917192783) (lf 3211601) (lf 26391030824968))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 9076870067985174806694) (lf 100066832859176)) (node (lf 118209782145171) (lf 12819341499) (lf 2056403) (lf 15301640288)) (node (lf 55528894308389) (lf 15503843527) (lf 3227913) (lf 55528894308389)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3219847) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 69825498701911) (lf 139647641436176)) (node (lf 13892968591) (lf 32988906012708) (lf 2056427) (lf 12080472116)) (node (lf 101165808427144) (lf 4228309039) (lf 141303956185273) (lf 139653412798566)) (node (lf 30239724216359) (lf 12175328519692063703106) (lf 3244331) (lf 30239724216359))) (node (node (lf 13221798021) (lf 3154436111) (lf 1859683) (lf 10201563160)) (node (lf 945853788618670227) (lf 105015777091735) (lf 69826572574767) (lf 12214829110)) (node (lf 855771900466610318) (lf 4094042145) (lf 68727664902204) (lf 855771900466610318)) (node (lf 127005875298439) (lf 4058707078566841466894) (lf 3342661) (lf 127005875298439))) (node (node (lf 13355901063) (lf 3288719401) (lf 60480052543558) (lf 15301640227)) (node (lf 10256777044238822162438) (lf 136901614280857) (lf 1007715) (lf 1597564)) (node (lf 303139) (lf 1613893) (lf 2105598) (lf 303139)) (node (lf 97318121824393) (lf 62128917192721) (lf 3162463) (lf 97318121824393))) (node (node (lf 9731907717) (lf 1466419) (lf 16712016103) (lf 11275075624)) (node (lf 118209782145159) (lf 16845856923) (lf 1728691) (lf 917600)) (node (lf 88253503491431971867082756) (lf 15503777927) (lf 3227925) (lf 88253503491431971867082756)) (node (lf 483375) (lf 51682885648454) (lf 9663963152) (lf 483375))))) (node (node (node (node (lf 286725) (lf 1532077) (lf 1108007568553951430) (lf 9664225296)) (node (lf 10268844169) (lf 3691405331) (lf 15638241449) (lf 11275206696)) (node (lf 18143619751945) (lf 68723570860085) (lf 16712130743) (lf 15301697636)) (node (lf 99517145063557) (lf 15637995657) (lf 3326241) (lf 99517145063557))) (node (node (lf 1089541) (lf 15906250925) (lf 12913288357382577635406) (lf 100065759117336)) (node (lf 7674566190327676371080) (lf 846777897163571364) (lf 68727060930637) (lf 139650057355316)) (node (lf 1548443) (lf 11732696719070832541742) (lf 2056315) (lf 1015915)) (node (lf 56628540137479) (lf 7315497029) (lf 3227955) (lf 56628540137479))) (node (node (lf 4764803079) (lf 11879702695) (lf 59380406698052) (lf 12080930868)) (node (lf 1243022085866012676) (lf 9076626847213796245654) (lf 110621361574202983892762670) (lf 1597536)) (node (lf 1318945) (lf 4161142816) (lf 69827176546398) (lf 1318945)) (node (lf 26940786663461) (lf 16040714439) (lf 3342663) (lf 26940786663461))) (node (node (lf 22541666164743) (lf 7583703085) (lf 127008828350631) (lf 1335408)) (node (lf 12282175639) (lf 1116994424628641944) (lf 679987) (lf 126458199326806)) (node (lf 1368227) (lf 15369543813) (lf 3195139) (lf 1368227)) (node (lf 128104984289445) (lf 6107619411) (lf 3211631) (lf 128104984289445)))) (node (node (node (lf 548871) (lf 1925307) (lf 1108007568553853078) (lf 125353990062096)) (node (lf 11611021453) (lf 12550840499) (lf 893035) (lf 100067638165556)) (node (lf 17593863929864) (lf 68723570810925) (lf 16577781975) (lf 15301836900)) (node (lf 125906229502117) (lf 127556637982856) (lf 3326245) (lf 125906229502117))) (node (node (lf 2483200005) (lf 15906349229) (lf 17114587343) (lf 10201333784)) (node (lf 7674638256168252833928) (lf 103366442524836) (lf 110016824868412175078228012) (lf 12214599734)) (node (lf 14966595735) (lf 12819292335) (lf 8523833435) (lf 16643981424)) (node (lf 100617059377319) (lf 6376005711) (lf 3211583) (lf 100617059377319))) (node (node (lf 9597689991) (lf 12819226791) (lf 1062977070778040516) (lf 1597475)) (node (lf 30238247673863) (lf 101717107974297) (lf 1076488969238724782) (lf 876611)) (node (lf 6509830161) (lf 581699) (lf 141304358887647) (lf 6509830161)) (node (lf 26391030841380) (lf 16040714383) (lf 3293515) (lf 26391030841380))) (node (node (lf 9740061023700435124228) (lf 7583703057) (lf 8781695141208057757862) (lf 17046683683)) (node (lf 118209782161559) (lf 8254890043) (lf 2023635) (lf 136353804124246)) (node (lf 29140078370853) (lf 12027664488512300269574) (lf 3326211) (lf 29140078370853)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 3342703) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 53332690034775) (lf 9664593936)) (node (lf 11745239183) (lf 12550824083) (lf 1941739) (lf 12080382004)) (node (lf 101165808427158) (lf 1564735) (lf 141303956300009) (lf 15435956326)) (node (lf 8412490009117514285188) (lf 876621) (lf 3326247) (lf 8412490009117514285188))) (node (node (lf 11074084997) (lf 4228259887) (lf 6510329888) (lf 15771828248)) (node (lf 5570207763) (lf 34088551858198) (lf 62129856897103) (lf 15772074038)) (node (lf 12819030159) (lf 1144019321196298414) (lf 139654822969530) (lf 139654620758136)) (node (lf 127004935774343) (lf 5302181903) (lf 3195205) (lf 127004935774343))) (node (node (lf 11208351879) (lf 16040452239) (lf 1062977070777794724) (lf 14362632278)) (node (lf 47832446984199) (lf 136901614297241) (lf 62129789829168) (lf 16643981379)) (node (lf 10805780625) (lf 1630403) (lf 9445881521099197104318) (lf 10805780625)) (node (lf 97318121824421) (lf 53331750412305) (lf 3244369) (lf 97318121824421))) (node (node (lf 10268778631) (lf 797232803100295312) (lf 136904835916005) (lf 11274838056)) (node (lf 12282159239) (lf 16845873339) (lf 2056371) (lf 15435874400)) (node (lf 55528088969221) (lf 13893165191) (lf 3293449) (lf 55528088969221)) (node (lf 385069) (lf 52232641470487) (lf 3277179) (lf 385069)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 69825498701903) (lf 10200834072)) (node (lf 927837190414786694) (lf 32988906012692) (lf 1941613) (lf 15772057652)) (node (lf 1269907) (lf 8523341879) (lf 140754200477928) (lf 917611)) (node (lf 56628003282983) (lf 1925327) (lf 3260715) (lf 56628003282983))) (node (node (lf 882795696314450053) (lf 7449468967) (lf 6913040483) (lf 139648178307096)) (node (lf 29138736029715) (lf 101717107859607) (lf 69826438291535) (lf 139650191573046)) (node (lf 999887088542466190) (lf 34088887386144) (lf 8389607484) (lf 999887088542466190)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 3162439) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 3288719377) (lf 60480052543526) (lf 15302156388)) (node (lf 10268893331) (lf 136901614182553) (lf 1007699) (lf 17046683715)) (node (lf 319523) (lf 1459208065340948484) (lf 17249059064) (lf 319523)) (node (lf 128104984289447) (lf 12396644407632502292496) (lf 3211615) (lf 128104984289447))) (node (node (lf 92919001325701) (lf 3691421747) (lf 136904835915945) (lf 125355600674856)) (node (lf 7896026202252887867526) (lf 9224227824150620029082) (lf 1126035161941164210) (lf 16643981408)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 3293461) (lf 88255274378863047984037892)) (node (lf 876591) (lf 51682885648406) (lf 10939924496) (lf 876591))))) (node (node (node (node (lf 548869) (lf 1925293) (lf 999917328870719638) (lf 13087408144)) (node (lf 11342585993) (lf 3959840787) (lf 16712016041) (lf 136350717116456)) (node (lf 17593863946260) (lf 4094074925) (lf 17114783975) (lf 15772450916)) (node (lf 125906229469349) (lf 15638077577) (lf 3178789) (lf 125906229469349))) (node (node (lf 1409359877) (lf 12684992677) (lf 140202699579599) (lf 10201096216)) (node (lf 7674638247921714299016) (lf 103366442524850) (lf 68727060930605) (lf 12214362166)) (node (lf 103364831690892) (lf 12819325111) (lf 8523849851) (lf 1925244)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 3309875) (lf 88858040197222780681601030))) (node (node (lf 2617434119) (lf 12819243183) (lf 59380406698020) (lf 12214255651)) (node (lf 1237015) (lf 9076653869361651826838) (lf 140203773452495) (lf 15301640259)) (node (lf 2214797329) (lf 4026925088) (lf 69827176546366) (lf 2214797329)) (node (lf 22542605918217) (lf 13893165199) (lf 3162443) (lf 22542605918217))) (node (node (lf 22541666164741) (lf 3288670225) (lf 135805189808295) (lf 16644333688)) (node (lf 14429659287) (lf 1116994424494424216) (lf 67076786634802) (lf 14362173526)) (node (lf 1466531) (lf 1630279) (lf 3227907) (lf 1466531)) (node (lf 101716168319113) (lf 5839151123) (lf 3244399) (lf 101716168319113)))) (node (node (node (lf 548883) (lf 1053944579064430754) (lf 9076798001593970114710) (lf 126453501706256)) (node (lf 11610988677) (lf 12148170899) (lf 909419) (lf 12080144436)) (node (lf 101715094462601) (lf 11658900734477227950124) (lf 16577781943) (lf 139653278580836)) (node (lf 125905692565637) (lf 127557309087880) (lf 3211559) (lf 125905692565637))) (node (node (lf 4630683653) (lf 15906218125) (lf 139652943757518) (lf 125354526933016)) (node (lf 1204243) (lf 1499191) (lf 15906717868) (lf 125356540198966)) (node (lf 10403111055) (lf 140200551833775) (lf 8523833403) (lf 1015920)) (node (lf 127005338443943) (lf 7449747535) (lf 3277119) (lf 127005338443943))) (node (node (lf 10134560903) (lf 11745419407) (lf 1062977070778040484) (lf 1335363)) (node (lf 47830433718279) (lf 136901614297269) (lf 1144045712696787118) (lf 1925187)) (node (lf 1297089471455625232) (lf 680003) (lf 9445881521099734106334) (lf 1297089471455625232)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 3342667) (lf 22542538801160))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 9076843046387410583718) (lf 17046986878)) (node (lf 12282159251) (lf 4228341811) (lf 2023603) (lf 14362312790)) (node (lf 55528357437477) (lf 12027736546106338197510) (lf 3350935) (lf 55528357437477)) (node (lf 8560118005452542083208) (lf 1728709) (lf 3252619) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 69825498701915) (lf 136349106503696)) (node (lf 13892722831) (lf 1482805) (lf 1958123) (lf 125356405981236)) (node (lf 101165338640520) (lf 4228341815) (lf 141303956299961) (lf 136354877866086)) (node (lf 8412526040113556504708) (lf 745551) (lf 3162411) (lf 8412526040113556504708))) (node (node (lf 13221568645) (lf 7449485359) (lf 53332622835744) (lf 10201464856)) (node (lf 10403111059) (lf 30239925518358) (lf 62129856897071) (lf 12214730806)) (node (lf 14966841495) (lf 4228358177) (lf 68727732019261) (lf 17046683772)) (node (lf 100617059360903) (lf 7449862223) (lf 3227973) (lf 100617059360903))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 1892455) (lf 786467)) (node (lf 10256632912558071889926) (lf 101716973658265) (lf 62129789599792) (lf 16644595832)) (node (lf 10805780625) (lf 1728707) (lf 9445881518900173848766) (lf 10805780625)) (node (lf 101716168335525) (lf 62128917192781) (lf 3260753) (lf 101716168335525))) (node (node (lf 11342520455) (lf 97318457409704) (lf 15638257893) (lf 13087604776)) (node (lf 14429642887) (lf 12819325083) (lf 1859795) (lf 876640)) (node (lf 55528894341157) (lf 15503909063) (lf 3326217) (lf 55528894341157)) (node (lf 483373) (lf 47834326425623) (lf 3342715) (lf 483373)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 69825364451415) (lf 10939990040)) (node (lf 1187857) (lf 29140413874196) (lf 68727060930661) (lf 12080513076)) (node (lf 1532059) (lf 8523341871) (lf 140754200477880) (lf 1925232)) (node (lf 30239321546759) (lf 15705161922) (lf 3309867) (lf 30239321546759))) (node (node (lf 1105927) (lf 4228243471) (lf 106993846205060452603936802) (lf 11274616867)) (node (lf 29138736029701) (lf 7010591510958326464662) (lf 69826438291503) (lf 14362001475)) (node (lf 999903581619568790) (lf 4161241136) (lf 8389492796) (lf 999903581619568790)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 3211591) (lf 8486285992611741450374))) (node (node (lf 7305658333200028598407) (lf 7583703087) (lf 56631426072614) (lf 15435874339)) (node (lf 100615582834835) (lf 833265998702641304) (lf 1007667) (lf 17047249022)) (node (lf 417827) (lf 1876165) (lf 2105592) (lf 417827)) (node (lf 101716168335497) (lf 12396716465226540220432) (lf 3318163) (lf 101716168335497))) (node (node (lf 10268778629) (lf 3959857203) (lf 15638257833) (lf 126455112319016)) (node (lf 1253401) (lf 1548349) (lf 17114800375) (lf 1015904)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 3326229) (lf 88255274414894044026257412)) (node (lf 876603) (lf 47834259308566) (lf 92368640737296) (lf 876603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1a298c4930a61 0xab215fc2bf09de 0xb0a163c18b0626 0x61415647398516) (w 0x1cf629385488e77 0xe2a39fc4dd0a91 0x109c202474188fe 0x13e423544278a12)) (q (w 0x12cc2a3474389de 0x13b4279854e8e8b 0x1d2626f82b48e8f 0xad23a5c4e507f9) (w 0x1424204474d84fa 0xa9a3a8c0e70e9f 0x49a0f3c2ab03ce 0x38c0114753823a))) (q (q (w 0x13b4206475581ba 0xd841f84407880e 0x14823abc4f3081b 0x10f422d475989fe) (w 0x17262f985c88eb7 0x1d7616b82db0d0d 0xb0a3afc331057d 0x18e23b0c50b0662)) (q (w 0x102a3b1c62f0902 0x13742a2476586ee 0x1a823b4c3fb0ecf 0x1a863ae867105ba) (w 0x6040c38707041d 0xde4203475d82c6 0x1db618e85488ed7 0x35a3b7c1510231)))) (q (q (q (w 0x54409d40d78b02 0x1dc627782a68b03 0x8ee11f823b0565 0xa7a11fc1510279) (w 0x1414290477384fa 0xd7c34b4775890e 0x167c2ef85cc8eef 0xb123bcc2010736)) (q (w 0xee43b4477b8362 0xde401143b5876a 0x8042b785a08773 0x1da628582c28b43) (w 0x11223bec73f07f5 0xc541a2477f89c6 0x1d4621587508f03 0x160a3c1c1510225))) (q (q (w 0xb4434645838bde 0xb3433947858ce2 0x83a3c2c78505ae 0x1b5c0114787843e) (w 0xde420546678cce 0x6cc28784708daf 0xca6194820e8f13 0x15221dcc3550771)) (q (w 0x13ec162478b8a5a 0x167c100478d89da 0x147e27f851e8b3f 0xff23c7c4b30a95) (w 0x1b043aa47918e7e 0x8a3aac0e70caa 0x1b7c35e80e901be 0x1e5624f853e8f27))))) (q (q (q (q (w 0xe7a3cbc27d0539 0x214089479986aa 0x1e7613483448f37 0x10223cfc36507e1) (w 0x149c29e47a187d2 0x188c16786248f47 0xb5416d868c8f4b 0x149429e47a58f4a)) (q (w 0x1ea618e83448f4f 0xa6a3d5c31d0565 0xf0c21747ad82e6 0xdcc3cc47af8286) (w 0x15e42f885968f63 0xd1a3d9c0c10402 0x1ede13687b5829a 0x14f23dcc35f08a1))) (q (q (w 0x18d43d847bb89be 0x1efe20d83fa8f7b 0x13041cd85c90bc9 0x1f060b581cc8bcb) (w 0x1eac3e1c4df0ed9 0xaca3e3c41b0f8b 0x17bc2b347c984fa 0x12ba3e5c0110b36)) (q (w 0x1f3622684510456 0x12bc112822b03e5 0x1f460b981cc8f9f 0xada3e9c3090a75) (w 0x127c26c47d58332 0x1f6613e829a8faf 0xaa23edc4db088d 0x9a426c47dd8516)))) (q (q (q (w 0x1f860b984488fbf 0x50c09e82f70669 0x15b62b7856c85ef 0x83a2b7c28f0175) (w 0xaa41538327044e 0xe423f1c28b0e72 0xc743e447e580f6 0x1abc24f86b68fcf)) (q (w 0x1fae18483408fd3 0x14cc10747ed8296 0x1fc618483468fdf 0x34420047f38296) (w 0x1fde13e82b68feb 0x14ea3fac41b0fe9 0x134429d47f9894e 0x1fee13487f089a3))) (q (q (w 0x10e23fec3db086d 0x159c00847ff87a2 0x47c09f45678ad2 0x2006034810a8ad3) (w 0x14e2401c5a10bd9 0x9641a24805874a 0x20260d7820e900f 0x1f723e5c7cb0401)) (q (w 0x166c100480b859e 0x203627182b28b37 0x1112407c3150ab1 0x172c1cd481189b6) (w 0xc4c188820e8b97 0x1c1c3ca871e9027 0x205e2098558902b 0xa9a40cc2690fa1)))))) (q (q (q (q (q (w 0xb3c39c4227844e 0x207626f85489037 0x15862b185610021 0x10022b1c0d107fd) (w 0x126c3f7481f818e 0x205e29288168fdf 0x1472410c0cd0215 0xc6440148238a02)) (q (w 0x15142a482410982 0x209605f810c9007 0xada413c5f10b0d 0xb3c290482981a2) (w 0xb64290482b837a 0xada416c4630a02 0x1002417c3ff09ca 0x34441748318836))) (q (q (w 0x20d61b284509067 0x20ac41bc20b0f61 0x1740b28501105a 0xcc42ac482b88c6) (w 0x180c13687f0905b 0x1adc35d814302a6 0x20ee18a83409073 0x180c41ec26d068d)) (q (w 0x3f405b814102a6 0xc240a5883b1072 0x2a205bc6b70d76 0x1eec14e4839811a) (w 0xdf41e180b69077 0x1ad43cc805d078e 0x113c40a40b78f7a 0x12540de852103ae)))) (q (q (q (w 0x59428087990416 0xc24232846300ba 0x20cc377446586e6 0x6641b3846506ee) (w 0x10ca05bc0b70f7a 0xd9c40f44658836 0x207e20d8434902b 0x1ec241fc269068d)) (q (w 0x47405d48418e4e 0x21161f582931087 0x1a32423c32b0ab1 0x2de05b86931066) (w 0x2da424c69d0f31 0x20ac3de83670332 0x20ac42440b786ee 0x9a438f482b86e6))) (q (q (w 0xc243d88683068e 0xb4c3de882b0296 0x118c2808521016e 0x1e405240b79082) (w 0x1ef616a85208f63 0x20ae05b84630a02 0x6f2420c2dd0a41 0x59429082dd106e)) (q (w 0x2dc231805d0a02 0x54408a405d9056 0x118e24f8538816f 0x13f2415c1510285) (w 0x14ea17cc2fb05f2 0xd1a17dc4a7061a 0x31c1ff483784ce 0xe6c2e485dc9093))))) (q (q (q (q (w 0x177604587b08b93 0x2723d8c533108d 0x22408d424f849e 0xd0e1368342908f) (w 0x1e62425c2db0a41 0x1e661b9805d0df2 0x111a426c3e907e1 0x138422d484f89c6)) (q (w 0x214e04d814090a3 0x83a42ac4b30a89 0xa2c15348578992 0x5fc413859690b3) (w 0xfb420548278402 0x117242dc51101e6 0x17cc2da485d887a 0x120429045b58ba6))) (q (q (w 0x21860b582ac90bf 0x117a431c3c5099d 0x110423544e189c2 0x219e23d852090cb) (w 0x21a608d80350551 0x46a435c5270a89 0x127c29d486d80fe 0x21c601b83f090df)) (q (w 0x95a439c2ff054d 0x6e41604875812a 0x138627083fe90ef 0xab217ec11f05f9) (w 0x91c3c34879806a 0x14e029846e8f0f 0x11ba43dc4b310d5 0x13e4154487d8a0e)))) (q (q (q (w 0x15b62b6801090ff 0xb12440c5270a71 0x2540a148838376 0x221e04980aa910b) (w 0xaa2194c32f0651 0x12c42a848898322 0xb02446c3151117 0x934162488f84a2)) (q (w 0x135a448c28b0e72 0x143c43b48938966 0x89e11382a8912b 0x225e0cc8315057d) (w 0x218244cc4b309a9 0x99c30a486185fe 0x10f422f489b84d2 0x227e10f8276913b))) (q (q (w 0xf3a3f1c8910fc5 0x16416048a1812e 0x58c0b382a89147 0x229e0728114914b) (w 0x1d82454c5270a8d 0x154a455c28b01ca 0x22b63f7820f0656 0x13a62aa84e90aad)) (q (w 0x14d2127c055049d 0xd541c045358936 0x133624b84cc8703 0x7020dec1650379) (w 0x5940df41c182ca 0x133e24b84ce837f 0x652257c495095d 0x58c0c9419582c6))))))) (q (q (q (q (q (q (w 0x65e0b181968327 0x14722aac5051035 0x140c29045578a06 0x22ae16688aa9037) (w 0x218a3c3c1630f0d 0x12342564863892e 0x69e0ae81a6895b 0x6a20d5c15d0355)) (q (w 0x57c14441a982ba 0xdb61a6836c8513 0x5ea1b7c34d06dd 0x123c261417b82b6) (w 0xd761a5835c8987 0x1302262c48f0989 0x124421f44c1891e 0x5f60ad817c887f))) (q (q (w 0x1e4a0bfc15b02fd 0xb3c42c47938cde 0x17760ab85dc90b3 0x1dd2433c50110cd) (w 0x12543e7477585a6 0xed621083b48f9f 0x422b5c56b0021 0x165c10040118aca)) (q (w 0x165e2cc82008acb 0xa22100c59d0401 0x169c14445998b4a 0x16762e3839a8513) (w 0xe6a2d2c5cd0735 0x178421f439b8b9e 0x169e2fa8530887f 0x16f2298c5f70a61)))) (q (q (q (w 0x17c42ed45bd8be2 0x15962f885648b8f 0x422cec5f10b39 0x17cc2cb40118be6) (w 0x15ce2f785728b2f 0x16222bdc5ef0af5 0x17bc2c845898bde 0x16de2f785b68b23)) (q (w 0x16622e0c5ef0b81 0x17bc21f45998bde 0x17362f485d6887f 0x15d2100c5e90401) (w 0x177c2be45758bbe 0x16e62ef85b88afb 0x17622e1c5df0b85 0x177c2b545cf8bbe))) (q (q (w 0x16962ef85a48ad7 0x16522c6c5b10b19 0x16c42bb45958b62 0x15fe2d8857e8aef) (w 0x8a2c2c5b10b09 0xd5c01145b18da2 0xd4e1a9802286af 0x8a2ebc64d0045)) (q (w 0xd5401143498692 0xd661ac802286ab 0x8a2ecc6770045 0x1b6c01145db8d92) (w 0x178636f80228bbf 0x8a2f4c6c10045 0x18a401145ef8d52 0x17ce36280228be3))))) (q (q (q (q (w 0x8a2fac6910045 0x841cf40238c0e 0x17de328839e8043 0xe7a00bc017073d) (w 0x19842fb401d803a 0x16c633085b0873f 0xd220acc1590bad 0x5a41ac43498c9e)) (q (w 0xd660b0843e82d3 0x176a21fc6410bb1 0x19ac2ef45d78cba 0x176e33785e08bb3) (w 0x17ba2efc6550bd1 0x187c2f845e18c92 0x17be32c85f28bd3 0x8a2f8c6450be9))) (q (q (w 0x127422940238bfa 0x17ce1f884f70a7e 0x17d60b9877f0535 0x17de140827f0f95) (w 0x17f6150829d02e2 0xaa411380350329 0x7401086668c0f 0xd4a30fc723002e)) (q (w 0x11ba314c0e901be 0x19360d986498a1e 0x123410b83a50ef1 0x1a62327c4470892) (w 0xd12328c69f0966 0xd541c6465584da 0x18a606f80e90c52 0xa2c33bc1850551)))) (q (q (q (w 0x1aa60d9846a8d23 0x1b06135806903a5 0x1eb2362c14b0ff5 0xd1a364c86f09be) (w 0x16cc1ae46d185fe 0x111c222859d02ea 0x111c26d85388db7 0x1c8e1eb84388dbf)) (q (w 0x12743bfc4b109a9 0x5ac0cc81cc915f 0x22ce06485669163 0x10f425981a108b9) (w 0x1e2e20b878a916b 0x22de1e983d70735 0x22e645b852d0a89 0x217245dc4a109a5))) (q (q (w 0xa3417e48bd8342 0x42c15881d085fb 0x123424784d4917f 0x5740ad81cc9183) (w 0xfb407880ba9187 0x231e08e828f118b 0x324464c2850569 0x233625884d69197)) (q (w 0x16aa467c4e50569 0x874468c30f0402 0x10f40d0845e91a7 0x235e1b8842691ab) (w 0x116a46cc4290c3d 0x137c15948db8966 0x237e0cf82b691bb 0x1cac00b801d0bb5)))))) (q (q (q (q (q (w 0x22c03d80ac91c3 0x221e038888691c7 0x196a472c4470e1d 0x239e0ad8161088e) (w 0x1e82459c0cd1165 0x10ac3d048e981f2 0x1daa475c51101f2 0x127c22248ed81ee)) (q (w 0xd4436386d911df 0x149c43748f18696 0x136c29486da91e7 0x1aec45a87188db7) (w 0x1424288850d0e6e 0x23de249853891eb 0x176436bc0f70dad 0xfa446383f106c2))) (q (q (w 0xd7247ac70d11ea 0x1b6c29c48f980ce 0x127c26c83d307ae 0xa0c27346db9182) (w 0x23f6214840691f7 0x175c07b8379003a 0x1c1c1f483f106c2 0x14ac29e48ff918e)) (q (w 0x23d436d88fe9203 0x1b6a47ac8f104d2 0x23d437186ef04d2 0x1dfc2ac46db91e2) (w 0x8d411b85468eff 0xaac14582e491eb 0x237447a4903855a 0x1cba46ec2350466)))) (q (q (q (w 0x16742e849058db6 0x14341bb84048b3b 0xd742b685ba8ba3 0x3122ddc34b005e) (w 0x21d2483c5610af2 0x14444744875865a 0x242628487a091d3 0x166a485c491088d)) (q (w 0x117a486c2ef0b32 0x8cc15c490f89c6 0x123447b4911846a 0x244e10a853e91ef) (w 0xc0c48049158956 0xe844088538922f 0x173c1ef49198952 0x24641d688f70b3e))) (q (q (w 0xf7a48dc9170872 0x11241ae85b58b6a 0x246c002815b02c2 0x24641d6891504b6) (w 0x1b6c133814b0872 0x5ac4814905920a 0x246e0a58434922b 0x12422f4905920a)) (q (w 0x8dc119885c8093 0x247e21e8446923b 0x24861d883b708b5 0xd72024c0470091) (w 0x10f422249238742 0xe5c1c983de924b 0x124c24785448727 0xc642978548872f))))) (q (q (q (q (w 0x24a61bb8468924f 0x1562024c43d0091 0xebc2a2492b8856 0x242a496c41d086e) (w 0x85429d490b891a 0xc641a0492f8956 0x24ce408853a9263 0xd4a49ac0b1120d)) (q (w 0x19441049378076 0x8400e85d69043 0x241447f4939802e 0x241610b891291ff) (w 0x732489c55f0aa5 0x74a49dc239122a 0x74a49ec17500ce 0x58c49b4915922a))) (q (q (w 0x70c07f8914926f 0x24fe20e8548922b 0xbfc185893b0b2d 0x3fc1a38345122e) (w 0x23fc47b88c30386 0xeb448c83df0ba6 0x1a436d8439086a 0x166c2c180da8ba7)) (q (w 0xd1448b88bf0472 0x74402388f71186 0x5bc085810d0162 0x36e47f85d303a6) (w 0x16d649183a10b69 0x242c225823911a5 0x174e17488c3039a 0x10941ca831f11a1)))) (q (q (q (w 0x171c2e6839307be 0x5bc18785a90b56 0xba41d688c30ba6 0xbfc48a80690b6a) (w 0x24f414b8347068a 0x1b6c21c8435075a 0x111206dc0db11fe 0x151a187c48d0922)) (q (w 0x52c06d43938a5e 0xe5607b85d681b7 0x74212c02106a9 0xfa420688d7080a) (w 0x104c28487070cba 0x16a606d814b086a 0x6640e68219104d 0x3e448a82c900ce))) (q (q (w 0xc7c35785110516 0xba42d4870f063a 0xd1c17f8345062a 0x1c1447f82970296) (w 0x130206dc0db0cb6 0xc0c49845a98bda 0x96c130859e8b57 0x36c36d86ea8b6b)) (q (w 0x16be2d7832481b7 0xd022e3c31b0689 0x15622e6c303062e 0x3ec20545d389e2) (w 0x1de236dc51106f2 0x1f0c15a4827924e 0x22fe21e84488f87 0x117a469c3a30a71)))))))) (q (q (q (q (q (q (q (w 0x68421e88bd0766 0x17461f485d08767 0x29e0568129014d 0x1692094c31d0e79) (w 0x171a45ec41d082e 0x137c3d545c784b6 0x2456258854a91ff 0x2386395802111c1)) (q (w 0x10e2491c4c509a9 0x153c39543d987b2 0xaa2498c4970936 0x13dc237493b89ea) (w 0xde42124941881e 0xe84222437986e2 0x250e1f4840c884b 0xd1a4a2c5290a71))) (q (q (w 0x10a420249478616 0x1c41c7494986e2 0xfc41cf83529297 0x25244a1840b01e2) (w 0xe7c1aa494d87d2 0x25364a48943129a 0x253e28188c707d2 0x253a3e1c31d0f85)) (q (w 0x1b5e28183e90dae 0x11bc23482510379 0x1b5e36b80da84a3 0x5ac4a7c1a10399) (w 0xfa41c183f092a3 0x255606382b892a7 0x176a4abc3ed06ad 0x2334274495981ee)))) (q (q (q (w 0x256e13487d6919b 0xa9a43bc32d10ed 0x1b4442c495d9026 0x36c0a586eb04d2) (w 0x36e36b86ab0dae 0x168421c8945116d 0x127c06d86530b8e 0x1bac41f830b0606)) (q (w 0x1afc373814b0dc6 0x36e36b86ef0dae 0x1aba2e3c27b0565 0x101236bc67d0596) (w 0xd124a9c3e912a6 0x16240bd495f923a 0x248421b4961805a 0x258e025836c9243))) (q (q (w 0x259618d81a30565 0x22cc4b3c1a5056d 0x25a62cf859b0ad6 0xeae1d783ab08b5) (w 0xd4422249219242 0x130c42e496b8696 0x25be131834692db 0x14f24b8c0f10bad)) (q (w 0x1e64235497389ba 0x6523ccc4ff08d2 0x31c15f497586be 0x25e624f84d492ef) (w 0x25ee06e80e3087d 0xfc2441c50f1105 0x21a6434803709f6 0x1e52029c05100a5))))) (q (q (q (q (w 0x1e408d497d8612 0x26061ed84d892ff 0x10e24c1c07506ad 0x1e421f498587b6) (w 0x4624c3c0dd01c6 0x466037815501c6 0x46a4c4c41311d9 0x25d2027c115009e)) (q (w 0x89c0ca497586c2 0x104c2a9498b8552 0x263e24f8880931b 0x176234805d08d5) (w 0x264604a82450145 0x10fa447c253111d 0x15524c9c0ef01ea 0x228e14585051146))) (q (q (w 0x1724cac059037d 0x265e28084750882 0x23ba1dac3b50775 0x9140df43bb887a) (w 0x266e20a84349333 0x26761858905068d 0x267e0ae815f0565 0x26861a7834d0ac5)) (q (w 0x1b224d1c44109f9 0x52c08349a58612 0x13462688546934f 0xd441a7827d09cd) (w 0x26ae2b186269353 0x26b627482550285 0x10224b5c49f12d5 0x21430249af81ce)))) (q (q (q (w 0x10e436983db0226 0x26ce03c81129363 0x5444d8814d0c0a 0xffc063811d0692) (w 0x11a24d8c34f069a 0x26d628384c706e6 0x26de16b81870559 0x26e61a7834d0f7d)) (q (w 0x14ac48282330f65 0x1f24273833f053a 0x192c1a7827d0612 0xd4400780070d9a) (w 0x4744d98348800f 0x18160a2814d0c0a 0xc0406c85830b35 0x34366864b0e9a))) (q (q (w 0x192c468400d801e 0x85446e800d0d9a 0x36607f8341068a 0xd441a782ed11f5) (w 0x9ec49b82aa8b07 0x1a3c273884d118e 0x237406c800d0a4e 0x1afc07f8351069e)) (q (w 0x160c1a2821505fe 0xfa43a8400d8682 0x342c1c6dd01b3 0x39c302400d8d7e) (w 0x3418e85828c0b 0x26c435f86c30c0a 0x24a2006c6a70d86 0xd341ff45838a1a)))))) (q (q (q (q (q (w 0x2241704605869e 0x11aa325c113022a 0xd2c3f046cd83aa 0xd7c1f8475186a2) (w 0x8ae11581928f67 0x45a2f9c35f0be5 0x14343b247e18112 0x23ee44e86ca8ecb)) (q (w 0x1afc482c3e90f65 0x26c631389379342 0x1b1c4ddc96b0da5 0x1b64353800d1362) (w 0x26c622087b8801b 0x44a4dec35f08a9 0x5441a7834d1092 0x26fe0aa879a9093))) (q (q (w 0x4424e0c42d0aa5 0x208a4e1c1550106 0x26e4361482388f6 0x271e184829a938b) (w 0xd121bec37d084d 0xfa4202442784ce 0x111629b84449393 0x133a4e5c31d0e89)) (q (w 0x25ac36344cf8792 0x2736278879892d7 0xad24e7c5271395 0xd7c22649d181a2) (w 0x27560d087e693a7 0x1e0a4ebc41b0251 0x212431349d9818e 0x26aa424c6a71342)))) (q (q (q (w 0xd3c1a6884900ea 0x10d2424c6a7001a 0x1afc006814b1312 0x44a424c6271092) (w 0x1d44c4c15101c6 0x21f2006c849001a 0x21261bd8441036a 0x2ea006c00d0d85)) (q (w 0x2ee070828f07da 0x12ba43ec3e90ec9 0xfac3d949ab845e 0x11424eec34913b7) (w 0xc7419f49df8882 0xefc1e084e893c3 0x14341bb847093c7 0x1fe618587f893cb))) (q (q (w 0x9f44f3c31d0569 0x27ae11684ae93d3 0x135a4f6c47d0a41 0xfb43b249ef84d2) (w 0x27c6044860687db 0x1b4c47889370d4d 0x27ce1b9838e926f 0x27d607580e10691)) (q (w 0x1afa003c315000d 0x1b6206cc3fb01b2 0xd3406c49bb9376 0x36649b8627069e) (w 0x1424204879f13e9 0x1c353479f87d2 0x54409f4007926e 0x1afc30280c7000e))))) (q (q (q (q (w 0x3406c84130f3e 0x149c36e89370c4e 0x1b1c36c86a71352 0x39c08940079376) (w 0xd2206cc9370c4e 0x213406c803700ea 0x10d435f81450176 0x341a7834d07f6)) (q (w 0x36649b86270d86 0x10344fa876b0691 0x189c00683e90176 0x2ee06c8413126e) (w 0x1a9e49b81510c4d 0xd243b5c3eb0add 0x4f4089804d00fe 0x1afc30280c70d4e))) (q (q (w 0x24dc313800d0176 0x1c34780d90826 0x361bd8468800f 0x13628880ed0f41) (w 0x13dc228822b0899 0x1fc03a89dc8177 0x3644ec83fe81b3 0x213435f834f069a)) (q (w 0x106c45586dc81b3 0x1e042ac422b800e 0x181619882c88693 0x19d40cc81b311f5) (w 0x31c34787510ebe 0xfec1ff86dd0456 0x1c1a7834d0f7e 0x19d2115c0d90d8e)))) (q (q (q (w 0xb34168868f0ea2 0x36436380070456 0x36442686be81b3 0x6cc16240d98d86) (w 0xd3e28287bc8457 0x3664b5835f01b1 0x1b4a353c259067d 0xaa206cc6d901b2)) (q (w 0x27c408b4751830e 0x6ae2c881aa8ebf 0xa9a302c50b0c09 0x1ec1c447818596) (w 0x1ef63a582b68f3f 0x255a17ec32b05f9 0x1434203840906fe 0xc5c05887ca91f7))) (q (q (w 0x1f2e1598965056e 0x1de249bc50708d1 0x64a4abc3210646 0x8f40d341938076) (w 0x19324b5c45b08be 0xf8445049a98882 0x7401085e89143 0xad24ddc635002e)) (q (w 0xafa3a5c0d10e96 0x17dc14e49dd81ca 0x26a623c89a88bef 0x162406a88df02f9) (w 0x27c62cf859b0ad6 0x14fa298c4110a61 0xf3426649f58436 0x27d414d425584aa))))))) (q (q (q (q (q (q (w 0x106c3c843cd861a 0x127c22344cd863a 0x27d613488c28f23 0x1f1c33649f78cc6) (w 0x271a3e3c15d09fe 0x190e321815b02be 0x239a4fcc3670801 0x1dea473c65b093e)) (q (w 0x27dc31f477b81f6 0x27f607c82c493f7 0x56243bc50f10ed 0x127c36f49ff8cee) (w 0x280e19682be9403 0x1e8c3344a05835a 0xb2c14582a705fe 0x3bc07a89fe940f))) (q (q (w 0xa2c503866d0ec2 0xb2c34849ff8596 0x21960dc88648d23 0x27ea3b3c76707f9) (w 0x1a408649ff93fe 0x282627d82a8940f 0x1eaa505c4130ba1 0x20a2506c15d02be)) (q (w 0x1874414c15f02ba 0x17b42bb806a941f 0x73c46184c304ce 0x57422e845f06d2) (w 0x5840ad800b000a 0x1104494400583f2 0x7e616c89fa8017 0x19a2261c7910cb5)))) (q (q (q (w 0x120c40d465b91ce 0x18fc33181f90cb6 0x130c33141f993ee 0x19a40b0815b0902) (w 0x149c20d885482b7 0x149c20d85448987 0xb6c3e385208cb7 0x195c0ad89ff0c8e)) (q (w 0x194c50781f90ca6 0x56e4ff864703f2 0x7e61f5811d0add 0x1dbc03e807302b2) (w 0x191c15b80c705ae 0x5660af815d13fe 0x58427383f50869 0x191c0af815d056e))) (q (q (w 0xb5c4e1416193fe 0xf6c31f85fb07eb 0x20a430e866313ea 0x5740af82b7018e) (w 0x244a331c9ff0c8e 0x149433184370826 0xc54506866d02c2 0x27fc323815b133e)) (q (w 0x5344df85fa82b7 0x31c414861d02b6 0x191c0ae815f056e 0x27d4002415b93fe) (w 0x56c283865f1052 0x27fc3238a0d0cda 0x140ac863e800b 0x27fc32388290c3a))))) (q (q (q (q (w 0x10ac48440058cae 0xadc06380050ca6 0x2834336815f02ba 0x1632189ff0c8e) (w 0x14820acc0d10f79 0x246a0adc50505a6 0x143c432415d8836 0x5860a5834682bf)) (q (w 0x19a21f6c0e107d9 0xddc4d44005800a 0x14d629a84fc8bf7 0xd6206cc0d90c4d) (w 0xb3c451435186a2 0x18764d080d886b3 0x1dea02ec50100b9 0xb5c3a846278a22))) (q (q (w 0x190e13289468c7f 0x11c2323c5071225 0x18fa236c46d09d6 0x1dc3334471851e) (w 0xe941ae463f8d0e 0x172c2db835c8ca7 0x195e0bc829e8b6f 0x197e1f380cb07fd)) (q (w 0x198e17482eb0565 0x8dc11a880d08b9 0x19b606881088cd3 0x16ea3a8c7071271) (w 0x14086810b0162 0x1e4606583fc8ef7 0x1f1e03981b103dd 0x20360698285056d)))) (q (q (q (w 0x1562414c4c908d9 0x1f6c43748658992 0x3742f747db893e 0x125c42b48a381c6) (w 0x135a42bc50708e6 0x1e02461c233047a 0x51c4b748e78516 0x214e19988529213)) (q (w 0x111c1d284a30ef1 0x1e7a494c0050892 0x107c2a2479f86c2 0x10843bc49398a5a) (w 0x200a4b7c005083e 0x142fe4803800a 0x193e002864e8bfb 0x422b0c0050ac1))) (q (q (w 0x142b64011800a 0x159e00285668adb 0x167a2b5c0050ad5 0x142d0459f800a) (w 0x166e002859a8b43 0x165a2b2c0050ac9 0x141004597800a 0x209e00288268403)) (q (w 0x24323bcc0050ef1 0x142da490d800a 0x234600288d08b6b 0x241a2ddc0050b75) (w 0x1449a4907800a 0x22ce00288b2926b 0x1f2a4b4c00512d1 0x144ab47cb800a)))))) (q (q (q (q (q (w 0x17de00285f692af 0x56a002c00513e1 0xd841c6415b8906 0x15ac2c981a88907) (w 0x1b8c4d886e4933f 0x2e23b800a9343 0x11b24d4c56b0b3d 0x219c43e8377057a)) (q (w 0x15842b849b188f6 0x162a4f8c06d0ae3 0x69a4fac17d0ad6 0x17ba4fbc59b0b22) (w 0x1be40108017003a 0xd1c18b85b493f7 0x12a43bc49ff8682 0x14f429f852b0a52))) (q (q (w 0x20260b28808941b 0xa6c14e802d13e9 0x15141d684d293eb 0x4406b4a0f8972) (w 0x16be10085ae81af 0x172a508c1770535 0x1302509c419082a 0xca42ac4a15846e)) (q (w 0x8ae287822a942f 0x1d1250cc2cb0ced 0x9f44e84a1b8a4e 0x28760b981d293a3) (w 0x274a50fc1b308e5 0x288624c849508ee 0x1aa2511c5650b65 0x79436646a98a1e)))) (q (q (q (w 0x32366c499092e 0xdba512c499092e 0xaca2e5c5cb0b82 0x16c2513c27d0342) (w 0x274a514c0df01d2 0x7424e9c499092a 0x12042274a2b8342 0x126424a81cd02d6)) (q (w 0xb0435a4a2d8342 0x28c61af8452945f 0x10841d1859d07b9 0x1d9c26b89390836) (w 0x1b3c24584b31132 0x217e281885e8b3b 0x24e624c84951461 0x1fda518c4a70ef1))) (q (q (w 0x28d60688a338342 0x28de39584ff0aa1 0x5ac0b982a50d39 0x142c35a81a1039a) (w 0x6840ac42a589de 0x28ee0d087d09473 0x265616089950585 0x28f635a80f9057d)) (q (w 0x274a51fc06903a1 0xf6c26b49d3890a 0x290e28385509483 0xb22522c0db0d39) (w 0xab434e4815902a 0xadc2728562948f 0xd9c41986b49493 0x11ac23481990366))))) (q (q (q (q (w 0x125c24c85830dd2 0x288651087068b07 0x64e22781930899 0x292e24c8495040e) (w 0x139a0eac1d5089d 0xd9401e4a4d87ce 0xd942294a4f8116 0x294606983fc86cb)) (q (w 0x15e02d80571055 0x15602c80551055 0x9da02cc0590379 0x20ae105820708fe) (w 0x9da070c0e1022d 0x20b2529c20b040e 0x20b624b849b0826 0x295620d80d10f85))) (q (q (w 0xaa252bc1570225 0x262a52cc28b059a 0x1c9a4c5c28b059a 0xfa44d74a5b8612) (w 0x52c20d86350dd2 0x106c374850d0826 0x11ac0ec8846935f 0x20ac4d7872b0a0e)) (q (w 0x125c0a2814b0c6a 0x201a4d7ca530932 0x126c2838559062a 0x201e37c89af092e) (w 0x1cac20d85d10dd1 0x113a403c6f9100e 0x83410587070eba 0x1aa23aec499092a)))) (q (q (q (w 0x295a354c499092e 0xd9c3748831018e 0x20c235846d0a1a 0x534309814b0c6a) (w 0x1aa435a831d068a 0x126424b882b0e56 0x20c652986f904b2 0x6644d7c81d0565)) (q (w 0x201c395831d1062 0x20ac52986a90d6a 0x1f2417f8a46900f 0xc540cc81d9067e) (w 0x141c2ac86cd08d6 0x20ac35486b5100e 0x96424c84970936 0xbfc15646cd94a6))) (q (q (w 0x233c2b14807867e 0xc743be456381a2 0x165a3bec5070e56 0x6a4494858f0432) (w 0x12e425d84db0a5a 0x249c2a5876d008e 0xc744d787c313c2 0x115c12c86cf0916)) (q (w 0x1c1c36684130386 0x20c6529871f08f2 0x287a3e2c7c50e55 0x233e24c84970a1e) (w 0x11b442b88310e55 0x8343308497040e 0x294c46786b50932 0x77449b87c49063))))))))) (q (q (q (q (q (q (q (q (w 0x233c35a88310332 0x104c5298499092e 0x31c08b47c58d9a 0x104c2c186350f7a) (w 0x76423381db0dd2 0x1ad436683770332 0x294c3e2882b0d52 0x7643be846a83b3)) (q (w 0xddc35486e90d6a 0x104c3e283671056 0x126424b8a530d9a 0x119e1838a1083b3) (w 0x1aa62a0839d085d 0xc742a584b30e3d 0x104c35485110d6a 0x1c9a354c1d90e26))) (q (q (w 0x764389871f1436 0xeac4b287788d9b 0x136c29683a3043a 0x226426b839309be) (w 0x1b3c24584b30e8a 0xc740ec871304b2 0x1df612c89e10e3e 0x136c22d83f90b39)) (q (w 0x1c7c25987450a96 0xfe60ec871304b2 0x16723e2c2d113b9 0x16760ec871304b2) (w 0xa84012821b0bed 0x24c08e869d0b62 0xafc0a1813f0596 0x167406380cf0202)))) (q (q (q (w 0x51c309871f1132 0x964367848b028a 0x18d418f81d90e26 0x9641a383150f8a) (w 0x296c3c0869c8bef 0x1ba436685f705fe 0x13bc3be86b50a22 0x78415545f78d52)) (q (w 0x1be2354c2ff054e 0x3742d8477d8296 0x19dc0f1811101c6 0x1df431a82d70552) (w 0x9643548347028a 0x1df431a467789de 0x104450685a68efb 0xffc1fe84e706d2))) (q (q (w 0xadc0d2856707ce 0x8042cd843d0d9e 0xac43e542018916 0x5dc0bc820101aa) (w 0xcfc14d829d062e 0x259412c86cf0916 0x8060ec871304fa 0x296c14d45a794b6)) (q (w 0x169c383844f02d6 0x1ad433b869d04fa 0x1cac284850b0dd2 0x17de24c84950bee) (w 0xa6c13d827d145d 0xc54227816b03c2 0x126424a8a5b067e 0x1caa0f0c5f704b2))))) (q (q (q (q (w 0x1ad433bc31d1256 0x126c0a586350f8a 0xd1c37c8315092e 0x17dc12c8a5b067e) (w 0x217425189f68f03 0x16742598899019e 0x296c1a381470e3e 0xc7c35a87c50c6a)) (q (w 0x9642458319063a 0xc540ec87130386 0x20ae52d833e8f97 0x1f1431a483184b2) (w 0xd1c100814b0d6a 0x20c418a87cb14b6 0x1c1c3c086e90df2 0x16c20f0c25903c2))) (q (q (w 0x38c06e8201830a 0x184c04183f503de 0x96416b8347029a 0x1e040b086348f03) (w 0x78434e82590df2 0x1f1614582c08f03 0xcdc2cd8961020d 0x18d406882b5062e)) (q (w 0x5ac10c81ef05ae 0x1f2e34e81c30916 0x156420984370df1 0xc5418e83370e56) (w 0x442418c4970936 0x31c068863505ae 0x9641a282b5028a 0x239c35a86a904f6)))) (q (q (q (w 0x1a74374878105fe 0xf941fd48cf83c2 0xe2c2d2841306ce 0x1cac1e883ab0ab2) (w 0xc5c18e88310b3e 0xe9410e88cf062a 0x1f2c224844706b6 0x1b3c24584970936)) (q (w 0x1aa413d8965087a 0x1e0417f88e70d6a 0x1a740ec87130eba 0xeae37485f703c2) (w 0x7a443c80770b61 0xbfc354828f0756 0xeae0f0869d0f02 0x125c24d83150ced))) (q (q (w 0x86410e84468cef 0xb5c07381108d53 0xd140a2869d0efa 0x7ba3aec2590cee) (w 0xb2c14586270402 0xb2c14582c501e6 0x1a742fb875d0d6a 0x27f2100c3ab03c2)) (q (w 0x19dc40346278516 0x7a40f186270d6a 0x78434e83ab0402 0x1caa0f0c2590bee) (w 0x78e33b831d0a12 0xd120f4c309067d 0x243c3d542018296 0x10ac37443ab8342)))))) (q (q (q (q (q (w 0x31c3cd86348bef 0xd1415c81450296 0x1aa313c25903c6 0x52c06a85718ae2) (w 0x138233bc3450572 0xd1a270c36b01aa 0x15c42cd814b0432 0xc5c18d84e10ace)) (q (w 0x189c374880d0cee 0x27c12c86cf0916 0x189e01481d90e26 0x82c10381e104ed) (w 0x19de198855083c3 0x68451586270399 0x96428586278d6a 0x1c4c105820704ea))) (q (q (w 0x189a3aec1c303b2 0x9d43ae85510662 0x125c24d82070386 0x76438982590416) (w 0x153c09b89c284eb 0x9e40f584970936 0x52c31a820b040e 0x9d434181e1068a)) (q (w 0x1a72313c259062a 0x142415486e90b4e 0xcc435a862709de 0x1c1c0f581e50a82) (w 0x9d434181e1090a 0x169c154869c8c4f 0x142428586e90d6a 0x1c1c313855109de)))) (q (q (q (w 0x150424b849b090a 0x9d434181eb03ca 0x121c2af41e583c2 0x794105820704ee) (w 0x16242cd41e583c2 0x1be22d3c17b04eb 0xc7451e41e583ca 0x1b343954627862a)) (q (w 0x7ac31386cd83ca 0x79439581e114a6 0x167418a89768c4f 0x9dc04f81eb07f2) (w 0x82c103871f04f2 0x1ba40f2872b03c2 0xc7436641e18c4e 0x79439581e10d6a))) (q (q (w 0x1440ed81be83c3 0x12540ee81d483b7 0x17b20eac1e10932 0x23bc39341e58b42) (w 0x82c0ed838d06b6 0x6640ee889d06ce 0x1c1c21e871f03c2 0x7643898a5303aa)) (q (w 0x7660b5829a83ab 0x113a0edc299068d 0x14720eec499092a 0x28940de41e18a0a) (w 0x247a0f5c50108d6 0x125c0f5427982e6 0x9e20f5c4990416 0x9e65258707093e))))) (q (q (q (q (w 0x126c18a831d146d 0x155c37443f9892e 0x18d435a83f913a2 0x78416c869d05ba) (w 0x1a0c13c869c892b 0x1676134820084f3 0x9e416d86350df2 0x125434181eb0e26)) (q (w 0x1ad438f872707f2 0x149c29d41e183c2 0x7860f0852287f3 0xd3c35a831d0a95) (w 0x125c02e87130966 0x1ba420d871f0932 0xd3e3ac872b1036 0xb7416d82790e3d))) (q (q (w 0x125c02e8713069e 0x1ad202ec7270932 0x1be213cc713139e 0x9a44a7405d80ba) (w 0x1c7a24ac16b069f 0x1c4c35a831d0e8a 0x149c29085010a0a 0x148e39387590e56)) (q (w 0xc6c2d088b709b1 0xc0c2cec59d1336 0x36c41f82690616 0xb3c16c86b50d06) (w 0x52c29186cf0916 0x110c02e86350df2 0x189e393871f093e 0xc542ac84130869)))) (q (q (q (w 0x52c24b849b13a2 0x78c1a046cd8d6a 0xb4c35a86cd0dd2 0x1a7418486c50d06) (w 0x148c28b87270c4e 0x78437c814b0e3e 0x28b202ec05d0c6a 0xb6435a868304d2)) (q (w 0x1e643898523059e 0x1c1c38f8499092e 0x1f6435a475d80ba 0x1a74525830905a6) (w 0x1c1c0ee816b0eba 0x176291872700ba 0x21ba3aec9cf0e25 0x149c313869d0612))) (q (q (w 0x1c7c393805d0e56 0x1ad40f5875c8c4f 0x148c39382cf05b2 0x7ae38f805d0e56) (w 0x75c35a846b0eb9 0x7740f58a4b05a6 0x1cac38f86270e0e 0x1c9c291851700ba)) (q (w 0x17624c849703c2 0xc5450d41d788f6 0x174243868283bb 0x147c261872a83c3) (w 0x11ec389871f0e4e 0x1ad20f5c6e900ba 0xc2c18188590b3a 0x1b1441f869d05fe))))))) (q (q (q (q (q (q (w 0x9a4367848b0296 0x1c9c24f86e903c2 0x1c7c02e84810e0e 0x184c042811a8a2f) (w 0xd2228fc145029a 0x18d428f84350826 0x9a424b849b0a2e 0x7ac28a871f03c2)) (q (w 0x7ae0f5855b00ba 0x254a1a4c6c51489 0x18d428f84350826 0x12040f087270692) (w 0x7ac28183f300ba 0x12843bc41e18e3e 0x78437c41eb8946 0x1a7436685f683c3))) (q (q (w 0x1cac49882d305b2 0x1740f0851b0a32 0xd243ce86828693 0x154418a814b0e3e) (w 0x17428d85190e56 0x1be40f084970936 0x1a74134882a8693 0x18d416e82db0d06)) (q (w 0x154418a871f0692 0x146c24b849b0e56 0xd2602e81e10a32 0x17423e82d304f1) (w 0x1c9c38f834903c2 0x296c0b086f880bb 0x273c35a82cf0d3a 0x1a0c13481d70e26)))) (q (q (q (w 0xd2438f872700ba 0xcfa02ec63503c2 0x296c38f81d784d2 0x1ad4341869d063a) (w 0x17416a82dd05b6 0x25a202ec1e10692 0x9e605f81e1817a 0xa6a1a4c8b30b35)) (q (w 0xa0c159451584fe 0x146601789348a2f 0xfac14980ef1085 0x147e18c83928a37) (w 0x41a005c50d0015 0x127c51045238166 0x12cc2cec7130e3e 0x67c2b345f78e3e))) (q (q (w 0x23a435a46278b36 0x1c7c42a859c8d9b 0x255c366459d8a4e 0x1b3c24585f71152) (w 0x104c38f84a5094e 0x106c374841d082e 0xc2c3bc441d8b3a 0x149c20e85388b3b)) (q (w 0x24e220ec6f90e4e 0x141c35a871312a2 0x1c1a2fbc6830a16 0x1c4c2fb82e5054a) (w 0x154452182ff0a16 0x126c0a5855f068e 0x18d420e872b092e 0xc5402e86f90d06))))) (q (q (q (q (w 0x32c067856c854b 0x18d41528200883b 0x1c7c34182690df2 0x17de1658738854b) (w 0xcfa2c1c47f0b05 0x1be2366c30b04ca 0x1ba23aec6351236 0x14342c1477d83c6)) (q (w 0x126c33b45838e26 0x157c395850b092e 0x1cac285882c8cef 0x10c52447818836) (w 0x163a3cec0d1008a 0x129429c47cb8b2e 0x1f2e3e581a8900f 0x1c4a40dc8070ef1))) (q (q (w 0x3e411585f703ba 0xa94165828b0a22 0x1df20eec71f0e4e 0x160a2fbc75d0836) (w 0x77435a85f71436 0x1d74152841b0dd2 0x1c7c39386350df2 0xa962af84e883bb)) (q (w 0xc5415245838e56 0x1cac20985f7892e 0x1df63ae805d03ba 0x1c4c0d187f91035) (w 0xd9c141819910ae 0x158c3a482b50572 0x1e0435a80d10efa 0x19841038419082a)))) (q (q (q (w 0x1b3c24c848b041a 0x1c9c31a86f90eba 0x1d260ee872b0e3e 0x14243bec55f0a9d) (w 0x77439587490dd2 0x1d7420984970936 0xc642cf41dd80ba 0x1e0645e8749863e)) (q (w 0x122c29382fb100e 0x1c7c393875d0d9e 0x104c24b83150b06 0x1a7402e86f90eba) (w 0x77434e87ed03ba 0x77639386350df2 0x15412783f5037d 0x1ce415f81430a1e))) (q (q (w 0x394166839d0416 0xa42b3405583ba 0x20340e681d101aa 0x444039809c849f) (w 0xb5c1ce820b07ea 0x27610582f703ba 0x262217dc52f0e89 0x286451443f580de)) (q (w 0x1c9a2c1c28b03ba 0x55402a46358252 0x1ff41a28613062a 0x1c9a39cc6f903ba) (w 0x51402a83150e7a 0x9a431a86b50e72 0xfcc1ce842f0e56 0x1c7c37c872b0836)))))) (q (q (q (q (q (w 0x21ec39340558d06 0x160c11587130e3e 0x1be4395841b0516 0x160e0ee805505ae) (w 0x31c04e81450869 0x10bc2c186b50f86 0x1cac20d83f3073a 0x1e8a02ac0550df2)) (q (w 0x1a74393809d8612 0x117202ac72b00aa 0xe76259885509b6 0x9f414d81731441) (w 0x140d0880c8b07 0xb40b9816d0e26 0x122c3cb829b0b06 0x3022c1c27d0d9e))) (q (q (w 0x19da2bdc59b0af6 0x18d602e80550a82 0x141c15589510e25 0x5344ff467789de) (w 0xaac2b5857105fe 0x20340e6816b0052 0x13bc0d084e11456 0x126c52185510e26)) (q (w 0x3fc367848b092e 0x18d435a805503ba 0x1d405544978df2 0x10cc3b583d10b62) (w 0x4e409b81270116 0x1be40ee81d50266 0x1ad433b80548267 0x104c09941398c6a)))) (q (q (q (w 0x53430981391262 0xcfc1a282ff028a 0x157c1348497062a 0x17402a85410e3e) (w 0x27e442b41338df2 0x198410381990562 0x1de209cc499041a 0x5444234497882a)) (q (w 0x774099868305ae 0xc6c2c141338d3a 0x18d435a833f062e 0x1a0c1348a5b0266) (w 0x159a24cc71f0266 0xc5c2cd449b81aa 0x1c1c0bb859e8aa3 0xf9c1b589d30ad6))) (q (q (w 0x4e41fe84010e26 0x154367848b0562 0xa7414d802d0932 0x4cc31a86b504fa) (w 0x15842bc80c08273 0x20343de80d50917 0x1b3c18b831b0272 0xa6c01681dd01fe)) (q (w 0x18d435a827d053a 0x34c24541398266 0x4e424cc2b501aa 0xb40ee80ff0d9e) (w 0x1ad413e829d0536 0x4cc52d81330c6a 0x13860d284e08273 0x4e420985f700a9))))) (q (q (q (q (w 0x3fc367849900ba 0xa7414d802d03ba 0x4cc31a86b504fa 0x117202ac13314b6) (w 0x16c202ec2390482 0x1e6c0ee4133918e 0x15437481dd01da 0x4e60a68613028a)) (q (w 0x126637c8269068e 0x6c42d8807d022d 0xb4416182bf0526 0x77407684990d06) (w 0xc5402a86e90a22 0x4e41a044998e3e 0x1e6a09cc4990df2 0x5140a6861301ce))) (q (q (w 0x78c37c81dd0682 0x4e435a80550dd2 0x1f240e2829a8273 0x4ca0f1c27d067e) (w 0x44c309803700de 0x213421a8145029a 0x1be402a86e903ba 0x1ba40ee80e70d3a)) (q (w 0x4ce09c8a5b00aa 0x109a09cc21d09b1 0xeac35a4427829a 0x1543748413009a) (w 0x1cac389836703ba 0x101c204850d0266 0x104c1f4874f0d06 0xeae09980550dd2)))) (q (q (q (w 0xe0c16b819703d9 0x2243f089d306c2 0x82c10381c107e2 0x7060ee83e903aa) (w 0x14340e0833500ad 0x13420384090e9e 0x83410583ab07d2 0x104c02a86e903ba)) (q (w 0x15437480e70266 0x12c0e8404d83ba 0x135a02ac36f008a 0x195202bc3b7075a) (w 0xec402a4133828e 0x12ac29d41c187fe 0x77602581ce83ab 0x1aec39b828b0c09))) (q (q (w 0x82e295853a840f 0xa22106c4d30e39 0x5dc15042898ad6 0xc2c0ea4383860e) (w 0xeae03a85d883ab 0x1ab2204c91508d9 0x5fc0e644999156 0x82e181820a82ff)) (q (w 0x166a2c1c2691181 0x225c3c741ab8356 0x6ec237439d873a 0x9c01681d28b63) (w 0x18ec16686ba8bef 0x124c24884e68c27 0x5b418382a08c6b 0x19de25d854a8cc3)))))))) (q (q (q (q (q (q (q (w 0x152202fc09300bd 0xb22341c52f05d2 0xc1428a469d8a16 0x1ad626f85388a2b) (w 0x73a0eec04503b9 0x7741ff80470082 0x59c0b282c0839f 0x126624c862c83bb)) (q (w 0xdba367c0d31191 0x13410746e98342 0x1be602687e2841f 0x1f32383c04d1025) (w 0x1343c34713809a 0xca602683288e3f 0x5a393c04d1159 0x13400e4017809a))) (q (q (w 0x860268020803b 0xde2395c04d12b9 0x13450b4379809a 0x13602688088e73) (w 0x35e06c80b101ad 0x4543a2c0dd0bb1 0x1264380474f809e 0x5c2f844998d2a)) (q (w 0x1dae07a82be8ebb 0x14fa3c3c31b0b3d 0x17823c7c6df10c2 0x17622f0c0170042) (w 0x127c3c7479b8042 0x8400e875c8f1f 0x5c010843e8ebb 0x1f36199820e8f87)))) (q (q (q (w 0x14fa3f0c08b0079 0x137c14d47e38612 0x20260a6861a8ffb 0x1e6a409c47913bd) (w 0xcfa3cdc017003a 0x206e14d89f50426 0x20ae18083070b3d 0x50a416c7fd0a79)) (q (w 0xcac274825584aa 0x1c9e393820f0a0e 0x2192418c3331359 0x13a2423c5070666) (w 0x20c439348578962 0x218603f843e8e4f 0x28a432c3030681 0x18c0854879812a))) (q (q (w 0xcb4193820e912f 0x227621e896a864f 0x8aa456c16b088d 0x743e148c18526) (w 0x178600e85e08f87 0x232618d825f0689 0x1b3c467c2390351 0x6c43b548e9901a)) (q (w 0x3bc07a85ee8ed7 0x245625d8546921f 0x15a61938569041d 0x1352493c8f5067d) (w 0x218c235492b8976 0x24de4d5803c9263 0x23c093493988aa 0x254628289ec811f))))) (q (q (q (q (w 0xbf610787ef05f9 0x118a4a9c0d1020d 0x13243cc48119022 0x3742eb495788fa) (w 0x23d647a892a92bb 0x83a4b0c50113d9 0xa9c156828d0302 0xda4200496b8e0e)) (q (w 0x68c22e49778832 0x129451849ad896e 0x274e06e85f09387 0x277626c83af09a9) (w 0x187a4efc4cb0ab1 0xc7c493461f885a 0x24ae12f892a924f 0xe023a2c0e30e89))) (q (q (w 0xe061c68391077a 0x11524f6c4b108d9 0x24dc242818906c6 0x114249bc18906c6) (w 0x3742ed49f789d6 0x5341ef49f981c6 0x3bc07a85d887bf 0xf1e1e3838893fb)) (q (w 0x20f24ffc1491309 0xcb4164483d828e 0x27b61b389ec941b 0x2122508c14d0ca9) (w 0x25c0554849890a 0x9d613a817c942f 0x1e1a4c0c26d1301 0x31c1ce4787862e)))) (q (q (q (w 0x524400439d87fa 0x5260a48a069003 0x11aa28ec4810a39 0x6244094a078992) (w 0xdcc236481386c6 0x83c0268a069433 0x534035404d8a0e 0x64c10f844e80d7)) (q (w 0x27b60cc89ec940f 0x292195c32b0f99 0x92413b47cd87c2 0x10da124c0ad014a) (w 0x51c086427787aa 0x15ac41543d580d2 0x229e16a88a6943f 0xde01b803508a1))) (q (q (w 0x2832510c0650215 0x97c4154a0d8372 0x28a6264815e944b 0x2832516c16d0535) (w 0xb443e34a0d8a1e 0x214e21688528f8f 0x250239cc50b0e71 0x3642b849418a1a)) (q (w 0xbf638382fc8ae3 0x24da4b5c8a512d5 0x229437c49378102 0x172e1a685ca914b) (w 0x270a4c2c14d1309 0x12340f549c3891a 0x19a60d1866883d7 0x200a474c00911d1)))))) (q (q (q (q (q (w 0x242c4944803872e 0xc9c44285689217 0x10b426388a08ad3 0x24a60f284c4910b) (w 0x277e216833313bd 0x1f32517c413108d 0x131c3cc47cd812e 0x152a3ccc44108ea)) (q (w 0x106c3df89af13da 0xb2418a854a935f 0x11bc23684f90962 0x1efc1fe8367018e) (w 0x176a4f6c41b0a1e 0x5c0b44a3181ea 0x13251bc01d0042 0x27d251ec4f90522))) (q (q (w 0x274a521c1f70602 0x52c08649d381c6 0x291e140829e948b 0x8042b586610e91) (w 0x19860338065148e 0x41a523c7490689 0x15ac5234a498196 0x194033866102da)) (q (w 0x4340a58a4904d2 0x210e1f588428cc3 0xb12523c07100bd 0x291a0b2c16702ca) (w 0xd12523c1bb06f6 0x28963a48341144a 0x1ee2524c0970285 0x2aa525c44108ee)))) (q (q (q (w 0x294e04b8143077e 0x86e10d821309b1 0x16ba4a8c2d312a1 0x91c1074a5784be) (w 0x2976132874894b7 0x12c423687431029 0x137439f8545062a 0x1d0e287841b13da)) (q (w 0x5a60b483550c99 0x19361a08a5d068d 0x289432681f51055 0x193612e820083eb) (w 0x267a40ac27f0539 0x18d42cb49ed87ce 0x6a44cf858f07ce 0xa43ce821905d2))) (q (q (w 0xadc33687970472 0x1c13e877313a2 0x27b210cc0d1055e 0x1d2c3de83fd0646) (w 0x1d2e06882af000e 0xc1c1508213068d 0x2896525862e93db 0x1cfe20d873f135d)) (q (w 0xadc4d7c04b0801 0x99c0e94a5d81aa 0x28761348a1c94bf 0x2882530c14b0681) (w 0x5b40024a21819e 0x26bc3a5400582e6 0x74a0b6c0d10f7a 0xc642da41db83b6))))) (q (q (q (q (w 0x1218cc3470682 0x16157800704fa 0xff23a5c14b0215 0x298e20f89af87ca) (w 0x2892245c0d90915 0x2942512c16b02e6 0xf9c1fe4a5187ce 0x122a06bc48b01ae)) (q (w 0x9b42ff4a658162 0x37c4604a6784d2 0x24c05248c185a2 0x237e06a88de94d3) (w 0x16a2048c2050121 0x9f43d645a98b42 0xa8414085ba94d7 0x294c21781428b77))) (q (q (w 0x344400442f812a 0x29be0d0883294db 0x1d421cfc39f06ad 0x96c1a24a71885a) (w 0x132c2744a73863e 0x29de528848a94eb 0xe7642a84dd0739 0x1be242ac2410b5d)) (q (w 0x1e1a37cc2cd01ca 0x29e61a3834104ca 0x54c4718887087d 0x1eb42dd85f494f7) (w 0x19c20e45bb82e6 0x29f603388248beb 0x1d6e25a83690eb5 0xffa53fc5830e39)))) (q (q (q (w 0x2a0620e856d07ce 0xf7e21a83df0865 0x13062a282410981 0x42a541c3e10f85) (w 0x226c1a34a85883a 0x2242428390950f 0x34c24d4a8986be 0xc6c18b87ca81a7)) (q (w 0x83224dc74d056e 0x27ca106c48d091e 0x2f42b64a8b87c2 0xf8450b4a8d817e) (w 0x164e2e18592942f 0x28c2547c4850f71 0x34c3ea4a3181de 0x1723eac59b03da))) (q (q (w 0x3d41644a9189c6 0x15ac06989669527 0x34e18b87870b36 0x290a3c8c3e70f21) (w 0x6ec549496784fe 0x22b645682aa9487 0x6cc165850f0f89 0xd960c883648f8b)) (q (w 0x1522549c1510235 0xa6a190c52f0642 0x163c0bc85970602 0x35423381a9133e) (w 0x9f43e486cf056a 0x14be07687648353 0x1c1453f85fb0d01 0x17ee35986e70e22))))))) (q (q (q (q (q (q (w 0x18441bb80870e81 0x1c7410683d107b6 0x1a04187835b0dee 0x1c442fd86e714fe) (w 0x26c42a68822841b 0x1fc08b430f8ba2 0x12343e987248a9b 0x1f4c34d45fb8926)) (q (w 0x165453f81a68e83 0x1174025836d0b8a 0x123c0fe839908b6 0x189a0d3c20d0922) (w 0x22cc15b41fd8336 0x9f405e80bf03fa 0xe662758712841b 0x64e22782290325))) (q (q (w 0xd4a114c4f708e5 0x41a079c0fb01e6 0x20ca013c10b004e 0x251a07dc1a506d6) (w 0xc0c4b741a584c2 0x245c2cd44738616 0x1e1c19f4491933a 0x1fc06e80228b2b)) (q (w 0x46c08a804f010a 0xc361868a2c8047 0xc9206bca7701ad 0xc962cb85ad02ba) (w 0x42c021804508bd 0x24441a240498092 0xa0c02189a888bf 0xad415c80270216)))) (q (q (q (w 0x10122d6c8cb08be 0x12b2313c35506ae 0x22ea256c5a10bc6 0x14a44e145e387ae) (w 0x1f40b448338a56 0xb440d981ef0f8e 0x85c0e641699182 0x151a0b7c16f123e)) (q (w 0xaac32247c7863a 0x58c0b382ff0612 0x108e2e4842282cf 0x19922e4c26912f1) (w 0x59c2f985d70f2a 0x5400f866b02c6 0x258c22d40158036 0x12bc229401b88ba))) (q (q (w 0x59e17f853e82c7 0x17ce0bc884f0cad 0x149c18e84d113c1 0x94623d825089a3) (w 0x1c4a32bc08d024d 0x9ac26c46658902 0xd4c1f844d987b6 0x942335c01506ae)) (q (w 0xc544c642518a02 0x42c28c810c9177 0x15c25c886a8a33 0x24463c383449183) (w 0x251e03c806f0bbd 0x258e039807d0bbd 0xcf2008c0bd0021 0xcf621e805d123a))))) (q (q (q (q (w 0x1c36789d1120d 0x84c2d3491d855e 0xd04178864f0396 0xc007833d068e) (w 0x1f7c4b641cb887a 0x161c48c817b038e 0x1de429b85270bda 0x3c46885a10aca)) (q (w 0x257a007c2ed0006 0x111a0e3c43d00ba 0x71c468800f0a6e 0x10440e582ed0d52) (w 0x2f405984e70c6a 0x3e21e810b020e 0x1eb20e5c0170cd5 0x53441b433d8f76))) (q (q (w 0x14de0a587008823 0x20b22d3c8bf0e35 0xd7c05d47ad8612 0xc243ec47bb8f66) (w 0x257e13481e8906f 0x176a4acc0f112b1 0x1f6c387496d908a 0x1d942d3498d8e62)) (q (w 0xd6c38783e902d6 0x2134482803b12b2 0x87410b83468077 0x1d961f583f08b4f) (w 0x2f405f830503f9 0xadc3b987d9061a 0x284c1ee484d84fa 0x131426a84d7094a)))) (q (q (q (w 0x170c2e085eb0baa 0x6840e483b100aa 0xf9c406823907fe 0x344483891d0f22) (w 0x74c0e4c06700ca 0x213439886c104d2 0x1b740b5873701a2 0xf7601d86f10e52)) (q (w 0x3441ee89a70e01 0x23921eec03b0de2 0x14ec35284db030e 0x312262c16b0fb2) (w 0x43ce866d11d2 0x165c2be858f119e 0xc6c18b82b70f0e 0x1cda000c0d1056a))) (q (q (w 0x127c39845d58d6a 0x1a940c3870f0bd7 0x1a2c0b58737106e 0xc2c00046b587ba) (w 0x1ca435a84c5123e 0x20dc35281870e1e 0x5ac01d86f10e6e 0x1752000c3dd0d16)) (q (w 0x61c38780010bd6 0xf7434588370d4a 0x14f2000c73702d6 0x1cdc35288e705fe) (w 0x225c13743dd89be 0x165c2b585a3019e 0xd1c1a082350b3e 0x1a2c3d683dc84df)))))) (q (q (q (q (q (w 0x16ea1eec73702d6 0xbbc51144c58612 0xcfc49e835d0472 0xa1c2b045a3839a) (w 0xa1e1ae85b30aca 0xc4868a610e01 0x436e8729050e 0x5ac01d86f1039e)) (q (w 0x1ca42d1825b09ca 0x73c26284e30892 0xec378873709ca 0x16e447c400382d6) (w 0x146619d85b50a32 0x32c3c885bd0381 0xa1c14485b3033a 0x14640e6893d06ba))) (q (q (w 0x73c26280030606 0x12ac25483dd0892 0x1cdc0b586dd0e52 0x435e803b0de2) (w 0x1c02001c4e509c6 0x8e42d741c18402 0x7340e082ef050f 0x1cc2144c16b0e52)) (q (w 0x414482ef84d2 0xd743fc873086bb 0x16ba1aec4df0e6e 0x1eb435243dd846a) (w 0x1c3c1ae868b030e 0xe39b816b0006 0x166c2cc80cb0a45 0x1a2c144825b0676)))) (q (q (q (w 0xc2c18186a511ce 0xc29d87d305fe 0x1bc439b872909be 0xe00086bd0076) (w 0x1ca40e682870381 0xc0c473868b02d6 0x435e82ff0616 0x5ac00189c70d4a)) (q (w 0x28c450242898e6e 0xd7616581850e56 0xa2639b82890a7d 0xc543b58a3112d9) (w 0x61447382ff067e 0xc0c19244498596 0x14dc2d383470e02 0x7040e682390e52))) (q (q (w 0x1af4224816b0d16 0x414486f10e6e 0x5ac00189c70d4a 0xd720e0c03b0e6e) (w 0x1a2a144c28b0cde 0x1a9414481c105de 0x1cdc0b58003138e 0x1a2a000c0010d7a)) (q (w 0x224001c06114be 0x7060b580850c36 0x544144c9f90225 0x15ec15042ef8382) (w 0x9fc140826304ba 0x1a9418489c7068e 0x1ca41778025030a 0x431e873702d6))))) (q (q (q (q (w 0xd0449783dc84bb 0x20dc1a384df04fe 0x1a943878309138e 0x5ac39481850312) (w 0xb4408842638e6e 0x442150c6bd0f26 0x20dc35282d713f2 0x98c150c2a10e6e)) (q (w 0x5ac12e861b02ae 0x976000863d0382 0x1de405283d90c35 0x1b7439482310136) (w 0xbbe184833c84c7 0x62c0c786a50e1e 0xc4441686a4864b 0x83c08f812705fe))) (q (q (w 0x10641e88263064a 0x245c21c88e1082a 0x5ac3378435133a 0xa2438080390e6e) (w 0x70412e868b02a2 0xec37880010c7a 0x230c20a89c28383 0xf440e684330fbe)) (q (w 0x25c39880a504d2 0x23840a683a90c36 0xd401c89170e02 0x1a2c0a2816b0dba) (w 0x514144425d8e6e 0xca131c6f104ba 0x15ac06183a5074e 0x73c1d4857d0b4a)))) (q (q (q (w 0x25cc47085b50a52 0x245c416853f0a7a 0xcec00086dd0e52 0xec378873703a6) (w 0x176c05781c102d6 0x184001861b00de 0x18f40b5825d04c6 0x70401d86f10002)) (q (w 0xc244c640038d16 0xa840c281890d4a 0xce0a2873702d6 0x20c30d814d0e01) (w 0x18f40e080030066 0x136c22240018002 0x10bc122805e8007 0x17c2019c0930f5e))) (q (q (w 0x21c300403b80ea 0xde41b880168107 0x30e0b5891e8127 0x1fc1f083c70bb9) (w 0x73e07a869c8383 0x23ec07b80f10c4d 0xd7c21d844c84bb 0xa2614181fc84c7)) (q (w 0x17c2150c0310ad5 0x53421c432581e2 0xf8434a860106bb 0x10e21bcc3d10eba) (w 0x140c4e443a58296 0x1a944eb868c874f 0xf1e35184ff0a0a 0x1ecc1af84f70cc9)))))))))) (q (q (q (q (q (w 0x12cc3a488a887bb 0x1116214875c885f 0x260a224c377080d 0x23b419244c580fe) (w 0x13042a44325880e 0x14660378a688983 0xc92090c1211189 0x111432283610126)) (q (w 0x1672192c3e907e2 0x152443582410d06 0xc7453044458a4e 0x14de10a83448a47) (w 0x52c18e85ad0a46 0x158610a85ac8a93 0x3ce1b080f310f9 0x15ee34482dd0c75))) (q (q (w 0x296a008c0bf0021 0xc32179c2f30442 0x1dca2cec7f909be 0x168e41280bf0052) (w 0x16c6287837b0b61 0xa2c15382bd0add 0x57c12982c88b67 0x19220afc50f0372)) (q (w 0xfac27e87ef1262 0x7c28784410516 0xbd42d982050412 0x143c1f584fd05f2) (w 0xaaa102c28b0882 0x8260c6844f045a 0x28a40af80b90a69 0x7c1028209041e)))) (q (q (q (w 0x81614584410a1e 0x8b6228883506a5 0x11a40dd83550322 0x54102844108d6) (w 0x64433542538a1e 0x824194422d845a 0x16c0af82c910c6 0x110411681bb0c92)) (q (w 0x143c00a82050516 0x16ba0afc47704a6 0x290a102c25f04ca 0x3a444142098a1e) (w 0x19ec4f786fa81d3 0xafc14582e6845b 0x211443042538592 0x24ca164c1510226))) (q (q (w 0x262c24f86710612 0x1a141ad835f0cfa 0x11dc3eb867c85f3 0xbe41c4838d07a2) (w 0x291c03a868514ce 0xb24344801306f6 0xa4438f42c98c42 0x8ac15f81f10523)) (q (w 0x11fc0b482d10112 0x12ec48c847282d3 0x8ae293895b10de 0x17c217cc0750f05) (w 0xc243c1884500fe 0x44c03f866a86a7 0x2a1a227c145108a 0xd4c22780e5137e))))) (q (q (w 0x39428786f905f2 0x6cc0b442f9802a 0xd4e3d1868a82d3 0x39417c81690591) (w 0x20ba0b4c0ff002a 0x233a164c0450086 0x159a17cc36f0b26 0x14cc026444f9442)) (q (w 0xa3c335404d89e2 0x11461568191054e 0xae4013804b1239 0x11ce068856312a6) (w 0x792080c1010681 0xf2ca1511ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003262),(1,563017580164972605),(2,17614035657403322253988199937570127876),(3,1491011),(5,130857387729111),(6,9076870068535266394247),(7,2089338281779071533655992570134547),(8,14499438108649850052614),(10,163),(11,1687685),(13,12027772588649064611918),(14,1687687),(16,1687699),(17,101165808427024),(19,17593863946245),(25,5152261935094771943219356276686983),(27,1044961022799061125),(29,6641516997551970091060),(36,3800484196624749502471),(38,77078282310919730769502370),(39,101165808427143),(41,9076843046387410083975),(42,12027736546106338050089),(43,62128782958640),(44,819750800968704151),(46,56631426015279),(47,7305658333200229924999),(53,79792682911547807630409732),(65,810740850853576720),(71,846771848440135813),(72,102814002028676),(73,14430036130),(78,8523849781),(83,7674638251220450508936),(91,12349284502),(93,70126147096801536703266948),(97,90716957892709),(105,144296839149656701945826493130459018575876),(107,3468379712220525805572),(108,548888),(109,8412530502476195242009),(112,968375085223272584),(116,8523224525002509590663),(121,1040449724644516002),(125,463918594066161671),(128,279256163923714069),(140,101165338599559),(144,118210050801811),(148,69827377741879),(153,62126567923729),(156,508950742452011053),(164,436871705521192977),(172,423386197419933721),(173,136904567087273),(174,69825498636313),(175,127008962437301),(176,53330340872217),(177,1031448572636528804),(178,1107986675685154966),(179,12684599404),(180,127005875183741),(182,314467601055266492132563820548),(183,463926289976598566),(189,10773132750418941878276),(190,10773348923201055662084),(191,722987208006830026910370938884),(201,71335183677961894102368397),(202,1026915284316102788),(203,1026919682631049348),(210,68722496970784),(211,7181353014),(212,17614340000019892293831591029203386408),(213,262474118076966323544475885574),(222,819750800968704134),(223,1035923583082487942),(224,932352885274058885),(227,56631627210784),(228,11510719344381012528741759888323730130937057509385),(229,13825622150),(231,9408695262138332397703),(234,68727664844845),(235,62126568210473),(236,90713736257586),(237,1955571067137462280200),(238,1107989974287311011),(240,1182079702824601934320332160512943456423944196),(241,279256165937225769),(242,21103766337815877488496731572041818156),(243,846776247694729353),(244,68723637919792),(245,279807395833728110513388732462),(250,14905541230839514701856),(252,12147933331),(254,2150098843603716459575852614696964),(256,53330475089945),(258,38085332759437676372213809),(259,6678469034692830003254),(260,1040435979809603719),(261,8389492795),(262,65965089389670053909351535265074847765),(263,102266259734690),(268,30830818381368988665061396),(269,62127776047141),(275,101167217918125),(276,9076870067984168173734),(277,21104030014093996422305837996592087081),(278,92366359494736),(285,30239925592079),(287,999883789940473998),(292,62870489056614781230874760),(295,982950687764386498554651525143),(296,75264155684695099590377606),(297,614092615434041915155766509718),(298,8818579617206003564694),(302,9076838537839242395780),(305,129757943210083),(311,1248986025297982615599645584302426789517606916),(314,262473513614020486333089488900),(315,436900846203306001),(316,144296838723706290810587421937615168020501),(323,38085074311363111413973031),(324,2150098842696874520912291057254404),(328,860288146155643045),(336,14942173484365392265222),(338,1148554260395049150),(351,855785096552431766),(355,101167217877125),(356,391843405627465735),(375,68726255165481),(377,105016045478050),(379,76774980719648480066453646),(380,30830486412038753489313798),(381,572019281995743291),(382,1148517422460141730),(390,562979093835259945),(391,1148554809681043639),(396,14905541226988136898592),(400,69825297080375),(402,14429880372),(403,105015642783906),(404,1148522920622260386),(405,140200551743650),(414,563005482785480745),(417,508940846780121105),(420,2150098843603716468584700197396484),(423,508963386433019940),(424,218259904036963),(425,1144006672717938728),(426,896305396087570564),(427,950348591616016516),(428,1121500773102297223),(430,6510215185),(434,1062975421308903557),(438,1468220762757849094),(439,1468229558850871302),(444,14027227188),(446,1148544913002610895),(448,8560325195776425787526),(449,55528894341140),(457,69826370846779),(458,8412683654554367066212),(459,8523702366),(460,135805257162948),(461,15053020595190753755202),(462,55617339782623201728381015),(463,950372780871827588),(466,6510215193),(467,136904097587398),(469,689131016531509372),(473,463926292258414633),(474,38387453479846891496267846),(476,968383332164452484),(477,563012082741321796),(483,9187591036777873989684),(486,68723033915437),(490,22541666254865),(492,53331481591825),(494,2040037),(495,12396716474023707000908),(502,127008022667411),(506,10268844167),(508,69827377856572),(515,122060220711062),(516,70126220825214540153864254),(518,1720453),(520,53330340814865),(526,15089828501747556081668),(529,262472306053458114634320543810),(530,486444291670548557),(531,53330475032593),(535,122106193817084351814098988),(543,756685010740740136),(546,2576175536713586101950408737439805),(548,127008492937366),(551,982950687764323439362701410308),(552,1031427681110368390),(559,279253416621113366),(561,68727664943205),(562,69825498636368),(563,55528894382125),(566,1071984270166769830),(568,1031423831812808851),(569,391847256132943897),(577,127556637491333),(581,108097937136992260),(584,1783494179029368864),(586,743156067835764777),(587,17614238573116594006839822205619388460),(588,567506333231120408),(589,2150187974379776882291625731211270),(598,307042076882518952194490089516),(599,1941676),(608,110621398517234025747955790),(609,4686036006804967399511),(610,950348592085876873),(614,572010484828921878),(615,139654017573038),(616,572025879736582199),(620,508966138030661649),(624,56630687752199),(628,1153061708313116862),(650,68723436593188),(651,34088820334630),(652,7674566194725924208775),(653,1499283),(654,140754200477925),(655,8523726907),(657,572010483016982553),(663,1040449725516931225),(664,15053110685878018891834),(667,34088954470432),(676,38387305919393554151710742),(678,101165338640517),(680,14610298722576773791788),(682,1121500773102297238),(683,140754200363223),(688,2150098844812863689663359781904406),(690,1751958533056086060),(691,1787965337157812228),(692,67102135271651103980306577),(693,1823994134176776196),(694,1842008532686258180),(695,945855437886111891),(696,885524789128048197636),(697,3252489),(698,3318025),(699,3350793),(701,1121498020362649624),(702,3318037),(703,3350805),(704,855768601864618126),(705,7584178217),(706,3350817),(708,3252517),(710,3350821),(712,3252519),(714,14905446626106859192364),(715,1769972931565568044),(716,14646976032994075500562),(717,1783483730447679532),(718,563012079385419817),(719,1819512527466643500),(720,1842030525603495980),(721,247727118711201797),(722,14942340130748496445506),(723,7315234848),(724,277332120402588641210264829996),(725,69827377455136),(726,262463237892168246970890264598),(727,38085074311363111413989420),(728,1044962122311065735),(730,1819512527466668073),(731,32039854985043497856811012),(732,3318085),(736,3252551),(737,3318087),(739,98410451886118),(740,563012083211083817),(741,32040297760945562395926534),(742,68723436609568),(743,3318097),(744,15503966423),(745,9408947493957323702462),(747,1026900988382969956),(748,80273342496892),(750,936832844864536709),(751,963850593599782998),(752,13825916982),(753,508967237811183693),(754,2271904730338006202848682145497134),(756,684627416702812184),(759,80273342496864),(760,810728206269186100),(761,486444288650149893),(762,123615875086324775648419849),(763,26391030702085),(765,876597),(766,2150098844208105591415721020260358),(770,1148518522240155798),(771,8412544059460740776073),(777,833265445187797016),(782,5839020087),(783,140204377366648),(788,70124449775646732236947588),(794,7181320242),(799,9150242661430939549736),(801,68727060406304),(803,9408965513853659758782),(804,8560329705973257527462),(805,9150404814658904203414),(806,436883251869720593),(807,2048766033420227578026672261546020),(808,1035926878865449012),(809,178128199131140),(810,62126567981073),(811,846771848440135825),(813,572025879535558743),(815,47833453633555),(816,172882219891452806027369281111040375070740),(817,33539064520742),(819,1116972980930379896),(820,56628540219439),(821,9798992004),(822,391843405828882440),(827,572019281391763503),(840,100617462030469),(846,9408695262138332397718),(848,833250051756556328),(851,11878776892),(852,55531914371117),(866,4612194978515151822873),(868,4612194980714644938793),(870,68727060545581),(871,47832917008403),(872,12683968544),(875,8412548563055132721192),(877,118211594346631),(879,68726725320740),(884,98530332310453589293457414),(892,1107986125795115161),(899,103915996954786),(905,127558718603460),(913,62128917159968),(915,77380661294707545201705110),(917,828761849185288354),(924,77078245444448234050519202),(925,846777897163497605),(926,69827377741886),(927,70126220505421030774784055),(928,810716660591591531),(929,70126220757660545743331415),(930,84122774044796),(931,1153061708313116883),(932,1819524075560099884),(933,53327991848968),(934,34088551882774),(935,828750302635131004),(936,15302508644),(937,103364831633548),(938,84122774044758),(939,2056325),(940,140204444549304),(941,508963389520404559),(942,13825900596),(943,8412544059460740653206),(944,1148519072331612310),(945,1049422284114919448),(946,1605779),(947,572017632124526614),(948,9408695262688423854230),(950,69827176415287),(951,101165338640520),(952,135802304004277),(954,16711606441),(955,108313975750708),(956,262470492037476332793191841836),(957,2804215865172004241414),(958,9408965513854666522846),(959,631424986976067842365536960560),(960,314468810091802611547632033836),(961,10268885128),(962,833250047327371304),(963,1819512527802261548),(964,8781695141206178586793),(965,69825498669118),(966,950360688727212182),(967,828761845628018789),(968,51682885181459),(970,68727060865084),(971,32989040254996),(972,1148554809681158351),(973,1687676),(974,391843405828792327),(975,114362498031749),(976,135254830145686),(977,8523849788),(978,1121498015665127448),(979,16845348924),(980,69822679744544),(981,69822679760934),(982,8389042212),(984,1148553160883421371),(985,1876178),(986,53330340872209),(987,62128917020689),(988,127558718603428),(989,1044961019712307332),(990,423386197419933718),(991,572010484829143110),(992,90712930852902),(993,13825802280),(994,1040435979809628329),(995,69827176546359),(996,34088551882790),(997,262474118076930293647676858374),(998,932333093527847048),(999,1067480667385045128),(1000,454892702644117542),(1001,68727664902197),(1002,173619088891360829275570609977404177280793961568763908),(1003,563012082606932016),(1004,32989040255012),(1005,563012082606768164),(1006,101167352160420),(1007,62129655382057),(1008,882795696649994373),(1009,8389492789),(1010,1044949475913769093),(1011,69822679785510),(1012,1026920778988101686),(1013,68723637919776),(1014,563003283896442905),(1015,1148555905367113890),(1016,68723033899040),(1017,563003283292422169),(1018,4685909891719534927897),(1019,30240126844950),(1020,68727664943149),(1021,563012079385387040),(1022,67623992074276),(1023,14026547232),(1024,436871705521209361),(1025,38387896282777701094899756),(1026,68727664648261),(1027,68727664943181),(1028,1143993478645817377),(1029,136901480063140),(1030,47832447107091),(1031,9408965512754617892927),(1032,563012083076866116),(1033,127008962322565),(1034,32989308690452),(1035,9408947493954839863391),(1036,508962286787174438),(1037,2028404387190916764624879892971526),(1038,69825297104947),(1039,69825498636320),(1040,247720521641435143),(1041,17181909223),(1043,2576128491365168170659189658861612),(1044,9408884439712303276198),(1045,1819512527668027438),(1046,68723503702052),(1048,9445881505701805949078),(1049,37783470270965980770877486),(1051,68723168157732),(1052,7674638263316085088398),(1053,68723503702036),(1054,62126433706001),(1055,62126433837088),(1056,1121531562716111001),(1057,11946606739),(1059,1148555359436914863),(1060,1148544913941799047),(1061,1121531562716209305),(1063,59380406312996),(1064,60480052420678),(1065,1148531716178313370),(1066,38085258972461381534007340),(1067,1153061707239112815),(1068,136901815623861),(1069,118210789040275),(1070,60480052568102),(1071,136904567349432),(1074,68723637968928),(1075,16711999672),(1076,6789217058628868055173),(1077,69827377872990),(1078,101165808427141),(1079,563017031214735420),(1080,14093983877),(1081,101167217918013),(1082,8781474434586324025489),(1083,1040432681274720431),(1084,6494042131851214160008),(1085,572025879736934494),(1086,15503909014),(1087,124806919266468),(1088,8523849836),(1090,1148544912465641617),(1091,936845490254913671),(1092,1031425481885761669),(1093,9445881521099733713007),(1094,9445881521099733065791),(1095,9076874545743393079471),(1096,9076626847213997645974),(1097,572019281995890736),(1098,8523251547150365376687),(1100,572019282331623472),(1101,9664077865),(1102,88859848225856477404135430),(1103,97318457376933),(1104,1071978770998018193),(1105,84122774044768),(1106,1107986675685302422),(1107,136901479891097),(1108,69827377872958),(1109,140200014946457),(1110,6936791021111128924258),(1111,131407545245744),(1112,91820294275113),(1113,14647012062339038109700),(1114,4685981958111746252841),(1115,123314603042287727034376258),(1116,8275537589216073184804686313168962),(1117,9445881521099732934719),(1118,122408425186410819356295234),(1119,56631627382820),(1120,572025879736737840),(1122,118209446625427),(1123,14429888659),(1124,62126098341920),(1125,34088551653395),(1126,77380661294717437517365296),(1128,37480611392548597437677612),(1129,68727664681037),(1130,463926291654434857),(1131,140202162667727),(1132,136354408882296),(1133,572019281996038214),(1134,69822679752751),(1135,391843407506776071),(1137,936845490254913669),(1140,10847144930335655264275),(1141,17114521783),(1142,14899929223),(1143,563012082607079492),(1144,15301746755),(1145,572025879736918076),(1146,572024230469533743),(1147,1024107),(1150,118211393142934),(1151,69827243204646),(1152,8389099579),(1153,9150431836806961201304),(1154,1876183),(1155,2435204416456364179460),(1156,32988368936977),(1157,2292162378722577750530310229311524),(1159,100615448461408),(1160,14905446623357610328096),(1161,9408965513854666391742),(1162,572024230469156911),(1163,1024059),(1164,68726255394893),(1165,6510329881),(1166,26296424220595049344319492),(1167,59380540940324),(1168,463924644199129120),(1169,906210194089666827543604756526),(1170,59380540940356),(1171,69827176136751),(1172,311994441502579288907440308268),(1173,69826572550191),(1174,572024229395554336),(1178,2435204417556077133828),(1179,15369314437),(1180,8560320682279046283397),(1181,138001058799780),(1182,454889953395154949),(1183,572024229395554366),(1184,70126220933327874010955926),(1185,1761413),(1186,8389492827),(1187,7895895594564756512854),(1188,135254360342735),(1189,1044949476047986823),(1190,1108003719927185542),(1191,463901001410486308),(1192,136904701305001),(1194,83017289097254),(1195,9408961000907847622825),(1196,1144032512986611838),(1198,8412404431376664789092),(1199,563012079989465129),(1200,136904701313193),(1201,7895967656007152246870),(1202,56628540227631),(1203,30225580726324976785965062),(1204,144296838723706290810476723457673614475268),(1205,101167217885353),(1207,2576128491667288936085707345477676),(1208,8412683654553561759844),(1210,108313439436965),(1211,463924093772226582),(1212,563012083211083824),(1213,756688860172288040),(1214,68727060865077),(1215,828750302635237509),(1216,62129655521297),(1218,7584096273),(1219,6198795142532256833576),(1220,10268770439),(1223,69827377897573),(1224,6457112614906776092808),(1225,824251100920053800),(1226,609136019573626447386241253544),(1227,1121527164602982497),(1228,1035925232349929606),(1229,53332421566496),(1230,8388976672),(1231,252559716987521837668862312452),(1232,8560253110688288637014),(1233,9224480049372071608498),(1234,563012082606710825),(1235,53327991848980),(1237,1941645),(1238,508963389318815791),(1239,51683154124822),(1241,720660063086321797),(1242,1148545463832297679),(1243,1031427680908943513),(1244,69825498636355),(1245,13825671192),(1246,129757943210148),(1248,9445881521099733852350),(1249,309519165997544756919495245870),(1250,8523538499),(1251,68723033915428),(1253,572024230469492791),(1254,9408970018003512787175),(1255,572025879736934455),(1256,391847256133115929),(1257,810732055700734004),(1258,572013781216305193),(1259,572025878663061559),(1260,10268770327),(1261,1876115),(1262,62129655373872),(1263,1148555360443424943),(1264,69823015346224),(1265,1153061706366836926),(1266,1071984270166909094),(1267,69822679760918),(1268,69822679785494),(1269,1941693),(1270,29140078297108),(1272,19948751844240868136501252),(1273,1044962121103302792),(1274,2028404386586195586886435954900998),(1275,1112516666678870180),(1276,1143998428126150782),(1277,1687648),(1278,100615448461436),(1279,62128916733969),(1280,68727060865060),(1281,828762948495523990),(1283,71335183677961894102442152),(1284,116010826244260),(1285,15503908959),(1286,1040432131183337622),(1287,572024230469533775),(1288,62128917037073),(1289,119687567288493311217205314),(1290,13503521126143398363185),(1291,932341890627543176),(1292,1071984270166843558),(1293,572025879736934462),(1294,508962286787174408),(1295,262463237855265752722788368388),(1296,391835709717291015),(1298,8523080338336983064600),(1299,463904850171043881),(1301,463901001410486280),(1303,1148555359436529759),(1305,463901001746030614),(1306,3800421122591875735577),(1307,1859790),(1308,3800452665381587591193),(1309,3800484172986658979881),(1310,631419546256301607894142754978),(1311,216195324652494865),(1312,508967237542346769),(1314,53327991832584),(1316,8191286718314249896081),(1317,15504023716),(1318,549493036447842323),(1319,1031414484353220741),(1320,51682885427219),(1321,62568921720526574835605640),(1322,572010484828921881),(1323,311995045965313444841175523372),(1324,100617461989529),(1326,423386197420032007),(1328,53330475188249),(1329,69825095983126),(1330,108099036849946628),(1332,7674566190327542120583),(1333,454896551404675113),(1334,3579060193706555678737),(1335,3800421130838347161625),(1336,140203035189348),(1337,69822142816288),(1338,9445881505703953678511),(1340,14905478176593353826336),(1341,7674638260566366494760),(1342,238713322386694149),(1343,876585),(1344,123615875104352918053109764),(1345,114910240579624),(1346,123615875086319827845971972),(1348,125908041408665),(1349,1044962121035686024),(1350,15089733919008555704326),(1351,125909249368228),(1352,56629077106735),(1353,12349284488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737106,get4 s2737106 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737106 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c19f82170a75 0x1cf4120886a842f 0x14ce08f814089fb 0x12b2090c2950241) (w 0x143412e4295891a 0xbe602582f884bb 0x1c9a256c48f0b51 0x54c2b44535802a)) (q (w 0x117e18d845e8a77 0x1112248c8f70921 0x12343a04445872e 0x158e1858908891b) (w 0x14f22b4c9c31101 0xba415a45938a52 0x110438942eb85d6 0x16ce16c89608b53))) (q (q (w 0xeb61d783ad10d5 0x47409382f30281 0x1ae0a5806a8b77 0x16f611c824108c1) (w 0x1d9a2eac07f0225 0xbc4298445988b2 0x7dc18b85ac8a63 0x259406941f783fe)) (q (w 0x7fe03f83aa81a7 0x45408d88690e89 0x10602082c88757 0x7fa164ca530f35) (w 0x1d1a0fcc11303f2 0xe242af879b0782 0xff439b83670826 0x1bbc1f184cd07fe)))) (q (q (q (w 0x1d140738361081a 0x1bfc0fc80c7021e 0x3fc1d5861305b6 0x21c401a8a08821f) (w 0x43e0a8810e83f3 0x287a0ffc42d0065 0xeae15780070b46 0x267c2f382691429)) (q (w 0x33415780071166 0xdfc114840e899b 0x12c426680250bb2 0x147c49f81990826) (w 0x231c17686630642 0x85418e88cb11a2 0x31c38c850d0e4a 0x152406683ab0d46))) (q (q (w 0xabc00387250dde 0x237418e88cb0a46 0x33652a814b0f52 0x24fc0f289c30a71) (w 0x1c29388a90606 0xc743c588dd055e 0x148c3d480cd042a 0x30c15440cd8296)) (q (w 0x17d408640c3893e 0x22dc21c410d820e 0x8a621a841503cb 0x2a4a176c9d30f05) (w 0xc8605b89d300fe 0xdfe25586a907f1 0x11aa1d5c41b09f9 0x11dc2208a4b1162))))) (q (q (q (q (w 0x14a42db800287f3 0x1b7c231853f02ea 0x9a44bc83af093e 0x1a8c24f87df1232) (w 0x208a001c68f0d36 0xdec4a543af8ab6 0x12ae1928692881f 0x1a7c24080030d2d)) (q (w 0x13f612f8200899b 0x1b34286c5a10451 0x1a8c27e814b10ca 0x26522a4c69b0d1e) (w 0xdc05d45ad911e 0xde41c883f109ee 0x13340e180030d2e 0x2ee32185a0806f))) (q (q (w 0x1a7c0018777006d 0x2ee18d80ba806f 0x82c3ba868d0a92 0x8a401b8671093e) (w 0x1a3c0a586a30d3e 0x1a5419286930d36 0x152418b80ba899b 0x133434b815b0d1a)) (q (w 0x1a7c01b86710452 0x1a4c351868f0d36 0x2ee34a814b064a 0x1a5c001c0030d3d) (w 0x121c1e3884082b7 0x1a4c34a80370ce2 0xde05d8623064a 0x1a9205dc5f71269)))) (q (q (q (w 0xf1e255869502ba 0xf1c31181690d45 0xa4c077860482d3 0x18121e3c1b302d2) (w 0x6cc23f85b109f2 0xf2266c0f502d2 0x2040f6822306c2 0xf1c26685f10306)) (q (w 0x1a4a0c1c47f0366 0x104c20183670802 0x31c02687390f12 0x6cc23f8a3d0d3a) (w 0x5a432281830652 0x180401c80a68447 0x96413683d103da 0x1a5c24f84d509a6))) (q (q (w 0x88c258869f1026 0x11fc51e869d0d46 0x19140c183290366 0x268a01cc08102d2) (w 0x212440985f10172 0x28f434e804d0a1e 0x60c19481b308fe 0x7b2053c1690c8a)) (q (w 0x65c12c826d0106 0x1a5c24f803909aa 0x6cc11184b1014e 0x1a7c0c186a308fe) (w 0xe400186708073 0xfe4457844c8007 0x1a7c134847706be 0x110401c86710a1e)))))) (q (q (q (q (q (w 0x139a001c0030d2e 0x194432d40398166 0xc9435186930d2a 0x1e0c2ea803a8107) (w 0x20a01dc51b02a2 0x39401d40838006 0x54c12a403b8c46 0xf6c2af860109d2)) (q (w 0xe9434f8695006e 0x1a5435283310006 0x1d72053c0830076 0x20c35280a7085a) (w 0x13d417385ac814f 0x1a5c2a984e9126e 0xf9c3c8800f0826 0x25dc2af857f018a))) (q (q (w 0x142c347869b0452 0x52c083802701fe 0xdc34a80030d32 0x3d407785f10d3e) (w 0x23ac34980a7018e 0xec04186a50662 0x8cc11b84608007 0xe22007c5bd068a)) (q (w 0x10ca01dc36106f2 0xc6c2b2408391a6 0x42c0e4869e814f 0x52c0688a6d020e) (w 0x2414349868f0d36 0x188a059c0030d1a 0x56c33880b30642 0xdc338869505c2)))) (q (q (q (w 0x275c34940378006 0xdc001868d064a 0x139a01bc6a30d2a 0x106421940b387ee) (w 0x2e634a869f07a6 0xe6c2b6814b004d 0x12c26e83e50106 0x1ef4528840107fa)) (q (w 0x34405c868f0d36 0xc34686950c46 0xe94311404b8d46 0x10403640c58d2a) (w 0x22dc08580270aee 0x10544ff80c50862 0x70c347869b0096 0x1a5431180d1006e))) (q (q (w 0x12e34f80030d1a 0xad429c831b1385 0x245c27284dd07ca 0xd9c01d82ec818b) (w 0x1a8c34780c507fe 0x2244ec80030d1a 0x1a7c02580b9006e 0xec422d40038956)) (q (w 0x68447f8546806f 0x3244b4403b863a 0xbe01785b68097 0x304367831b0aa1) (w 0x5f42c585890afa 0x297406b40b9805a 0x326071895c818b 0x83c3a881ff0bad))))) (q (q (q (q (w 0x16040a1811f023a 0x23406481530cba 0x1abc4eb870e82b7 0x60e17a820e82d3) (w 0x65e28d80f50bad 0x1d4207bc0f712e1 0x275c38641c98852 0x48c07b813c83ff)) (q (w 0x25404581530392 0x88e4eb86ae81ef 0x4f4429819702d1 0x48c38687510de6) (w 0x1b8c04a808b02a6 0x2954357416981ee 0xcc0ad81970c5e 0x2540458153048e))) (q (q (w 0xce379870f0dc6 0x28402888750445 0x28401980aa8143 0x3dc37180950e1a) (w 0xf243798a710e1e 0x5a40a98751077e 0x146c0ff86ae8067 0x1c3c37980330bae)) (q (w 0x3dc371816914e2 0x10b40a040338116 0x4841ca40a18656 0xc9c35789d70dc6) (w 0x47c32e8533027a 0x197419382228157 0x4ec0cb822281ef 0x2ac0e486e301ee)))) (q (q (q (w 0x1c3437980a10e1e 0x1974019820f023e 0x1d4404b808b011a 0x31c3a6403382a6) (w 0x2ae04b87508143 0xbcc05483bf0ea1 0x2ac09e865d024e 0x2a608e803302a6)) (q (w 0x28c030874b0de5 0x4d409b862f0b76 0x197405480c70192 0x502054c03302a6) (w 0x1c3c0a98a710156 0x47e17f8a6081ef 0x1bcc08f831d01ed 0x324077862f0d5e))) (q (q (w 0x4ea064c0a9023a 0x3240a9811d0156 0x54c08e81270152 0x3cc1c640a98066) (w 0x32614282888157 0x4743d084ef1189 0x103433540f381e2 0x3ce1f488ed01e6)) (q (w 0x12fc0d186690485 0x240207bc3230476 0x1d4335411f860a 0xa090c5d50226) (w 0xa0452641358d22 0x4ee37c8002826f 0x16a209ec10f0c75 0x5a623a815b86be))))))) (q (q (q (q (q (q (w 0xc620cbc3a90bc1 0x68e2b58a731056 0x72614e80bd13e9 0x10420ffc3090f69) (w 0x6bc41442238612 0x7d645e81f4846f 0x1aea11dc97d0d5d 0x258416c800312fa)) (q (w 0x254435b81690d5e 0x5a423186ae8487 0x13e44da85e0848f 0x91e12386b684ab) (w 0x20fc17f82551159 0x149c35e82df0296 0x90c339824709b6 0x1abc35b849f01fe))) (q (q (w 0x1aec356847b02d2 0x1adc4d286ba848f 0x5a435782430ce6 0x91e43382470f4a) (w 0x1a1212ac30b0b41 0x2162140c309067a 0xb3c00a88770e0e 0xcbc44a42898516)) (q (w 0xbce4e3872e85db 0x1cba17ac51b0cd5 0x1c2414480030502 0xa06123824302d2) (w 0xa2631789a50c75 0x9fc1a08a570fe1 0xc66184829d0706 0x17fc3e18a8313e5)))) (q (q (q (w 0xc86184883d00c2 0xc840a58a850451 0x156c2a08319017e 0x19e40a586891046) (w 0x1a0433a867d0c42 0xb54140824302d2 0x11ec12382cf0006 0x15b403281d28633)) (q (w 0x52c13487250452 0x26940b980bd017e 0xc4d286ef0006 0x1fec3864065859e) (w 0xb3c001814b00ca 0x1b1c4d286d880cb 0x2a2c3cd43218006 0xf54522861900c2))) (q (q (w 0x434114432388f6 0xc3fd8322864b 0xc8403282cf0296 0x91c167828102d2) (w 0x5a418c82890632 0xb3c00182d50502 0xebc123830f048e 0x36e06d800280cb)) (q (w 0x1bfa032c06510cd 0xb3c0018289934a 0x194379867b10ce 0x5a412182470502) (w 0x90e0a387f080cb 0x103c2f783610fc9 0xa0614782aa848f 0x26ba187c3090f2d))))) (q (q (q (q (w 0x127c4084319882a 0x25ac43f89568643 0xca64e685588647 0x1c4cf80430215) (w 0x2fc05e80d1055e 0x52c4e8831b0386 0x115c13e80d1056e 0x10b4194404380ca)) (q (w 0x269a15bc501098e 0x10e03280d10086 0x8a42d0831b09f9 0xca60a582af000e) (w 0x25ac15384f912ad 0x1734194432f85b2 0xd9c51784008653 0x25ac0c08237009a))) (q (q (w 0x19406880150646 0x10c001847d05b2 0x210431b404d875e 0x2e211bc47d0a02) (w 0x99419c825f0352 0x14fa16cc2af000e 0x21c3ea4323894a 0xc6c18b825904ca)) (q (w 0xabc0038341068e 0xa6c016816b0c66 0x26ea19cc27d053a 0xb640f48315056e) (w 0x115c3db85f90672 0xa6c319847d0386 0xc2413e829d046e 0x7a603283af009a)))) (q (q (q (w 0x8de00a8707065d 0x18bc24f8167065d 0x132411b4167932e 0xebc0f4800302ce) (w 0x6a611981a882cf 0xdf400b842b04b9 0x18ac2ab855b07d2 0x59c23e82dd002a)) (q (w 0xb740e186370af6 0x59e43382dd0c5a 0x1f9c06381991281 0xc6c49441e993d2) (w 0x32415c4233863a 0x3261578007056a 0x1b24379879913f5 0x1bec37f867b0612))) (q (q (w 0xc16d8866846f 0x18b40b383af046e 0x1bec14486f2846f 0xa2618481e284bb) (w 0x22b215bc0e711f9 0xb664da84f90876 0xb6427889df0e0d 0x127c00a89bb136a)) (q (w 0x221216cc9a50006 0xb641d7432f86e6 0x59c310862f0a02 0xb6631b816908f6) (w 0x19aa19cc1550a31 0x89450340a98152 0x21442580ad0492 0x59c280844108ea)))))) (q (q (q (q (q (w 0x177404b8016844b 0x55419c82250152 0x26ac0c940a985b2 0x11d422085011096) (w 0xb64054803302ce 0xc240ec8a4a8067 0x1404425800304fa 0x2a623a82d900ca)) (q (w 0x11ec42582230005 0x8dc0b3867d0a02 0xcc054860d0327 0x149429c403385b2) (w 0x18341f087508153 0x5a416c80330326 0x13ec438866a8067 0x454027860701ba))) (q (q (w 0x110c00181510236 0x26940b982f28327 0x59c032819304fa 0x17fa0c9c03305b2) (w 0x37421f8079130a 0x54408d8115009e 0x8dc0b381930d0a 0x1e54019404f85b2)) (q (w 0x13c16d80030612 0x29ac019419385b2 0xc240b3868500ca 0x64c02782db0006) (w 0x5a4386403385b2 0x66440c404f8066 0x1e6c1b984c708da 0x43c001872f0ab6)))) (q (q (q (w 0x59c411863b0d12 0xce23d804f0066 0x13e04a83330281 0x13c17e87070cad) (w 0x23417e410f823a 0xe320a0c04f024e 0xe7a029c37b00a6 0x9441b98167802e)) (q (w 0x13dc1f583ef00a6 0x11ec2d98065055e 0x541aa40538a02 0xdcc1bd802102d3) (w 0x11b20c9c053081a 0x131c216884700b2 0x13c423d83af0042 0xabc2d9801904a2))) (q (q (w 0x80c4ba405980ca 0x11b409281bd0502 0x15bc01083af098e 0xabc00c876500b2) (w 0x14c23d85b300ca 0x1ffc1c740198326 0x74263846d00a2 0x1034335847b075e)) (q (w 0xc00c819300a6 0x27ea02cc0330296 0x51c305824707c2 0xd1440783ae837b) (w 0xf0444d846909e2 0x140400e83bf07c2 0x156a0ecc67b08f6 0x14400e846d098e))))) (q (q (q (q (w 0x6f423d81d9071e 0x64c00c80590bde 0x16cc0198053081a 0x66001847b1046) (w 0x213a028c01d0395 0x8402840538946 0x166296842280a3 0x59a0c9c7070005)) (q (w 0x12e44e1401d803a 0xdec00b816882cf 0x120c33541698042 0x5a423781b503be) (w 0x194157802105be 0x6414b803301fe 0x8623d85010a42 0x208c01089b50ab5))) (q (q (w 0x14044a4402188f6 0x820b4c4f7146e 0xc241a141bd946e 0xcc02186090296) (w 0x9b412141cb8032 0x156418a81cb0c16 0x77c1c78a8b077e 0xb7c2ad84c708da)) (q (w 0x6414b80ff055e 0x1484278803300ca 0x5a4411847b0a02 0x6f601081bd06e6) (w 0xb7c37d804d0dd5 0xcc07f8065055e 0x14042908019052e 0x6f4010816908f6)))) (q (q (q (w 0x1bbc02182de809b 0x14840b4804d0dfe 0x19415785010042 0x6414b803301fe) (w 0x8342cd401988f6 0xabc003830d0f2e 0xc5c053402184fa 0xe0400987ba8067)) (q (w 0xfc427684c51096 0x276c1af84810032 0xb1419681be8087 0x264c21f82930586) (w 0x1961b08380809b 0xa053c42d0f85 0x10b45244169854e 0x72e27983f0837b))) (q (q (w 0x10fa0ecc371056d 0x250c476840701e2 0x77e190867c81e3 0x1f4a106c47702b5) (w 0x88e24e83090ffa 0x26ca112c5550005 0x10a43e1423782aa 0x190404983a68487)) (q (w 0x4a433942478486 0x4a6209868b1326 0xd4a128c28f0005 0x452140c309085a) (w 0x10b435085dd0252 0x5340a585ff0c42 0xefc1408435028a 0x144c34487c30796)))))))) (q (q (q (q (q (q (q (w 0x261c05141298826 0x2340928221047e 0x1494231867c8443 0x227c3428559149e) (w 0x177409880a30782 0x47421f823700f2 0x80c0468221024e 0x13fc094809707ea)) (q (w 0x1a2418487a30d16 0x17fc0a2814b0c42 0x1e9c4ef4203829a 0x80c1958533041e) (w 0xc243d1868b09fe 0x1a2409480970c82 0x4a60a685ff028a 0x1a8408a897f12f5))) (q (q (w 0x17fc0a285130252 0x1f0c0a58621029a 0x134444867c8253 0xb3c14583590186) (w 0x8a026c0190cfe 0xc8c4c283090d42 0x25ea011c5130d0a 0x1a8408d811503f2)) (q (w 0x54401140c38006 0x1e1c32186848047 0x8c20a85a50fd6 0x19e43408675086a) (w 0x30c45386730752 0x19f2011c51302a2 0x1a2434283dd12fa 0x13411383268187)))) (q (q (q (w 0x190428282cf0516 0x1341948672809b 0x30c00186810c86 0x4a43e180230c42) (w 0x1a1412386790d12 0x1f4c10987fc8047 0x13618385a7068e 0xa061c0eb10f9)) (q (w 0x62c00140eb8626 0x6060c080028253 0xa0c5c2db0005 0xb1c00141f98552) (w 0x88616780028407 0xa11bc2ab0005 0x1cec001423f855a 0xa0616b8002848f))) (q (q (w 0xa0c2c1850005 0xb2c00141e783ce 0xa9e1668002851f 0xa145c28b0005) (w 0xa3400142a38546 0xaa61888002851b 0xa0c3c1870005 0x644001418d831a)) (q (w 0xaae14b82e68323 0xb8a156c29705bd 0xa5c17042b7852e 0xb2e4528002858f) (w 0xa166c80b0005 0x89c00142cf9156 0xb5e4488002844f 0xa16cc8890005))))) (q (q (q (q (w 0x181c00142db90fe 0xb86481800285bf 0xa171c72b0005 0x1b5c00142e786b2) (w 0xc464db800285e7 0xa189c75f0005 0x11c400143218fba 0x81e10380028653)) (q (w 0xa196c78f0005 0x1dc400142fd85fa 0xd4e3e280028687 0xa1acc3650005) (w 0xa5c325436590e6 0x57e0af800286e3 0xa14bc2970919 0x24ec001437388a2))) (q (q (w 0xdee504800286f3 0xa1beca590005 0x43c001413d827a 0xe0a08002821f) (w 0x506038879f0ccd 0x8da1c1c2ff046d 0x952146c28d0552 0x13c0c942558606)) (q (w 0xfa446b40038006 0x1cf410b896e809f 0x13bc0fc42a98a4e 0xe5618486ee871f) (w 0xe7e242818708a9 0xe960b484fb0f65 0x229a1d3c4b30dd5 0x127c13a43af82a2)))) (q (q (q (w 0x14f41e6853f0a56 0xf1e128884284eb 0x55437084110c11 0x1d541d282ff022a) (w 0xdec3d941558322 0x27ac1ac415582aa 0x1dba1d2c18705b6 0xca44b183a50eaa)) (q (w 0x5560aa86790622 0x46a188c2c7022d 0xc46188812b058e 0x63c229822f0079) (w 0x156439c8310831f 0x1c6427188da845f 0x5ac416829b0e5e 0x1bfa188c4af08a6))) (q (q (w 0xc441ca87bf0612 0xc4400081628623 0x63c117836707c6 0xdd41e1835509ee) (w 0xe442408477078a 0x1314544835f0712 0x13b427983e913b6 0x12bc1ac4163802a)) (q (w 0xdd41aa818f02c6 0x54262838909ee 0x276c00e835f13b6 0x8be4c4835682c7) (w 0x1bfa188c16b0f59 0x114c188861906ba 0xf44262818f095e 0xd7c27b83e1002a)))))) (q (q (q (q (q (w 0x8bc0b189db003a 0x63e4ed8015098a 0x12141c683bd0039 0x276c00a84c506be) (w 0x226c449422f82c6 0x19ec37a86fb0e02 0x10e423288088623 0x1aaa188c3d10622)) (q (w 0x1bc415384b30076 0x55433c86e50dd6 0xe3423b877d0622 0xf041f083bd077e) (w 0x8bc0c78043003a 0x13cc1f484c502c6 0x276c1af801509da 0x11640b6401d8f66))) (q (q (w 0x106c06881590fea 0x20c222403b817e 0x10b427585d28087 0x10dc1ec8a1282ab) (w 0x52c37e41598ace 0x1d9a0b1c01d0c72 0x1fec399416d8966 0x13dc4ed840d0c7e)) (q (w 0x185a0c7c1630e5a 0xe1434381410822 0x1c4c1848387090a 0x63c1af86fd0e66) (w 0x27ac0f3418f93b6 0x1cd20f3c35f073e 0x224c26b83151116 0x9a430b83db1422)))) (q (q (q (w 0xe1434387170282 0x157c0f38477070e 0x13ec27b86fd0e26 0x276c3d981cb09da) (w 0x506396835f031e 0x63e14586d102d1 0x20fc17f8495047d 0x110423b871283cf)) (q (w 0x63c35c81e70e2e 0x1cb4134816306be 0x12143e7839e831f 0x5041af818f0d0e) (w 0x79e4f58236831f 0x61c1cf8a8f09f2 0x58c3ff422f86be 0x63425743118dfa))) (q (q (w 0xa8c3dc41e783ce 0x1ce42ae42a389f2 0xf0c1e28a6f0d72 0x1ffc37e432986ce) (w 0x1441ba82f486ab 0xe2c1b38a6f0d72 0x1c5c48286ed06aa 0x113422a84410322)) (q (w 0x18e41af82a303ce 0x63c0a08163003a 0xf3a0a0c22f0d0e 0x132c04d84e90652) (w 0x10d4209832b05fa 0x207c39a81cb0dfa 0x5418880510dfa 0x8bc343816306be))))) (q (q (q (q (w 0x7431c818d0e2e 0x50423b89050dda 0x9a436882e08137 0x8bc04d86870e5a) (w 0x1de204dc01d02c6 0x27442e6831b1336 0x104c19885528283 0x190c0a086b9086a)) (q (w 0x1c4c1cc84f10abe 0x1c8436a835f090a 0x26c00e86390646 0x58c37e872d0e66) (w 0x2fc05e844e8283 0x1054509839b021a 0x1b5439083230752 0x1bb40a08687086a))) (q (q (w 0x18e402883a9009e 0x1bf43968163003a 0x1ccc184809b0e66 0x2364079404f8136) (w 0x1bf40b1881f0dda 0xfea027c04f0e6a 0x106425a836910a2 0x50620d816c821b)) (q (w 0x58e0c9812905c1 0x10fc27a87610556 0x6e40dd86470fde 0xcc4129851b0c82) (w 0x12c4152416d8a16 0x6640b6867f10ba 0x5b6285833104a6 0x1340e4827b0ed1)))) (q (q (q (w 0x188433a82ab0612 0x158c29d85fe831f 0x16ba0dcc6410422 0xd0411a881f122e) (w 0x1a24340814b02c2 0x57433d41bb855e 0x10dc1e986848393 0x8be33d814b0832)) (q (w 0xa8e11b818d05f9 0x19f40db828b0326 0x5b421f8253031e 0x142c198851b014e) (w 0x34420e8673004a 0x19d432080c7019e 0x246c33d40cf81fe 0xf410f8248831f))) (q (q (w 0x10fc53d83610116 0x19cc54181530a36 0xfc031879d0bfe 0x9543ed403d80c2) (w 0x19d434086850452 0x64433e814b0d12 0x190417e823102d6 0x18e33d81c90d16)) (q (w 0x8dc17f87a71225 0x104c344851300c6 0x1a2c0c783310a16 0x8da031c28b0392) (w 0x18c07582498252 0x63411b40638516 0x6dc17f82a28557 0x5b4129867d0376))))))) (q (q (q (q (q (q (w 0x18c4c9843f0372 0x1a2428986410516 0xcc4285841301fe 0x7240c7851b0d16) (w 0x159c24840638cf6 0x1fc405e823502db 0x19d433980630fda 0xf401381070d12)) (q (w 0x18e33d814b0216 0x1de42ba83d900d9 0x11cc4ce814b0f0e 0xf403181f708be) (w 0x19d434080270216 0x1054117814b0d12 0x1a1201ec67b031e 0x52c01e80cf0452))) (q (q (w 0x19d434081c90d16 0xf633d86890a26 0xf43108785016d 0xf4310867301ca) (w 0x19ec0a6843480c7 0x1440538a74816f 0x275c345855f0666 0x144c33d80630d12)) (q (w 0x177419c843e819f 0x144219809707a2 0xbf40c9808d0ea6 0x190405b85ff019e) (w 0x54434489d70d16 0x19ec031803d0c42 0x8dc0cc85c6816f 0xef418a821f00be)))) (q (q (q (w 0x1bc19c81bd0146 0x17e04b843f12f6 0x1f84527835b03bd 0x23402f80790252) (w 0xf43108151021e 0xbf434280b70826 0x18c34489d70d16 0x17e33d86410326)) (q (w 0x53418d83170a19 0x17c028406f9422 0xbf4108806f0bfe 0x1a2c33a86410d02) (w 0x19ec031868913ae 0x132c00b405f8d0a 0xccc41884e912f6 0x1a2c289855f00be))) (q (q (w 0x18840a8868913ae 0x104c33d8063007a 0x1a9c41c405f816e 0x25ec0de8535062a) (w 0xf8404b81510bba 0xc243108051014e 0xf402f85ff0d12 0x7fa01ec5130abe)) (q (w 0x1a24342803d04da 0x1a2a01ec05f0cf6 0x17c344803d013a 0x17e20b8434807b) (w 0x1904121809301e1 0x19ea01ec03d0cf2 0x8e01e86870046 0x1dfa01ec3011029))))) (q (q (q (q (w 0x129c132832b0a4a 0x19da031c2110ff2 0x84c3ec406f863e 0x29e29b834080f3) (w 0x165c26d85bf0035 0x1d3200dc3930a8e 0x1f2c023c7c9008e 0x24058849a816f)) (q (w 0x29f40d1400984fa 0x18dc3fd863a8163 0x1bec3f9872e819f 0x1fe421740f18c6e) (w 0x201c20f84210b4a 0x25ba094c527073a 0x21ec403851f063e 0x149c3fc84b31436))) (q (q (w 0x57c4c7862e831f 0x18cc06c818f0c62 0x10841da41a38c7a 0x18da0dcc3ad097a) (w 0x1e820d1c63b0346 0x5a428884130576 0xa2c0d1862b0e7a 0xc5429e82ff0612)) (q (w 0x18f20ddc5270a82 0x8a0ddc1bb0662 0x13e40b441c983e6 0x61e0c3802283bf) (w 0x1bca0f9c4f502d1 0x1cc01141f7803a 0x3a614580e880e7 0x8a0ffc01d0d5d)))) (q (q (q (w 0xfb433541ef83de 0x149c41989228423 0xd442f681c509ce 0x142cd85a1101a) (w 0x160b9817104fa 0x87e18d83170691 0x12b20d4c1a90f91 0x137c40e87c7076e)) (q (w 0x8041d18058845f 0x90e0168a6480b3 0x64a129c74d008e 0xa2c0ee82c1035a) (w 0xd44c841dd851e 0x89c2f482fd0116 0x89416080ef059a 0x142c145822105ce))) (q (q (w 0xb7c05142258662 0x26ea122c2450547 0xb3619882bb837a 0x254045807b0145) (w 0xb7e21680168147 0x278c11b80350149 0x4bc00b855f024a 0x17a404582df0006)) (q (w 0x89416680f501de 0x53416785f90662 0x18b400a81450516 0x6f44fd4035859e) (w 0x5143058331014b 0x49601a814b028e 0x6fc16c80950545 0x3d414582bd1332)))))) (q (q (q (q (q (w 0xa92097c90f0116 0xb0411080a30496 0x28e198850b0516 0x28c17e81930491) (w 0x1964145812f05be 0x77412340a3921e 0x243c19880a3051e 0x52c092850b0c16)) (q (w 0xd60a28035028e 0x83a051c8550b91 0x24a43d8823102c6 0x172410589dd0962) (w 0x8c1348541093e 0x1bec031c50b00c6 0x1bcc48786ff05be 0x640a586590dee))) (q (q (w 0xcc41a9815f08ae 0x18c31b4125806a 0x18cc2f482df027a 0xd4c09280150c5e) (w 0xa2c198820901de 0xd40af84570032 0x5417682e280c7 0xd41458063054e)) (q (w 0x53415d85f8806b 0x182a031c1450c5a 0x18c0a3814b014a 0xb3c01a81450662) (w 0x3940a28114806b 0x68c3154063854e 0x17e40a5860a814b 0x51c0a6862c824b)))) (q (q (q (w 0x58e16b82e2825f 0xa2c28880f902ca 0x1964145816282cb 0x4d404a824482c7) (w 0x22c19382c105c6 0x58c48782d90406 0x1bea09ac6590516 0x1bd437b86c30252)) (q (w 0x1c0409a86ff0a1e 0x594052814b0dc2 0xd4031812f024a 0x25c4dd4129828a) (w 0x26ea04bc0f90286 0x4bc09280970852 0x18c05281450376 0x1bfa031c13d006a))) (q (q (w 0x1bd40af86f3093e 0x108a04bc6fb0966 0xc7c19b859312de 0x129c454886b1182) (w 0x147c11683a30dfe 0x9a437b86c3012e 0x52c01a87010df6 0x4a4147802300c6)) (q (w 0x1bcc4c786fe812f 0x25c44c86f502be 0xa3c01186fb04d2 0x52c09480350e02) (w 0x17c413403580c6 0x150c298405f925a 0x25e15380e880c7 0x24a2052c493052d))))) (q (q (q (q (w 0x6432340e9891e 0x4a61848364824b 0x16da097c48f0bc9 0xd2c01741358696) (w 0x50e2478232805f 0xa9200fc01f021d 0x12ec0b3410f8032 0x596293892682c7)) (q (w 0x6e2001c1530005 0x10f4024416786d2 0x89c0c181f28093 0xb74011418389ea) (w 0x6e613980228347 0x8a0c0c1810045 0x11e401141dd890e 0x82624280228407))) (q (q (w 0x8a112c47f0045 0x9c4011422d85a6 0x21e04380228467 0x8a044c0890045) (w 0x1dc011407d80fa 0x6160c2802280ef 0x8a122c2d10045 0x6b40114247851e)) (q (w 0x6be0d78022835b 0x8a0dac1b50045 0x62401141b38366 0x20604080228313) (w 0x8a0d8c1b10045 0x7c401142498502 0x8e0f6802283e3 0x6520dfc1c3037d)))) (q (q (q (w 0x70c17241958386 0x9c60e1848883db 0xb1a139c1c30559 0x15841a041c38386) (w 0x2241c64281868a 0x2d605a848a851f 0x5a614582a702d1 0x5b2058ca210161)) (q (w 0x288453e85fd017a 0x8f4117416d8612 0x75415a82b90506 0x8be293831d0f8e) (w 0x2fc0848029053d 0x91404481ee8213 0xccc264810e8507 0x4c4075808e821f))) (q (q (w 0x24e2047c12b0656 0x192098c18906c6 0x9ec11b40138026 0x5f6016817c80cb) (w 0x37607180dd0cd5 0x1482071c16b0705 0x16942ca418983ba 0x14f429f8529094a)) (q (w 0x6141be427b8612 0x8941bb80aa852f 0x14bc0d9878c8157 0x8fa14fc24501da) (w 0x8b40c442a38492 0xb0c12681be8313 0x17bc06f8293058a 0x141400c807500fe))))))))) (q (q (q (q (q (q (q (q (w 0xa440f841bf85aa 0x4a0f8c2bf058a 0x774044801907e6 0x68c4518116845b) (w 0x1dba116c22d0112 0x1ab40d0831d12aa 0x148427f85050e02 0x93611680190dea)) (q (w 0x4b409583790ab1 0x5ac25888a310da 0x269424f891f08ba 0x22d438084ff0dfe) (w 0x10f411686fb0342 0x6437a84810de6 0x4ac07286ac8257 0xc4a095c76f049a))) (q (q (w 0x7dc2218a3b04a2 0x182c33582671146 0x6fc042807f0d5a 0x6437a812b00ea) (w 0x7412e407f845a 0x1fe116807f0316 0x1bea095c6590275 0x1bdc096c6c3031e)) (q (w 0x61c190413b8dfe 0x1bd4287812a831f 0x4ae37f809d0276 0x12a424f896f0981) (w 0x6fe2d085ed0a4e 0x4ba116c09d0dfd 0xc0c10584d10952 0x4be29387c703f6)))) (q (q (q (w 0x1f1c26881650959 0x59618e8527042e 0x112c115816b0545 0xaa425681bf100a) (w 0x6fe2108527042e 0x474335809913f5 0x24419a409985ee 0x27c04c813f024e)) (q (w 0x16142b6814f004a 0x35444084a90736 0x23741178345018e 0x5440df82310976) (w 0x1084097816505fe 0x1f1c3678413083e 0x1bcc116831d0eda 0x4ec09586ad003a))) (q (q (w 0x1bdc36185410a4e 0xaca048c6ff01fe 0x8fc124819b00ca 0x96c0cd81cc80cb) (w 0x19417e816b0302 0x24438086590636 0x64c0b486ad0462 0x206a032c2310cb2)) (q (w 0xcfc36789650352 0xc6c13e81e3008e 0x27e12f86fa8133 0xa4c335807d0221) (w 0x39415f87610362 0x1fc419f8145062a 0x27e1848245013e 0xcfc11c87d103ed))))) (q (q (q (q (w 0x264356809f04b6 0x1bdc36180650612 0x19604887010dfe 0xff204fc3051029) (w 0x126206ac3ff0762 0x145a08ec09101fe 0x49e13085b50f0e 0xa9c1458129107d)) (q (w 0xa8448f4129806a 0x277407484e1124a 0xcec2cf86cf09aa 0x127c105830b066e) (w 0x1bec3ca81f68257 0x22341a2412f8dfe 0x13bc27a82690b92 0x4ee11f82370492))) (q (q (w 0x4ac09d816b0dbd 0x1b0c09782ff0612 0x19404887010dee 0x1bec0fb849f0abe) (w 0x1f8c08e807f0dfe 0x1bfc37d81f7093e 0x1fe0f881ee80cb 0x19aa048c5050311)) (q (w 0xb2a039c07300fa 0x194370407d81be 0x47610a813881bf 0x1892025c9ed0095) (w 0x2902095c14b006a 0x12a43f1412f84da 0xa7454885ae8273 0x824098413b813e)))) (q (q (q (w 0x9f41e680b88263 0x18b205cc30f106e 0x6e4056413f81be 0x15e2056c153011a) (w 0xb406082530066 0xc5c2d381428067 0x2604097843700ae 0x53413683db1422)) (q (w 0x27c24f817c8183 0x16342d0820b0a2a 0x584114804d04be 0xca04fc3090296) (w 0x159a004c1770012 0x95a097c59111d2 0x6bc19980950466 0x10409740958992))) (q (q (w 0x173408580270b36 0x3440a385631192 0x3ae07582aa825f 0x1420a1c1bd00a1) (w 0x19ac03d808b0f9a 0x22e0a180f501de 0xc5c20c8a330009 0x35c05a82430132)) (q (w 0x20dc184895f005a 0x9f418688df061e 0x20340148570800b 0x684270834f1456) (w 0xf6c0ac409984d2 0x2644068029029a 0x684270834f1456 0x17240bf409984d2)))))) (q (q (q (q (q (w 0x9542fb82410472 0x8a4192830b0b1a 0x9a4100814b02c2 0x22dc2e58a8081df) (w 0x14fa0a2c3d307ae 0x93a0a3c30b094e 0x17dc336414f8562 0x15c1b7406780ce)) (q (w 0x67c0fe8a510cbe 0x170c18b82690342 0x15aa0acc1470f0e 0x56440681d10082) (w 0x9a403381470f0e 0x9a40a380670192 0xd441f406781a2 0xd12064c59d0616))) (q (q (w 0x1aea0a3c95f006a 0x9f418641598662 0xc5c184802082cb 0x96c0b640218636) (w 0x49e093891082db 0xc642d2841904ed 0xc6c3c3859b029e 0x104421383d90606)) (q (w 0x53e0a681a504ce 0x20da0b6c04d02d9 0x12c4d3417d84a6 0x12e0a5827d12ca) (w 0xee20bec17d061d 0x2242a6840b01c2 0x3861f4824501da 0x168c3cb83010095)))) (q (q (q (w 0x54049404b8296 0x24e1f48509080a 0x24a010c0210511 0x1f1c0d340938856) (w 0x782076c493091e 0xc3c18b8265005a 0x1fb41a389650fb2 0x21e20bfc27d0612)) (q (w 0xf5c3bc41818466 0x1c2c4be87328313 0x2532027c72d009e 0xfa4288851b0db6) (w 0x4c604081308327 0x18a20cdc015041d 0x54171419f802a 0x6be00a83268353))) (q (q (w 0xa0d8c01505f9 0x540c14003802a 0x2ae00a80aa8307 0x382047c015011d) (w 0x155a00ac511002a 0x24c02781dd0ab6 0x2754100863081c3 0x1c520dcc31d04d2)) (q (w 0x6e618e81b9144e 0x1cc438781a11031 0x6e60dc81bf8e36 0x6e400c89d50de9) (w 0xabc139885f037e 0x27435d41b98032 0x140c2ad851c837f 0x6e40c981be83c3))))) (q (q (q (q (w 0x1cda0dcc04f01c2 0x1cc40f0870f134a 0x24c02780e10372 0x6e60ec805081c3) (w 0xc409a40e181c2 0x78626c861683b3 0x4d20f1c32f00a1 0x127c1dd802f0be6)) (q (w 0x269c54681e4805f 0x80c23541e58296 0x1d0a0f7c4410366 0x1cc08841f18366) (w 0x446044811a80e7 0x3940a8851b00e5 0x6040cd4073848a 0x6061b081c08237))) (q (q (w 0x1c320cdc4c71431 0x1c0a0e0c63b003a 0x1c620fbc631003a 0x105448d41fb8032) (w 0x80e1f0805083fb 0x7f406880fb03c9 0x1c39286ff0d76 0x38437781fb0122)) (q (w 0x54408841e5809e 0x79431d857b03f7 0x40c0ed41e5809e 0x26e4134814b0cc2) (w 0x22a081c41b072e 0x22e35d815902a6 0x28cc0e980690c32 0x1cdc1ee870d02e6)))) (q (q (q (w 0x6438c82690282 0x50602780e10dde 0x1a450e83dd0e19 0x40c39b808b0c32) (w 0x13c377814101a2 0x1a637f81e501c2 0x1aea045c3af009d 0x7040b9808b069e)) (q (w 0x79403487190c76 0x7ea034c04f0032 0x1a4397408b8346 0x20403b866a80d3) (w 0x2061ba805080ef 0x276c03b838d0702 0x40e0ee801906be 0x19aa0a0c30914f1))) (q (q (w 0x5fc35540f581ea 0x6407086e70dca 0x5ce003814b009e 0x1441d485a50281) (w 0x1c38886b11336 0x5fe184814b0646 0x16940a0802f0d5d 0xc240a58323000e)) (q (w 0x29421a8419082a 0x244081817302fe 0x13c00c80e10296 0x1e54379402f80d2) (w 0x384184802f0206 0x1de2017c04f00d2 0xea409c827d08ce 0x266c2e6831b00a2))))))) (q (q (q (q (q (q (w 0x1adc384814b13a2 0x1bac37d80910206 0x38401786d30e3a 0x1a2017c069009e) (w 0x1bca048c02f0d8a 0xbc04889a507ba 0x1c22048c04f00d2 0xc2402783dd067a)) (q (w 0xbe017809100d2 0x18ba048c1fb0c5d 0xbc4be80910346 0x13c07080690206) (w 0x1d8c3ac863c8123 0x9ea070c04f04e6 0x1c1402883a902ca 0xabc4e780e1003a))) (q (q (w 0x26940fb826901b2 0x13c00c809100d2 0x7fc31240e1805e 0x26941ee862e8207) (w 0x26940708103075e 0xbc034804f0122 0x1c2419e808a8123 0x24431b8309003a)) (q (w 0xbe034804f005e 0x13e20984311199 0xa7201dc03b0431 0x143c0f740698202) (w 0x2462d7895e8117 0x38638d80930dc9 0x40635580930d79 0x50639b80930ddd)))) (q (q (q (w 0x1c6401d81f10d75 0x123c32d86f68077 0x1b84049870082e7 0x68e13e827882ff) (w 0x279c0238a1f00d1 0x2fc13e80f7063a 0x24c3944069817a 0x1e44f041d38dce)) (q (w 0x16f419f4079860e 0x2c35741db84b6 0x2792005c6b10d56 0x109426941dd844a) (w 0x64c37141e58942 0x12c400587190116 0x22e29688b68017 0xa540fa88b909a5))) (q (q (w 0x2c391851f0b42 0x7be0d986ba8017 0x1c640f781dd0ddd 0x22c21b41dd8962) (w 0x178c2d081f50a8a 0x33400581dd0a3e 0x2dc3f3400b8296 0x2c37f408b863a)) (q (w 0x1c3c04986e28017 0x2e0058140816f 0x135c02b80591229 0x24ac25d806f063e) (w 0x2e005814104be 0x250427c8a0d099d 0x6cc32480f908da 0x1bac35b822506ee))))) (q (q (q (q (w 0x1bec2a080cd0e2a 0x24c39840578016 0x2c02b80598dd6 0x74c50585448017) (w 0x124c24787110dce 0x1dc055400b8016 0x1b2c35f837710b6 0x10a40284057800e)) (q (w 0x1022055c5d100df 0x1f9c0f481990826 0x15c00540f9863a 0x89401d86fe8017) (w 0x52c37f403b8e32 0xc6c4cf879d0216 0x274405f80bd0fee 0x77636c821901a2))) (q (q (w 0x89422089b500a1 0x26d4263815483d3 0x8940ac815580a2 0x1c6401d873703ba) (w 0x2ac38c400b8016 0x7be0b589a083bb 0x1cbc0bb805308cd 0xec39b81e90e1a)) (q (w 0x2c0ee87190dde 0x21f420689588017 0x1e44058403b87d2 0x2c37f841b0296) (w 0x77437787250db2 0x78c4ff86188017 0x1cbc38c800b0e6e 0xc040d1400b8dfe)))) (q (q (q (w 0x25941578007060e 0xc5c0d1405384fa 0xd1c1a087d90426 0x1c0a5804b00a6) (w 0x12e13e8965055e 0x6c2a584db006d 0x6e18e80ed0f8e 0x16e445f8653088d)) (q (w 0xde21e882b0532 0x6e03c83a70035 0x1c9402581930d75 0x57437740538016) (w 0xb22029c6ff00a6 0x4cc12c861902a6 0x1cdc0ac85af0402 0x31c4f6803d0e4a))) (q (q (w 0x98a01ec14b020e 0x1c3424e805d0412 0x97c0e384d50402 0x52c01e80b1896e) (w 0x12c35d851b00ee 0x167a01ec72f0e4a 0x19ac01f856b12ce 0x1c9436c870d0262)) (q (w 0xbc4059810a807f 0x167c4f8889d04fe 0x15ac530883d0b1e 0x10f402480370022) (w 0x12c0a586d9007e 0x4605e80bf0e4a 0xde183826502c1 0x52c01b80b10021)))))) (q (q (q (q (q (w 0x1aec28d803d0e5e 0x14c0a087250096 0x19aa008c6ff0016 0x50a01bc8e3110e) (w 0x41c30c80c702a6 0x20fc397403d8292 0x73201fc7251056 0x67412d81610532)) (q (w 0xf405e856b007e 0x5640a58a2114fa 0x4451a87370db2 0x1bfc02981410016) (w 0x1e2c0b188808017 0x27400540119152 0x14ac43781ee807b 0x42a01fc3050a2a))) (q (q (w 0x1843f685a3043e 0x5ac12c82130392 0xabc41b82b702c2 0x2c184802f0a26) (w 0xfc10240538296 0x2ac375816114c2 0x894029800b0612 0xf402b81d301c2)) (q (w 0x2f404f826e807f 0x86430e85a3062e 0x13405287ed0612 0x27c38a40538296) (w 0x8a02bc0a50d96 0x1af40d9851b00ee 0x15c1128155044a 0x14c2d7851502d6)))) (q (q (q (w 0x13418a823504b2 0x52c3f680a502c2 0x2c01e803f0612 0xfe10489bc8047) (w 0x8d404e811f0b5d 0x2940b0804d0096 0x2c184814b0fda 0x5ac01f40238046)) (q (w 0x1bd405586e08097 0xe2c040866a809b 0x14e104835f0262 0x80c029897d0de5) (w 0x1ab4305851b010e 0x9d2029c309107a 0x2744068831b0212 0xc24029827d106e))) (q (q (w 0x2c01186fb014a 0x64c03486ac80a7 0x1b0c370817f009a 0x13602980230dee) (w 0x1b8418781930d59 0x134029800b0046 0x5fc36280588047 0x13601e80230016)) (q (w 0x5b2029c3091075 0x1b4c37d80f10296 0x29402680230016 0x8e4048404d8016) (w 0x14c082811f03a2 0x9a4010883f03ae 0x13401e859d0612 0xda010c00b0046))))) (q (q (q (q (w 0x29401040238406 0x8631b800b8016 0x18ac01bc06f01e5 0x18b2026c00b007b) (w 0x8940ad40538016 0x18bc4be863680af 0x18da02bc00b00ae 0x1a6005862f0f2a)) (q (w 0x201421984b1102d 0x5e409a83d703ca 0x127c1dd8447128a 0x2c0dd8633087a) (w 0x1274025406f8a16 0x18bc18487e3105a 0x434261863d00de 0x13402b863100a6))) (q (q (w 0x1a2025c00b0c6e 0x2e202bc4430612 0x12c31280570c66 0x2c31d804d0016) (w 0x2c500863a8097 0x88c22640578042 0x18bc23b844106be 0x18ec0258a2500ae)) (q (w 0xdac0ed40578016 0x17dc08f80d70b5e 0x157c067813b009e 0x144c134895f0612) (w 0x6ec157859d0c66 0x18c402984c30c7a 0x84026863b00ae 0x13e005804b005e)))) (q (q (q (w 0x18ec02780050c49 0x18cc06c80530096 0x160058021009a 0xa7c002400b81be) (w 0xddc11280f88043 0x1bd400580210d5a 0x8ec35d400b82fe 0x2c03280048043)) (q (w 0x6d402d846e8017 0x6cc072807e8097 0x22435582450a1e 0x842026c005044a) (w 0xddc061828f06c2 0x14026804f844a 0x14e0398004809b 0x74010c0210d6d))) (q (q (w 0x66c00b4057800a 0x1fc141819f0002 0x15c12281b30a1e 0x5e11280050112) (w 0x89400b81f1037d 0x5e22b800b009a 0x2400280ff0171 0x1407f8837061e)) (q (w 0xa6c121829c8013 0x1bba026c00501fe 0x8f42a584130892 0x3b402683010116) (w 0x31c03c87ab008e 0xc7413e84570e9a 0x162023c09d002e 0x1bbc026c3090f2a)))))))) (q (q (q (q (q (q (w 0x14027801d0dc6 0xc540508370809f 0x2439b815502a2 0x115c289804f0bf6) (w 0x1400b82af005e 0x1cfc023804f844a 0x5c112804f063a 0x312005c4570016)) (q (w 0xa6c016800501fe 0x169200bc27d053a 0x1e1c20c84150272 0x119c184817d002e) (w 0x1407f80d90172 0x1c44004402d84fa 0xb2004c00b0e32 0xb600280df0bf6))) (q (q (w 0x16845288063026d 0x1d34012831701a6 0x3fc06c80c701ba 0x9613e8965000a) (w 0x94023c15106e1 0x10f415780050a26 0x704017827d08ce 0x2401680258e4a)) (q (w 0x2da004c00501fe 0x24002801d009a 0x7401080090dde 0x274004c053000a) (w 0x1407f80248043 0x2c01087190d76 0x3dc00d402580a6 0x94372800904fa)))) (q (q (q (w 0x1cc35d40098016 0x2600280210012 0xbc28980e7008d 0x6e004800b800a) (w 0x2400d80150009 0x2e0c9800a8013 0x140a8886d0e9d 0xbc00485130386)) (q (w 0x251c52785de802b 0x5ac08c8033015e 0x29ac3ec86090dc6 0x3fc184830f0822) (w 0x594052800b000a 0x1541ff401b8012 0x28cc3fb80b5038a 0x90c0b885c30832))) (q (q (w 0xc3c4e38787002e 0x1407f82890612 0x2413e88df02ca 0x2405281c30036) (w 0x5e0178513002a 0x2400282ef03fd 0x1406f8015002e 0x48c3e640098016)) (q (w 0x39428d81208017 0x16004800502a2 0x2342004c9050ddd 0xc7429180cd05f6) (w 0x57431d4015800a 0x27f200bc009003a 0x14145876105b2 0x27dc27888ba8037))))) (q (q (q (q (w 0x8243dc891d086a 0x3ec083802706be 0x157c00b87370296 0x18ec00480d10a26) (w 0x860028187003a 0x61c0108a4b0e31 0x51408e4021800a 0x5ac18d88d1069e)) (q (w 0xbac01388210632 0x7b417f823f0402 0x344010883f04d2 0x1c9436c8513055e) (w 0x2400e863b0296 0x81a004c0050e5e 0x6440e689fd0332 0xbfc11b800502d6))) (q (q (w 0x6c123883f04d2 0x1cbc00486bb0516 0x18ec0a580170e6e 0x2637f8005003a) (w 0x26a00bc247031d 0x261ee80050012 0x18c200dc005078d 0x7431b89cb041a)) (q (w 0x46a010c0090a4e 0x54c14680eb010e 0x127431b89810bf2 0x1ee427c803f1356) (w 0x18b40028209030e 0x78c3184025803a 0x1c0a780990bf2 0x18ac3168633055e)))) (q (q (q (w 0x24010863d0126 0x8600e80250c6e 0x29e2012c25103f1 0x35411485a504aa) (w 0x241c14283e70c6a 0x1c8c08580270f3a 0x1c0a589a71192 0x140688319055e)) (q (w 0x1427c81e6805b 0x61c104803f0f72 0x14012402f800a 0xce48286ea804b) (w 0x38426484770019 0x40c6834f0362 0x8fc0ef834302d6 0x1ea41a382ff06e6))) (q (q (w 0x36002803304d2 0x5fc29389cb0de9 0x340a5820d0012 0xbc15781ed0066) (w 0x1ba2006c02101fe 0xf9c406865f01aa 0xabc00385c10ace 0x29fc2cd403f81a2)) (q (w 0x9c51081a5007e 0x24068845f0b9a 0x1bec53f8066808f 0x52c00482af000e) (w 0xbc010800d008e 0x8600e8624801b 0x1422180170205 0x74482862a808f)))))) (q (q (q (q (q (w 0x860068020809b 0x9a441f80e30399 0x11c34e81990256 0x1400481bb0516) (w 0x14e11881b0809f 0x20fc39183030ef2 0x364075812b0192 0x18cc004828b008e)) (q (w 0x13c0638319000a 0x18dc261810d0c7a 0x240af801d0c62 0x841f9813f000a) (w 0x1aaa00ec04d001a 0x1ada010c00d120a 0x24359800701de 0x1ab4010802f000a))) (q (q (w 0x5a010c00d003a 0x1c8c3c04017800a 0x4ac50d887b0192 0x241437086bf0dca) (w 0x140d3815f0012 0xc0c02985ae805f 0x324378883f028e 0xbc482803504d2)) (q (w 0x5c07f80090066 0x1414580eb034e 0xbe006801d0042 0x1414581b7039d) (w 0x226c0a980228067 0x8dc17f816104b2 0x6c4019866b0322 0x57428d81af0e62)))) (q (q (q (w 0xce002828b01d6 0x1b2c4dc800f0b5d 0x3bc0a38303069a 0x29fc0198269107e) (w 0x2401a81a502be 0x740108017005e 0x1bd2007c005001a 0xa1c0e6401d825a)) (q (w 0xbfc181823702d6 0x1bec134883f028e 0x6940078a7f003a 0x5c145815f006a) (w 0x24017800d0042 0x2002004c3dd000a 0x1413581490176 0x1c403d866a801b))) (q (q (w 0x228412581b0801f 0x29a4028808d06ea 0x140a9801f001e 0x7600281f8802f) (w 0x5ea010c005046d 0x14145402f800a 0x11e00282ce8067 0xb6a026c005044d)) (q (w 0x142cc404f800a 0x15600288d080a7 0x24d202bc005120d 0x1406d405b800a) (w 0x1a600281a880c7 0xcb2037c00505e5 0x140d84071800a 0x1de002834280e7))))) (q (q (q (q (w 0x4f203cc00506f5 0x14110407b800a 0x206002818a80ff 0x7a001c0050005) (w 0x141c7401f800a 0x23600282488117 0x7ca048c0050305 0x1404b409b800a)) (q (w 0x2760028184812f 0x91a01ac0050069 0x140b4409f800a 0x29600281288143) (w 0x23a03ec00500f9 0x1414b408f800a 0x1600280ee8157 0x2be43680dd0229))) (q (q (w 0x196316806502fd 0x1baa057c151015d 0xdc37040b1806e 0x2d604e801c8167) (w 0x4624f820b0021 0x232400a89cf0199 0x4403d4015814e 0x46004831d0dc6)) (q (w 0xc74008814b0029 0x1c01b86ab0dce 0x460c980b30162 0x44371898f0ddd) (w 0x275c008c0090162 0x560088a5500f6 0x20c3a485cf07bd 0x21ac24784bd06fe)))) (q (q (q (w 0x149c20d843d0e7a 0x29e0048709006f 0x143c055807d0cd5 0x23438a86b7012e) (w 0x27c0dd82c080fb 0x18940d9850f0066 0x1ec053807d0c62 0x280a03ec0150022)) (q (w 0x1a404bc09f035a 0x1f40ae8010814f 0x440ae807a80fb 0x7540cb88028157) (w 0x149c20d86af006e 0x17a01bc00913ae 0x149c04183ab034a 0xd401b405f8836))) (w 0x364008817300be 0x17a01bc0ab00fa 0x52c00889c502e6 0xde055807d006e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17047003262),(1,140202631970961),(2,309519165886895822622431715353),(3,1491011),(4,229),(5,932333094198976648),(6,34155733369723690911145990),(7,9799082121),(8,1040470),(9,1044961571749560453),(10,8523620407),(11,9408839391070236319879),(12,2040039),(13,1228947),(14,12349489316),(15,1148539961508782225),(16,12617924772),(17,96767761858705),(18,12349374611),(19,17593863946245),(22,4612194978517433638937),(23,1315075283132653572),(25,1499315),(26,1499169),(27,8523743329),(28,549493036112060435),(29,139653480636542),(30,10201251864),(31,119989097577941292223086596),(32,47832446869511),(33,2576175541549400078894363407040573),(35,17114259609),(36,463926289104052231),(37,74357498236005664347447336),(38,12349489325),(39,15235219620),(40,206),(41,1787960941527588882),(42,4575269945379467411500),(43,297249121486553092),(44,8456634454),(45,297250221199507460),(46,56631426015279),(49,1026874047126118425),(50,8456503320),(51,309519165886850775080547721241),(52,12349489326),(53,9740317738225044078596),(55,1026922426577371176),(56,101163459289189),(57,17114185900),(59,16577429688),(60,14161477796),(61,1015832),(63,16711622839),(64,16711622809),(67,9731907624),(68,10268778536),(69,16577396900),(70,12416393256),(71,140200551571589),(72,16845832366),(73,2089175),(74,1148544910317723688),(75,100617059221544),(76,2292174759634386173800774067626008),(77,16845865144),(78,11074052136),(79,12416639016),(80,12617965721),(81,20937876514619370596279745961473179689),(82,824242852837859369),(83,828762948696719400),(84,16845348972),(85,8523841633),(86,936843839980765224),(87,1507481),(88,917590),(90,101167016222760),(91,125352782102614),(96,508962839495893009),(100,824227458869207081),(106,47834259382294),(108,548888),(110,10268893316),(112,126452293746774),(116,38085258954455229361668140),(122,100615448576132),(125,463918594066161671),(128,100064014549046),(135,140203236507823),(136,101165808427048),(146,1148555359436914878),(147,122105418738543344583229472),(151,20771479608898642299811419318967803921),(154,3911115110478942609412),(159,14362083352),(160,8456732758),(164,436871705521192977),(167,309517049934625056152720056337),(176,53330340872217),(179,572025879065714767),(183,463926289976598566),(191,8456503382),(192,113809722318981),(196,18777495616067495222860172621615841324),(202,1026915284114505769),(210,68722496970784),(213,262474118076966323544475885574),(220,1761433),(222,9408771827179080302737),(227,56631627210784),(229,2056388),(233,8456593494),(234,68727664844845),(236,3911115110478942609445),(240,74958714018894322122629161),(241,17114652817),(245,279807395833728110513388732462),(246,1116994424628510761),(256,53330475089945),(257,1712273),(261,8389492795),(269,62127776047141),(274,15638257704),(312,1117020816129425449),(320,32038969469258818404950038),(373,33539064520726),(380,3763487110844574400551),(396,53332421566486),(407,140203236384913),(438,1468220762757849094),(462,55617339782623201728381015),(473,463926292258414633),(477,563012082741321796),(492,53331481591825),(518,1720453),(559,30239724142614),(569,391847256132943897),(584,217711691284512),(587,17614238573116594006839822205619388460),(620,508966138030661649),(653,1499283),(690,1751958533056086060),(692,314474553079719074496292274222),(693,1823994134176776196),(697,3252489),(699,3350793),(705,7584178217),(717,1783483730447679532),(719,1819512527466643500),(725,69827377455136),(727,38085074311363111413989420),(737,3318087),(742,68723436609568),(746,87971199107205),(763,26391030702085),(783,140204377366648),(794,7181320242),(806,436883251869720593),(807,2048766033420227578026672261546020),(810,62126567981073),(815,47833453633555),(821,9798992004),(852,55531914371117),(913,62128917159968),(938,84122774044758),(939,2056325),(941,508963389520404559),(957,2804215865172004241414),(992,90712930852902),(1003,563012082606932016),(1012,1026920778988101686),(1024,436871705521209361),(1030,47832447107091),(1040,247720521641435143),(1054,62126433706001),(1055,62126433837088),(1067,1153061707239112815),(1083,1040432681274720431),(1130,463926291654434857),(1143,563012082607079492),(1144,15301746755),(1145,572025879736918076),(1146,572024230469533743),(1157,2292162378722577750530310229311524),(1159,100615448461408),(1167,59380540940324),(1168,463924644199129120),(1170,59380540940356),(1182,454889953395154949),(1186,8389492827),(1191,463901001410486308),(1211,463924093772226582),(1212,563012083211083824),(1216,62129655521297),(1229,53332421566496),(1230,8388976672),(1235,53327991848980),(1238,508963389318815791),(1248,9445881521099733852350),(1262,62129655373872),(1263,1148555360443424943),(1276,1143998428126150782),(1287,572024230469533775),(1291,932341890627543176),(1296,391835709717291015),(1301,463901001410486280),(1308,3800452665381587591193),(1311,216195324652494865),(1329,69825095983126),(1334,3579060193706555678737),(1337,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737106 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c32026c04d0329 0x2514021405f8012 0x106c021ca0f11e6 0x1f624f80d90a4e) (w 0xe7403488770e05 0x106c357806f0066 0x23c4021406f8012 0x2424f85270836)) (q (w 0x4400a806f0087 0x1aba037c0ab006e 0x20e004862f014a 0x1c14002407d80fa) (w 0x1f402180090d8e 0xdc008806f002a 0xde37d80158156 0x29a021c0150dfd))) (q (q (w 0xcc04f80b5121e 0xf94327406f802a 0x14c0ba893d09ce 0xe408340538ad6) (w 0x59c02980cb07ce 0x4fc51086c3087a 0x29cc2cd859f07e6 0x1bdc379852703aa)) (q (w 0x5435680350b56 0xfa01cc0090022 0xfe0688821004e 0x34453182eb0ad1) (w 0x283c36183f3027e 0x4424f88f511e6 0x149c00a86f3006e 0x6aa029c0090086)))) (q (q (q (w 0xd40b581cd1442 0x9a401c80c90416 0x1ab4019806f0042 0x23cc47a82ff00a6) (w 0x1bdc00883f3027e 0x10c01b849f0a4e 0x4600480150de6 0x1a428d80f5012d)) (q (w 0x5604f8033016a 0x76004804d0039 0xbe2b28587005d 0x44201bc08d015d) (w 0xdc3174039811a 0xb437940438012 0x2dc02f80430e12 0x10e00880090d5e))) (q (q (w 0x23431580930c79 0x1e4206404d8022 0x22408b8755013a 0x1be008814080a7) (w 0x86c03ec3a10269 0x242c0f5802f124a 0xa0401383170e5e 0x52c18c81c71242)) (q (w 0x1bfc0688725087a 0x10c003806f0d76 0x134029406f80f6 0xac09a404d807a) (w 0x23bc39189450ef6 0x1240e980b1093e 0x4421e814b1242 0x5fc021804d00de))))) (q (q (q (q (w 0xc6c326402b8022 0x10d44ce84968093 0x17340e3892107b2 0xdc31b404d887a) (w 0xbc1eb821a80a7 0x18ca04bc031026a 0x25141058097006e 0x1d6c477891f135a)) (q (w 0x19421e8053093e 0x44015804300de 0x1360a6804c80a7 0x1adc3f489810c05) (w 0x194004803902ae 0x44029862500de 0x1b42b984908073 0xa141f38635009a))) (q (q (w 0x71c085802700ae 0x3ec068814b134e 0x14e00386fb009b 0x82c017830b0a7d) (w 0x26b401886f7093e 0x14c24f88ef123e 0xbe003804d087a 0x247c391894503b1)) (q (w 0x248435b849f11de 0xbc359814b087a 0x1bc01c802f0d5a 0xae00a802b0086) (w 0x1bc4015803b0e35 0x12c335402f8022 0x224112840d022e 0x22c03c804f011a)))) (q (q (q (w 0xac38d8001004a 0x6008863d011a 0x1cdc380802d0e61 0x1af401780010022) (w 0x2b403940018022 0x960438203012a 0xbe01280c10bf1 0xe601580370c61)) (q (w 0xdc31b802f00c9 0xbe008802b0072 0x401780370c49 0x87418b8054805f) (w 0x260432a883d093e 0x94304804900b2 0x2dc0e9814b0126 0xac07080090022))) (q (q (w 0x1aac017817f0022 0xde00880010126 0x1c6437a802d0e29 0x203406a82f88073) (w 0x10402b83e70cbe 0x269c085802708e6 0x182a013c0d10296 0x1bfc37b812f004a)) (q (w 0xe401386fb000e 0x943014027800e 0x1adc3f486ad1302 0x9c35886bb0012) (w 0xbc00080370056 0x277c0284001802a 0x76448f40158396 0x9624f83bb0eb6)))))) (q (q (q (q (q (w 0x19aa013c0110e61 0x175408980750036 0x604028401b82a2 0x6c30a80dd0057) (w 0x18dc38e86eb029e 0x1cbc00080d90126 0x1adc0088065004e 0xde04080ae805f)) (q (w 0x9e0138047005d 0x16bc01082390f81 0x9e01386368043 0x117c01f81a50b35) (w 0x18c068814b0b9a 0x16a017c0090002 0x52440082670bee 0xbc39740398002))) (q (q (w 0x9c37d871d0d6e 0xbfc1818020805f 0x8c12c8201068e 0xe428d861502a6) (w 0x1cbc0a581a51442 0xabc03186d30e3a 0x4013802f0066 0x8637d80090022)) (q (w 0x1a400e83610029 0x1fc000850b0066 0x440dc863c802b 0x186c01589f8803b) (w 0x1bc403d814f0036 0x44394863d003a 0xb439b401d8002 0x44010801d00c6)))) (q (q (q (w 0x1c0435e80090002 0x49a00ec011000e 0x17142e1857700d6 0xecc014804506da) (w 0x253c0b78a2b11aa 0x405b81d30342 0x1822011c0090022 0x1ec24f84d903c6)) (q (w 0x40405b802301c2 0x44000809304d2 0x4c06e40238012 0x183c009c01b010a) (w 0x24000863104e2 0x1d5c0478124804f 0x6c02880dd085a 0x18bc0f680708037))) (q (q (w 0x53c04980270036 0x1c2c1807b0132 0x24000851300ca 0x4403280230022) (w 0x9419786b08037 0x25141eb860300a2 0x1abc3f487d709b2 0x8c03d85830036)) (q (w 0x74010826900ca 0x6e00880090002 0x127c138801303c1 0x4e00480010e16) (w 0x187c26380a90a9d 0x1c2c24f855f00a2 0x1ec00980090a0e 0x2a009c037027e))))) (q (q (q (q (w 0x54c001801f001e 0x17e2001c051085a 0x24317849f1302 0x4fc009807b0006) (w 0x74010801b0126 0x26c03b89c08017 0x157c17f831500a2 0x7b413481610402)) (q (w 0x3e00080ff0a26 0x3c0bf80670dfd 0x440008583000e 0x1aec0028100801f) (w 0x1c2c1800f0d5a 0x3f2007c0110002 0x6f450b801f002e 0x54c1018051085a))) (q (q (w 0xfcc07f86190027 0x18c1348345062a 0x18400080090296 0x9a40d08a3f03a2) (w 0x1ccc00c87190002 0x104c42b845c802f 0xd1451c843d062a 0x18c0a582690342)) (q (w 0x153a00dc0090002 0x14408784c70122 0x6c38b85070c3e 0x3fc38581ed0abe) (w 0x240008021001e 0x6940c484388037 0x4a00fc0010c22 0xd1418a83f301fe)))) (q (q (q (w 0x240a5806304d2 0xc6c030801f0002 0x25dc1a28a3f03a2 0x173400382690342) (w 0x18c068814b1336 0x18a003c0090002 0x4e004800114da 0x1c00980030c1d)) (q (w 0x3c00b801b0032 0x1e0058021003a 0x1f5c4a2803100f9 0x1d6c24f83bb123e) (w 0x2842c1862f007a 0x9a403d834705fe 0x400480350042 0x277412080e88027))) (q (q (w 0xd1424f830309aa 0x1ec041883f034a 0xabc01082690026 0x4008800b006a) (w 0x1ca400287368017 0x400880630dba 0x2c01087010012 0x18c0bf40138022)) (q (w 0x5e00880010012 0x10f40e386a90b5d 0x186200dc01105d2 0x6c38c800d03c6) (w 0xd14157805f0dfe 0x288441f858304d2 0x23c4009800f006a 0x40058021002e))))))) (q (q (q (w 0x28c379400d8012 0x160c15780050192 0x20fc134834505d2 0x440008017006a) (w 0x3c478800d0012 0x24009800b0042 0x1bfc00386ba800b 0x4c0028733002a)) (q (w 0xc2c02e85ae801b 0x10f441f834505d2 0x1abc35c80190d62 0x9a40a580070d66) (w 0x8400680050016 0x1e00480010022 0x6840018a3f0c15 0x1bf435680190dea))) (q (q (w 0x4c0058269000e 0xe0008021000a 0xc2c2d7824112f1 0x1c2c41f834505d2) (w 0x3400282690e42 0x401a82af0042 0x4c00a80090022 0x6)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h108 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737106 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R Z1059 u5 5) 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3901⟩,⟨(R u100 Z183 100),(R u57 Z1245 57),(R u100 Z2687 100),Z4028⟩,⟨Z566,(R u32 Z1501 32),(R u121 Z3027 121),(R Z4140 u112 112)⟩,⟨Z920,Z1817,Z3424,Z920⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1104 85),Z2399,Z3922⟩,⟨Z391,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2765,Z4047⟩,⟨(R u79 Z656 79),Z1566,(R (R Z3102 u108 108) u122 122),Z4156⟩,⟨Z945,(R u37 Z1906 37),Z3525,Z945⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),(R u121 Z2516 121),Z3982⟩,⟨(R (R Z481 u14 14) u42 42),Z1389,Z2829,Z4084⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3211,(R u79 Z774 79)⟩,⟨Z988,(R u101 Z1987 101),Z3645,Z988⟩⟩,⟨⟨Z141,(R u32 Z1193 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4008⟩,⟨Z542,(R Z1442 u96 96),(R u57 Z2926 57),(R Z4124 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 (R u100 Z1753 100) 106),Z3317,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1026,(R u100 Z2044 100),Z3769,Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1066 85),(R Z2219 u108 108),Z3908⟩,⟨(R u100 Z187 100),Z1256,(R Z2695 u120 120),(R Z4032 u126 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1513 32),(R u121 Z3037 121),(R Z4144 u120 120)⟩,⟨Z925,(R (R u100 Z1866 100) u108 108),Z3491,Z925⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1108 85),(R u79 Z2426 79),Z3927⟩,⟨Z403,(R (R Z1338 u74 74) u122 122),Z2770,Z4052⟩,⟨(R u79 Z755 79),Z1592,(R u57 Z3111 57),Z4160⟩,⟨Z959,Z1958,Z3598,Z959⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3986⟩,⟨Z515,Z1393,Z2850,Z4088⟩,⟨Z795,Z1659,(R (R (R Z3234 u59 59) u64 64) u191 191),Z795⟩,⟨Z995,(R u101 Z1998 101),Z3663,Z995⟩⟩,⟨⟨Z158,(R u32 Z1200 32),Z2641,(R Z4013 u126 126)⟩,⟨Z546,(R u21 Z1449 21),(R u121 Z2935 121),Z4128⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z3322,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1032,(R u121 (R u106 Z2093 106) 121),Z3823,Z1032⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u37 Z2290 37),Z3912⟩,⟨(R (R Z296 u69 69) u102 102),(R u121 Z1274 121),(R u37 (R u21 Z2719 21) 37),Z4037⟩,⟨(R Z612 u74 74),(R u78 Z1532 78),(R u121 Z3041 121),Z4148⟩,⟨Z929,(R (R u100 Z1870 100) u108 108),Z3501,Z929⟩⟩,⟨⟨(R u1 Z45 1),Z1129,Z2444,Z3933⟩,⟨(R u1 Z408 1),Z1358,Z2806,Z4058⟩,⟨(R u79 Z762 79),(R u79 Z1598 79),Z3129,(R Z4164 u120 120)⟩,⟨Z970,(R u37 Z1969 37),Z3613,Z970⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R Z2591 u122 122),Z3992⟩,⟨Z522,Z1428,Z2863,Z4094⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 (R u1 Z1678 1) 37),Z3259,(R u79 (R u78 Z804 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,Z3689,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u100 Z174 100),Z1214,Z2645,Z4017⟩,⟨(R u79 Z551 79),(R u21 Z1462 21),(R u121 Z2939 121),Z4132⟩,⟨Z897,(R u100 Z1796 100),Z3351,Z897⟩,⟨Z1040,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3866,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),Z2387,(R Z3916 u126 126)⟩,⟨(R u79 Z344 79),Z1305,(R u101 (R u85 Z2745 85) 101),Z4043⟩,⟨(R Z616 u108 108),(R u32 Z1557 32),Z3087,(R Z4152 u126 126)⟩,⟨Z936,(R u37 Z1880 37),Z3519,Z936⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3937⟩,⟨(R u65 Z447 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2814,Z4062⟩,⟨(R u79 Z770 79),(R u32 Z1614 32),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u79 Z770 79)⟩,⟨Z980,(R u37 Z1974 37),Z3639,Z980⟩⟩,⟨⟨(R u65 Z128 65),Z1182,Z2613,(R Z4000 u112 112)⟩,⟨(R Z534 u15 15),Z1435,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4099 u126 126)⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z3263,Z830⟩,⟨Z1020,Z2026,Z3694,Z1020⟩⟩,⟨⟨Z178,(R (R Z1232 u96 96) u120 120),Z2677,Z4024⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),(R u121 Z2943 121),(R Z4136 u112 112)⟩,⟨Z903,(R u100 Z1800 100),Z3412,Z903⟩,⟨(R u21 Z1049 21),Z2188,Z3895,(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1060 85),Z2214,Z3902⟩,⟨Z184,(R u57 Z1248 57),Z2688,Z4029⟩,⟨Z567,(R u32 Z1504 32),(R u121 Z3028 121),Z4141⟩,⟨Z921,(R u100 Z1847 100),Z3425,Z921⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1105 85),(R Z2404 u15 15),Z3923⟩,⟨Z400,Z1316,Z2766,(R Z4048 u126 126)⟩,⟨(R u110 (R u78 Z706 78) 110),Z1571,(R (R Z3104 u108 108) u122 122),Z4157⟩,⟨Z954,(R u37 Z1908 37),Z3546,Z954⟩⟩,⟨⟨(R u1 Z91 1),(R Z1154 u151 151),Z2541,Z3983⟩,⟨(R (R Z482 u14 14) u42 42),Z1390,Z2830,(R Z4085 u112 112)⟩,⟨(R u79 Z775 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z3227,(R u79 Z775 79)⟩,⟨Z989,(R u101 Z1995 101),Z3649,Z989⟩⟩,⟨⟨Z146,(R u32 Z1196 32),Z2630,(R Z4009 u120 120)⟩,⟨(R u79 Z543 79),(R Z1443 u96 96),(R u57 Z2927 57),Z4125⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1754 100),Z3318,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1027,Z2064,Z3817,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1068 85),(R Z2220 u108 108),(R Z3909 u112 112)⟩,⟨(R u78 Z284 78),(R u121 Z1265 121),Z2700,Z4033⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1515 32),(R u121 Z3038 121),Z4145⟩,⟨Z926,(R u100 Z1867 100),Z3495,Z926⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1109 85),(R u79 Z2427 79),Z3930⟩,⟨Z404,(R (R Z1339 u74 74) u122 122),Z2771,Z4055⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),(R u57 Z3112 57),Z4161⟩,⟨Z962,(R u37 Z1959 37),Z3602,Z962⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3989⟩,⟨Z516,Z1422,Z2852,Z4089⟩,⟨(R u32 Z796 32),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u32 Z796 32)⟩,⟨Z1001,(R u101 Z1999 101),Z3665,Z1001⟩⟩,⟨⟨(R Z163 u36 36),Z1201,Z2642,(R Z4014 u126 126)⟩,⟨Z547,(R u21 Z1452 21),(R u121 Z2936 121),(R Z4129 u120 120)⟩,⟨Z883,Z1785,Z3325,Z883⟩,⟨Z1033,(R u121 (R u106 Z2100 106) 121),Z3824,Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),Z2382,Z3913⟩,⟨(R u79 Z331 79),(R u121 Z1277 121),(R u37 (R u21 Z2720 21) 37),Z4040⟩,⟨(R (R Z613 u74 74) u108 108),(R u78 Z1543 78),Z3052,Z4149⟩,⟨Z930,(R u37 Z1875 37),Z3505,Z930⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1130 21),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3934⟩,⟨(R u1 Z414 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2811,Z4059⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),(R u121 Z3144 121),(R Z4165 u126 126)⟩,⟨Z971,(R u37 Z1970 37),Z3632,Z971⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),(R Z2592 u122 122),Z3997⟩,⟨Z528,Z1429,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4095 u120 120)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1692 65) 101),Z3260,(R u79 (R u78 Z805 78) 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2019,Z3690,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z175,Z1220,Z2646,Z4018⟩,⟨Z554,(R u85 Z1475 85),(R u121 Z2940 121),(R Z4133 u112 112)⟩,⟨Z898,(R u100 Z1797 100),Z3353,Z898⟩,⟨Z1041,Z2170,Z3868,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),Z2388,Z3917⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨(R (R Z617 u74 74) u108 108),(R u32 Z1558 32),Z3096,Z4153⟩,⟨Z941,(R u37 (R Z1888 u5 5) 37),Z3521,Z941⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1141 21),Z2488,(R Z3938 u126 126)⟩,⟨(R Z455 u74 74),Z1373,Z2815,(R Z4063 u126 126)⟩,⟨(R u79 Z771 79),(R u32 Z1620 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z771 79)⟩,⟨Z982,(R Z1983 u167 167),Z3641,Z982⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1187 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4001⟩,⟨(R Z538 u15 15),Z1436,(R u57 Z2923 57),(R Z4100 u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1021,Z2031,Z3750,Z1021⟩⟩,⟨⟨(R u100 Z180 100),Z1235,(R u100 Z2681 100),(R Z4025 u112 112)⟩,⟨Z558,(R u85 Z1493 85),(R u121 Z2944 121),(R (R Z4137 u112 112) u120 120)⟩,⟨Z904,(R u100 Z1801 100),Z3415,Z904⟩,⟨(R u21 Z1050 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3898,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1062 85),(R Z2217 u108 108),Z3904⟩,⟨(R u100 Z185 100),(R u57 Z1251 57),(R u100 Z2689 100),(R Z4030 u120 120)⟩,⟨Z576,Z1507,(R u121 Z3029 121),Z4142⟩,⟨Z923,(R u100 Z1854 100),Z3475,Z923⟩⟩,⟨⟨Z35,(R u85 Z1106 85),(R Z2408 u15 15),Z3924⟩,⟨Z401,(R Z1336 u122 122),Z2767,Z4049⟩,⟨(R u110 (R u78 Z707 78) 110),(R Z1579 u15 15),Z3105,(R Z4158 u126 126)⟩,⟨Z956,(R u37 Z1911 37),Z3557,Z956⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3984⟩,⟨(R (R Z484 u14 14) u42 42),Z1391,Z2832,(R Z4086 u112 112)⟩,⟨Z777,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),Z777⟩,⟨Z990,(R u101 Z1996 101),Z3651,Z990⟩⟩,⟨⟨Z149,(R u32 Z1197 32),Z2636,(R Z4010 u120 120)⟩,⟨(R u79 Z544 79),(R Z1445 u96 96),(R u57 Z2928 57),Z4126⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1758 106),Z3319,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1028,(R u57 Z2076 57),Z3820,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1073 85),(R Z2221 u108 108),Z3910⟩,⟨(R u78 Z287 78),(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),Z4034⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1518,(R u121 Z3039 121),(R Z4146 u126 126)⟩,⟨Z927,(R (R u100 Z1868 100) u108 108),Z3496,Z927⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R u79 Z2428 79),(R Z3931 u112 112)⟩,⟨Z405,(R (R Z1340 u74 74) u122 122),Z2778,(R Z4056 u112 112)⟩,⟨(R u79 Z757 79),(R u79 Z1596 79),(R u57 Z3117 57),(R Z4162 u120 120)⟩,⟨Z967,(R u37 Z1960 37),Z3608,Z967⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),(R Z2588 u122 122),Z3990⟩,⟨Z520,Z1423,(R Z2855 u120 120),Z4091⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1672 1) 37),Z3245,(R u32 Z797 32)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3668,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1202 32),Z2643,Z4015⟩,⟨Z548,(R u21 Z1456 21),(R u121 Z2937 121),Z4130⟩,⟨Z894,(R Z1787 u36 36),Z3327,Z894⟩,⟨Z1038,(R u121 Z2106 121),Z3825,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),Z2383,(R Z3914 u120 120)⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R u101 (R u85 Z2736 85) 101),(R Z4041 u112 112)⟩,⟨(R (R Z614 u74 74) u108 108),Z1553,Z3083,(R Z4150 u120 120)⟩,⟨Z932,(R u37 Z1876 37),Z3506,Z932⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3935⟩,⟨(R u1 Z415 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2812,Z4060⟩,⟨(R u79 Z767 79),(R Z1601 u96 96),(R (R Z3155 u109 109) u126 126),Z4166⟩,⟨Z972,(R u37 Z1971 37),Z3633,Z972⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R Z2593 u122 122),Z3998⟩,⟨Z532,Z1430,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4097⟩,⟨(R u79 Z808 79),(R u101 (R u65 Z1698 65) 101),Z3261,(R u79 Z808 79)⟩,⟨Z1016,Z2020,Z3691,Z1016⟩⟩,⟨⟨(R u100 Z176 100),(R Z1229 u96 96),Z2675,Z4020⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),(R u121 Z2941 121),(R Z4134 u112 112)⟩,⟨Z899,(R u100 Z1798 100),Z3357,Z899⟩,⟨(R u21 Z1044 21),Z2183,Z3870,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),Z2390,Z3920⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2753,Z4045⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1560 32),(R (R Z3099 u108 108) u122 122),(R Z4154 u120 120)⟩,⟨Z943,(R u101 Z1896 101),Z3522,Z943⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1142 21),(R u57 Z2490 57),Z3939⟩,⟨Z462,Z1375,Z2823,Z4064⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u79 Z772 79)⟩,⟨Z983,(R u101 Z1985 101),Z3642,Z983⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1190 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4002⟩,⟨(R u79 Z539 79),Z1440,(R u57 Z2924 57),Z4101⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1734 u36 36) u42 42),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1022,(R Z2033 u36 36),Z3752,Z1022⟩⟩,⟨⟨Z181,(R u57 Z1239 57),Z2682,Z4026⟩,⟨Z562,Z1496,(R (R u121 Z2945 121) u122 122),(R Z4138 u112 112)⟩,⟨Z906,Z1808,Z3418,Z906⟩,⟨(R u21 Z1052 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3899,(R u21 Z1052 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1064 85),(R Z2218 u108 108),Z3905⟩,⟨(R u100 Z186 100),(R u57 Z1254 57),(R u100 Z2693 100),Z4031⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1511 32),(R u121 Z3036 121),Z4143⟩,⟨Z924,(R u100 Z1863 100),Z3488,Z924⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1107 85),Z2425,Z3926⟩,⟨Z402,(R (R Z1337 u74 74) u122 122),Z2768,Z4051⟩,⟨(R u78 (R Z718 u74 74) 78),(R u79 Z1591 79),(R u57 Z3106 57),(R Z4159 u126 126)⟩,⟨Z957,(R u37 Z1915 37),Z3560,Z957⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3985⟩,⟨Z512,Z1392,Z2849,Z4087⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z794 32)⟩,⟨Z992,(R u101 Z1997 101),Z3661,Z992⟩⟩,⟨⟨Z155,(R u32 Z1199 32),Z2640,Z4012⟩,⟨(R u79 Z545 79),(R Z1446 u96 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z3321,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1029,(R u57 Z2080 57),Z3821,Z1029⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 (R Z1075 u69 69) 85),Z2222,Z3911⟩,⟨(R u78 Z290 78),(R u121 Z1271 121),(R u37 (R u21 Z2716 21) 37),Z4036⟩,⟨Z599,(R Z1525 u14 14),(R u121 Z3040 121),Z4147⟩,⟨Z928,(R (R u100 Z1869 100) u108 108),Z3500,Z928⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R (R Z2429 u109 109) u112 112),Z3932⟩,⟨Z406,Z1341,(R (R (R Z2803 u102 102) u120 120) u126 126),Z4057⟩,⟨(R u79 Z761 79),Z1597,(R u57 Z3118 57),(R (R Z4163 u120 120) u126 126)⟩,⟨Z969,(R u37 Z1961 37),Z3610,Z969⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),(R Z2589 u122 122),Z3991⟩,⟨Z521,Z1424,(R Z2856 u120 120),Z4092⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),Z3258,(R (R Z799 u14 14) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,Z3670,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z172,Z1205,Z2644,Z4016⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R u121 Z2938 121),(R Z4131 u126 126)⟩,⟨Z896,(R Z1788 u36 36),Z3328,Z896⟩,⟨Z1039,(R u110 (R u106 Z2148 106) 110),Z3854,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),Z2385,Z3915⟩,⟨(R u79 Z335 79),Z1288,(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨(R (R Z615 u74 74) u108 108),(R u32 Z1554 32),Z3085,Z4151⟩,⟨Z934,(R u37 Z1879 37),Z3517,Z934⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3936 u120 120)⟩,⟨(R u65 Z443 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2813,(R Z4061 u120 120)⟩,⟨(R u79 Z769 79),(R u32 Z1609 32),Z3167,(R Z4167 u126 126)⟩,⟨Z979,(R u37 Z1972 37),Z3635,Z979⟩⟩,⟨⟨(R u65 Z127 65),Z1180,Z2594,(R Z3999 u112 112)⟩,⟨(R Z533 u15 15),Z1434,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4098⟩,⟨(R u78 Z814 78),(R u101 (R u65 Z1703 65) 101),Z3262,(R u78 Z814 78)⟩,⟨Z1017,Z2025,Z3692,Z1017⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1230 u96 96) u120 120),(R u100 Z2676 100),Z4021⟩,⟨(R u79 Z556 79),(R u85 Z1487 85),(R u121 Z2942 121),(R Z4135 u112 112)⟩,⟨Z901,(R u100 Z1799 100),Z3359,Z901⟩,⟨(R u21 Z1046 21),Z2185,Z3872,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),Z2394,Z3921⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2764,(R Z4046 u120 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1562 32),(R (R Z3101 u108 108) u122 122),(R Z4155 u120 120)⟩,⟨Z944,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3524,Z944⟩⟩,⟨⟨Z88,(R u21 Z1143 21),Z2511,Z3981⟩,⟨Z473,Z1388,Z2824,Z4083⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u79 Z773 79)⟩,⟨Z985,(R u101 Z1986 101),Z3644,Z985⟩⟩,⟨⟨Z139,(R u32 Z1191 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4003⟩,⟨Z541,(R Z1441 u96 96),(R u57 Z2925 57),Z4102⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 (R u100 Z1752 100) 106),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1023,(R Z2034 u36 36),Z3756,Z1023⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1242 57),(R u100 Z2683 100),Z4027⟩,⟨Z565,Z1500,(R u121 Z3026 121),(R (R Z4139 u112 112) u126 126)⟩,⟨Z908,Z1811,Z3420,Z908⟩,⟨(R u21 Z1057 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3900,(R u21 Z1057 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
