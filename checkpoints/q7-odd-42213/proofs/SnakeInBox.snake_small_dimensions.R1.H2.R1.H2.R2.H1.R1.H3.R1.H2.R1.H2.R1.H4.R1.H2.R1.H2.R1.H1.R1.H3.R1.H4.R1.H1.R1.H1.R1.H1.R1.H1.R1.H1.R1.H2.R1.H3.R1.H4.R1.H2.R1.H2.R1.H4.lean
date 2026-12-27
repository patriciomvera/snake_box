import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2732400 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953526441) (lf 15638233256) (lf 138553766936676)) (node (lf 97316511015053) (lf 9445602264933595480224) (lf 69827176546366) (lf 97316511015053)) (node (lf 12953329809) (lf 6375989319) (lf 3342667) (lf 12953329809)) (node (lf 7315365933) (lf 1843421) (lf 11275165736) (lf 7315365933))) (node (node (lf 1409359877) (lf 35738221977645) (lf 16980484269) (lf 1409359877)) (node (lf 12147925139) (lf 15369543813) (lf 3326211) (lf 12147925139)) (node (lf 55528894275589) (lf 15101206735) (lf 3178861) (lf 55528894275589)) (node (lf 11879702695) (lf 12913153249393756520526) (lf 12885450816) (lf 11879702695))) (node (node (lf 2617434119) (lf 12953559213) (lf 1071986469257216176) (lf 2617434119)) (node (lf 1476558856) (lf 57179973910536) (lf 3260711) (lf 1476558856)) (node (lf 10847144907794593103878) (lf 120960776175764) (lf 123154966773776) (lf 10847144907794593103878)) (node (lf 11879702673) (lf 1876069) (lf 15302418532) (lf 11879702673))) (node (node (lf 92918464454791) (lf 1581247) (lf 2072701) (lf 92918464454791)) (node (lf 999887088542466190) (lf 1679437) (lf 3178813) (lf 999887088542466190)) (node (lf 8560118005452542083208) (lf 14967070875) (lf 835619) (lf 8560118005452542083208)) (node (lf 33538661720085) (lf 495453140528414790) (lf 876630) (lf 33538661720085)))) (node (node (node (lf 286739) (lf 4228358203) (lf 876643) (lf 983142)) (node (lf 7674638256168252850312) (lf 565315) (lf 17249050817) (lf 7674638256168252850312)) (node (lf 319523) (lf 7449731087) (lf 3293521) (lf 319523)) (node (lf 11611185293) (lf 16980353229) (lf 11275321384) (lf 11611185293))) (node (node (lf 4630683653) (lf 11658630518499585720364) (lf 69826438291503) (lf 4630683653)) (node (lf 12147925125) (lf 6912925767) (lf 3277077) (lf 12147925125)) (node (lf 125906229469349) (lf 123709085556881) (lf 3244399) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 123160269373646) (lf 125357211287616) (lf 8781505959783715618958))) (node (node (lf 11208302727) (lf 139100905971885) (lf 1007715) (lf 11208302727)) (node (lf 155037179535378) (lf 745551) (lf 3195179) (lf 155037179535378)) (node (lf 783718705347707014) (lf 51682885648454) (lf 9664659472) (lf 783718705347707014)) (node (lf 12953460909) (lf 486445941139456036) (lf 1925187) (lf 12953460909))) (node (node (lf 95117487743109) (lf 1581121) (lf 68727664902204) (lf 95117487743109)) (node (lf 1318945) (lf 6241755205) (lf 3309887) (lf 1318945)) (node (lf 10994736881380318609442) (lf 68725987057741) (lf 983075) (lf 10994736881380318609442)) (node (lf 32988905898004) (lf 1908841) (lf 1032278) (lf 32988905898004)))) (node (node (node (lf 1335429) (lf 4501284810151336230938) (lf 1941613) (lf 1925240)) (node (lf 5570224147) (lf 1614019) (lf 3162371) (lf 5570224147)) (node (lf 1368227) (lf 13893165199) (lf 3195229) (lf 1368227)) (node (lf 8707709976289488437388) (lf 1826911) (lf 123157382692916) (lf 8707709976289488437388))) (node (node (lf 13221568645) (lf 12953559227) (lf 131407344681134) (lf 13221568645)) (node (lf 1252047976952643590) (lf 56630687883271) (lf 3195163) (lf 1252047976952643590)) (node (lf 6641602578041397330052) (lf 6107619411) (lf 3252619) (lf 6641602578041397330052)) (node (lf 35737416605737) (lf 53332555735073) (lf 12885884992) (lf 35737416605737))) (node (node (lf 73735) (lf 1564735) (lf 811059) (lf 73735)) (node (lf 14698373275) (lf 1679555) (lf 3326251) (lf 14698373275)) (node (lf 468400752277372936) (lf 1835225) (lf 12886237248) (lf 468400752277372936)) (node (lf 11879653521) (lf 129757943210148) (lf 1597560) (lf 11879653521))) (node (node (lf 13758734477) (lf 35738289143856) (lf 140754468831420) (lf 13758734477)) (node (lf 53330676293649) (lf 14027432133) (lf 3227973) (lf 53330676293649)) (node (lf 1053944579064430754) (lf 1567320846489067596) (lf 98967321215016) (lf 1053944579064430754)) (node (lf 103366241058964) (lf 8121032807) (lf 15772418144) (lf 103366241058964)))) (node (node (node (lf 1335443) (lf 1548349) (lf 13429788191944845393964) (lf 1925246)) (node (lf 3556941829) (lf 6778560517) (lf 3252619) (lf 3556941829)) (node (lf 29139809902597) (lf 6510223437) (lf 3211615) (lf 29139809902597)) (node (lf 7449485359) (lf 69825498701911) (lf 15772057652) (lf 7449485359))) (node (node (lf 1105927) (lf 16980091067) (lf 17248919761) (lf 1105927)) (node (lf 1543675913) (lf 5436399625) (lf 3227941) (lf 1543675913)) (node (lf 56628003282983) (lf 14765719748) (lf 98965710602256) (lf 56628003282983)) (node (lf 11215908654132681342992) (lf 53332488618016) (lf 1597526) (lf 11215908654132681342992))) (node (node (lf 2751602697) (lf 1432213954964701230) (lf 8389615707) (lf 2751602697)) (node (lf 990895282853200020) (lf 1925327) (lf 3326257) (lf 990895282853200020)) (node (lf 101716168319113) (lf 8255152219) (lf 704547) (lf 101716168319113)) (node (lf 3557187603) (lf 61029808365639) (lf 1597566) (lf 3557187603))) (node (node (lf 13892722831) (lf 106115557171377) (lf 69827243663455) (lf 13892722831)) (node (lf 1843361) (lf 1695823) (lf 3195211) (lf 1843361)) (node (lf 3288702989) (lf 1810651) (lf 11274993704) (lf 3288702989)) (node (lf 1515671) (lf 66527500738601) (lf 15301656676) (lf 1515671))))) (node (node (node (node (lf 155653) (lf 106115288703145) (lf 1925227) (lf 15301853284)) (node (lf 6493974569610265067656) (lf 9445602264933327044768) (lf 69827176415294) (lf 6493974569610265067656)) (node (lf 15100813457) (lf 7449731143) (lf 3178833) (lf 15100813457)) (node (lf 12685025453) (lf 139103322218701) (lf 15771959336) (lf 12685025453))) (node (node (lf 2483101701) (lf 68723839311925) (lf 139104127590573) (lf 2483101701)) (node (lf 12147925125) (lf 1026932878448541828) (lf 3350935) (lf 12147925125)) (node (lf 88255274378863047984037892) (lf 123709085573265) (lf 3309933) (lf 88255274378863047984037892)) (node (lf 12819243183) (lf 12913288357932669026382) (lf 13087801408) (lf 12819243183))) (node (node (lf 4764917767) (lf 139101174472877) (lf 1153052362329948336) (lf 4764917767)) (node (lf 2147663880) (lf 745549) (lf 3309863) (lf 2147663880)) (node (lf 11745435815) (lf 52232641470535) (lf 125353990062096) (lf 11745435815)) (node (lf 97318390276241) (lf 59930162520101) (lf 835651) (lf 97318390276241))) (node (node (lf 92918464454789) (lf 12953575599) (lf 68727732019293) (lf 92918464454789)) (node (lf 999903581619568790) (lf 5436448837) (lf 3277117) (lf 999903581619568790)) (node (lf 385069) (lf 122060556427418) (lf 1335398) (lf 385069)) (node (lf 32988906012708) (lf 495453140528414758) (lf 1925206) (lf 32988906012708)))) (node (node (node (lf 548883) (lf 4094124083) (lf 1007723) (lf 16912449638)) (node (lf 7674638256168252833928) (lf 581699) (lf 141304224555201) (lf 7674638256168252833928)) (node (lf 417827) (lf 4058707078566841466894) (lf 3227987) (lf 417827)) (node (lf 15906218149) (lf 1810637) (lf 105565196386356) (lf 15906218149))) (node (node (lf 4630814725) (lf 11658900736126696767532) (lf 13503516619794991923246) (lf 4630814725)) (node (lf 1237015) (lf 5839052807) (lf 3227927) (lf 1237015)) (node (lf 99517413499013) (lf 14027432081) (lf 3285391) (lf 99517413499013)) (node (lf 1450033) (lf 1843297) (lf 12885737536) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 16980091061) (lf 1007699) (lf 7305658333200028598407)) (node (lf 1269907) (lf 876635) (lf 3244331) (lf 1269907)) (node (lf 1384489) (lf 51682885648406) (lf 138548129792016) (lf 1384489)) (node (lf 11879686289) (lf 468429893160960036) (lf 1597547) (lf 11879686289))) (node (node (lf 11611021453) (lf 35738356260897) (lf 68727664771132) (lf 11611021453)) (node (lf 4362346513) (lf 7315497029) (lf 3326271) (lf 4362346513)) (node (lf 1925293) (lf 1567305453124927564) (lf 1335416) (lf 1925293)) (node (lf 103366442524836) (lf 66527500755045) (lf 125359358771296) (lf 103366442524836)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 68726792429645) (lf 16912449643)) (node (lf 84672462880915) (lf 1630403) (lf 3187075) (lf 84672462880915)) (node (lf 1351717) (lf 14966972559) (lf 3277149) (lf 1351717)) (node (lf 1433647) (lf 53332690034775) (lf 125356405981236) (lf 1433647))) (node (node (lf 11074117765) (lf 139101174472891) (lf 17248919785) (lf 11074117765)) (node (lf 1237139) (lf 13826056386) (lf 3244315) (lf 1237139)) (node (lf 8412490009117514285188) (lf 5839151123) (lf 3187075) (lf 8412490009117514285188)) (node (lf 35737416605713) (lf 53332622934096) (lf 138551351017536) (lf 35737416605713))) (node (node (lf 2751537159) (lf 69823350956091) (lf 679987) (lf 2751537159)) (node (lf 14698373275) (lf 1794253) (lf 3178801) (lf 14698373275)) (node (lf 468400752277356552) (lf 1794139) (lf 548899) (lf 468400752277356552)) (node (lf 12953460881) (lf 127558718357668) (lf 16912449603) (lf 12953460881))) (node (node (lf 9731956871) (lf 35738289143840) (lf 140754468700348) (lf 9731956871)) (node (lf 1297089473536073744) (lf 14832738501) (lf 3293509) (lf 1297089473536073744)) (node (lf 1417261) (lf 15101305051) (lf 105564391079976) (lf 1417261)) (node (lf 846777897163456660) (lf 66527500754985) (lf 15033368672) (lf 846777897163456660)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 16980484325) (lf 16912449656)) (node (lf 1243022085866012676) (lf 11953940561512599404548) (lf 3260675) (lf 1243022085866012676)) (node (lf 55528894308389) (lf 53331750395921) (lf 3244383) (lf 55528894308389)) (node (lf 4228243495) (lf 69825498701903) (lf 12080578612) (lf 4228243495))) (node (node (lf 1543577607) (lf 106115557138605) (lf 17248886961) (lf 1543577607)) (node (lf 2214780937) (lf 57179973926980) (lf 3309861) (lf 2214780937)) (node (lf 56627600613383) (lf 14765719700) (lf 105562780467216) (lf 56627600613383)) (node (lf 11879702697) (lf 9445746397716005126304) (lf 15033172035) (lf 11879702697))) (node (node (lf 139273) (lf 12953575611) (lf 8389615675) (lf 139273)) (node (lf 990895282853200012) (lf 1794243) (lf 3195187) (lf 990895282853200012)) (node (lf 128105521225897) (lf 6376087635) (lf 1335382) (lf 128105521225897)) (node (lf 11289668610479358230546) (lf 61029808365607) (lf 15033172054) (lf 11289668610479358230546))) (node (node (lf 11745222791) (lf 7121298999747529801888) (lf 69827243663423) (lf 11745222791)) (node (lf 12953329809) (lf 5436465223) (lf 3244363) (lf 12953329809)) (node (lf 7315267629) (lf 16980353243) (lf 123156577386536) (lf 7315267629)) (node (lf 104465954029718) (lf 7047258153) (lf 15301697636) (lf 104465954029718))))) (node (node (node (node (lf 286727) (lf 105565532881064) (lf 893035) (lf 876646)) (node (lf 7674566190327676371080) (lf 9445602263833815416992) (lf 69826371108926) (lf 7674566190327676371080)) (node (lf 15101075617) (lf 5302181903) (lf 3211601) (lf 15101075617)) (node (lf 15906250925) (lf 15101305037) (lf 11275272232) (lf 15906250925))) (node (node (lf 4630585349) (lf 68723839311917) (lf 1957999) (lf 4630585349)) (node (lf 1220741) (lf 5839118407) (lf 3178773) (lf 1220741)) (node (lf 99517413531813) (lf 14027448465) (lf 3342701) (lf 99517413531813)) (node (lf 16040452263) (lf 15101321435) (lf 12885606464) (lf 16040452263))) (node (node (lf 4765048839) (lf 16980123837) (lf 1153052362061512880) (lf 4765048839)) (node (lf 2147647496) (lf 876621) (lf 3326247) (lf 2147647496)) (node (lf 11342766215) (lf 47834326425623) (lf 9664512016) (lf 11342766215)) (node (lf 11879686313) (lf 59930162274341) (lf 1597542) (lf 11879686313))) (node (node (lf 92368171745412) (lf 1564859) (lf 68726792364093) (lf 92368171745412)) (node (lf 999903581619568782) (lf 6241787981) (lf 3162431) (lf 999903581619568782)) (node (lf 483373) (lf 1810525) (lf 1335403) (lf 483373)) (node (lf 32988906012692) (lf 468430992672604198) (lf 983126) (lf 32988906012692)))) (node (node (node (lf 9518817198302440767492) (lf 8254890043) (lf 1941739) (lf 1032294)) (node (lf 1543675923) (lf 680003) (lf 17248821441) (lf 1543675923)) (node (lf 811043) (lf 14966989007) (lf 3277139) (lf 811043)) (node (lf 15906349229) (lf 2072797) (lf 12080144436) (lf 15906349229))) (node (node (lf 10000343173) (lf 11658900734477227950124) (lf 13503584176538449985582) (lf 10000343173)) (node (lf 5838659603) (lf 6912794631) (lf 3277079) (lf 5838659603)) (node (lf 125906229502117) (lf 15101206673) (lf 3309935) (lf 125906229502117)) (node (lf 35737416622121) (lf 53332690051153) (lf 12885778496) (lf 35737416622121))) (node (node (lf 1122313) (lf 16980091053) (lf 1007667) (lf 1122313)) (node (lf 1532059) (lf 12175328519692063703106) (lf 3260715) (lf 1532059)) (node (lf 468400752277372964) (lf 47834259308566) (lf 11275624488) (lf 468400752277372964)) (node (lf 106114751733905) (lf 486445941139210276) (lf 1925315) (lf 106114751733905))) (node (node (lf 13758505101) (lf 35738356162593) (lf 68726725247036) (lf 13758505101)) (node (lf 6509830161) (lf 7315628109) (lf 3350935) (lf 6509830161)) (node (lf 1925295) (lf 1567320846489067610) (lf 16912769148) (lf 1925295)) (node (lf 103366442524820) (lf 7047274597) (lf 15033221216) (lf 103366442524820)))) (node (node (node (lf 1335431) (lf 12685107355) (lf 68726792429613) (lf 16913358972)) (node (lf 1220629) (lf 1613893) (lf 3195139) (lf 1220629)) (node (lf 29140078370853) (lf 1712209) (lf 3293533) (lf 29140078370853)) (node (lf 3288719399) (lf 69825498701915) (lf 12080431156) (lf 3288719399))) (node (node (lf 11074183301) (lf 12685107381) (lf 15906709713) (lf 11074183301)) (node (lf 1237127) (lf 4765294601) (lf 3326241) (lf 1237127)) (node (lf 1368103) (lf 12470404365078690807826) (lf 3219847) (lf 1368103)) (node (lf 35737416572945) (lf 53332622934048) (lf 12885934144) (lf 35737416572945))) (node (node (lf 2751537157) (lf 69823350956079) (lf 67076786634802) (lf 2751537157)) (node (lf 12684845197) (lf 1925325) (lf 3211569) (lf 12684845197)) (node (lf 97318121824421) (lf 6376104027) (lf 1335363) (lf 97318121824421)) (node (lf 7084346957107568115856) (lf 129757741613220) (lf 16913031292) (lf 7084346957107568115856))) (node (node (lf 96216999387271) (lf 35738289045536) (lf 139104060407996) (lf 96216999387271)) (node (lf 1319057) (lf 13758931085) (lf 3342661) (lf 1319057)) (node (lf 3288703013) (lf 15101305051) (lf 11274838056) (lf 3288703013)) (node (lf 12819308695) (lf 7047274537) (lf 138553498501216) (lf 12819308695)))) (node (node (node (lf 873787397950718084) (lf 68723839311931) (lf 15906676941) (lf 1032312)) (node (lf 12147925139) (lf 15369609413) (lf 3293443) (lf 12147925139)) (node (lf 55528088969221) (lf 6510223377) (lf 3293535) (lf 55528088969221)) (node (lf 7449468967) (lf 69825364451415) (lf 138550545711156) (lf 7449468967))) (node (node (lf 2617319431) (lf 12953559221) (lf 1153052362330144976) (lf 2617319431)) (node (lf 2214764553) (lf 57179302821896) (lf 3211559) (lf 2214764553)) (node (lf 56628003266567) (lf 14497120404) (lf 13087408144) (lf 56628003266567)) (node (lf 106114751783057) (lf 9445746396616225063072) (lf 15033983072) (lf 106114751783057))) (node (node (lf 2751602697) (lf 12953575611) (lf 8523833435) (lf 2751602697)) (node (lf 990895282853150860) (lf 1925339) (lf 3227955) (lf 990895282853150860)) (node (lf 8560118009301034123428) (lf 6376087579) (lf 15033720928) (lf 8560118009301034123428)) (node (lf 1482805) (lf 56631493189671) (lf 15301640278) (lf 1482805))) (node (node (lf 1187857) (lf 9445602264933595545776) (lf 69826438225983) (lf 1187857)) (node (lf 15100813457) (lf 6376005711) (lf 3260747) (lf 15100813457)) (node (lf 4094009381) (lf 15101305037) (lf 125355600674856) (lf 4094009381)) (node (lf 12953526453) (lf 8121032745) (lf 15772450916) (lf 12953526453))))) (node (node (node (node (lf 548871) (lf 1531963) (lf 909419) (lf 1925222)) (node (lf 7674638256168252850316) (lf 1597507) (lf 17249050849) (lf 7674638256168252850316)) (node (lf 303139) (lf 7449862223) (lf 3244369) (lf 303139)) (node (lf 12684992677) (lf 16980386013) (lf 138549740404776) (lf 12684992677))) (node (node (lf 2483200005) (lf 68723570810925) (lf 69826438291535) (lf 2483200005)) (node (lf 1482901) (lf 6912860231) (lf 3227925) (lf 1482901)) (node (lf 99517145063557) (lf 15101206733) (lf 3211631) (lf 99517145063557)) (node (lf 16040452239) (lf 15101321423) (lf 123158187999296) (lf 16040452239))) (node (node (lf 10134560903) (lf 12685058221) (lf 1153051262549885104) (lf 10134560903)) (node (lf 155035032051730) (lf 647235) (lf 3162411) (lf 155035032051730)) (node (lf 11745419399) (lf 52232641372183) (lf 15771762704) (lf 11745419399)) (node (lf 106114751766673) (lf 486445941139456068) (lf 876611) (lf 106114751766673))) (node (node (lf 9731940485) (lf 1564847) (lf 68727664902236) (lf 9731940485)) (node (lf 999903581619536014) (lf 7315529805) (lf 3211583) (lf 999903581619536014)) (node (lf 876603) (lf 68725987057755) (lf 1925283) (lf 876603)) (node (lf 29140413874196) (lf 495453140528185382) (lf 16912449622) (lf 29140413874196)))) (node (node (node (lf 1204357) (lf 4228341811) (lf 1958123) (lf 983147)) (node (lf 3422724115) (lf 811075) (lf 141304157438144) (lf 3422724115)) (node (lf 1351843) (lf 16040714439) (lf 3178845) (lf 1351843)) (node (lf 15906218125) (lf 16980353229) (lf 12080300084) (lf 15906218125))) (node (node (lf 11074084997) (lf 106115557187765) (lf 16040714415) (lf 11074084997)) (node (lf 5838659591) (lf 56630687948871) (lf 3293463) (lf 5838659591)) (node (lf 125906229436549) (lf 1008921229322190992) (lf 3342703) (lf 125906229436549)) (node (lf 26941189333009) (lf 53332689952801) (lf 15772155968) (lf 26941189333009))) (node (node (lf 2751537159) (lf 9298023808194401697964) (lf 811091) (lf 2751537159)) (node (lf 1794203) (lf 1695949) (lf 3309867) (lf 1794203)) (node (lf 468396903785332744) (lf 51682885550102) (lf 12080930868) (lf 468396903785332744)) (node (lf 12953460905) (lf 129757943210180) (lf 983107) (lf 12953460905))) (node (node (lf 13758472325) (lf 35738221944865) (lf 140754468831452) (lf 13758472325)) (node (lf 6510092321) (lf 3984911095072614285324) (lf 3178821) (lf 6510092321)) (node (lf 1532067) (lf 1567320846287716428) (lf 1335422) (lf 1532067)) (node (lf 101167217803412) (lf 57731273498665) (lf 15033262176) (lf 101167217803412)))) (node (node (node (lf 1597575) (lf 104466222637210) (lf 13429720636300764741676) (lf 1032299)) (node (lf 3556941843) (lf 6778626117) (lf 3227907) (lf 3556941843)) (node (lf 55528357437477) (lf 6510223439) (lf 3342685) (lf 55528357437477)) (node (lf 4228259887) (lf 53332690001999) (lf 12080472116) (lf 4228259887))) (node (node (lf 13221798021) (lf 139100906021045) (lf 15906709681) (lf 13221798021)) (node (lf 2214780949) (lf 7047094343) (lf 3178789) (lf 2214780949)) (node (lf 25841275035655) (lf 14564237461) (lf 10939924496) (lf 25841275035655)) (node (lf 11215841098488869093392) (lf 53332622835744) (lf 704579) (lf 11215841098488869093392))) (node (node (lf 73733) (lf 1432179870104240174) (lf 8523849851) (lf 73733)) (node (lf 990879889287708812) (lf 1695939) (lf 3309873) (lf 990879889287708812)) (node (lf 128104984289447) (lf 6241869907) (lf 1597603) (lf 128104984289447)) (node (lf 3959857203) (lf 1062977070777794724) (lf 1032259) (lf 3959857203))) (node (node (lf 11745239183) (lf 35738154827808) (lf 1153060608667254972) (lf 11745239183)) (node (lf 1581217) (lf 8707854109071898083468) (lf 3162443) (lf 1581217)) (node (lf 4094042157) (lf 16980353243) (lf 13087604776) (lf 4094042157)) (node (lf 1564857) (lf 8121032805) (lf 15033417824) (lf 1564857)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 16980484301) (lf 16912466044)) (node (lf 1220755) (lf 13758931077) (lf 3318163) (lf 1220755)) (node (lf 55528894341157) (lf 12396644407632502292496) (lf 3318163) (lf 55528894341157)) (node (lf 7449600047) (lf 69825364418639) (lf 12080627764) (lf 7449600047))) (node (node (lf 4764803079) (lf 139101174472885) (lf 1153052362330144944) (lf 4764803079)) (node (lf 2147663892) (lf 57179973926920) (lf 3227943) (lf 2147663892)) (node (lf 10846892702916925472774) (lf 14765555860) (lf 9664380944) (lf 10846892702916925472774)) (node (lf 12953460911) (lf 6913040483) (lf 15301640259) (lf 12953460911))) (node (node (lf 335881) (lf 12953575599) (lf 8523833403) (lf 335881)) (node (lf 855771900466610318) (lf 1053962173398220994) (lf 3277107) (lf 855771900466610318)) (node (lf 8560081976655523119240) (lf 4501428942933745877018) (lf 15302156388) (lf 8560081976655523119240)) (node (lf 29140480991253) (lf 61029808136231) (lf 835670) (lf 29140480991253))) (node (node (lf 44533509529617) (lf 9445602264933595545760) (lf 69827176546398) (lf 44533509529617)) (node (lf 15101075617) (lf 7449747535) (lf 3293515) (lf 15101075617)) (node (lf 7315234853) (lf 16980386013) (lf 11275124776) (lf 7315234853)) (node (lf 12416622761) (lf 15638241449) (lf 15301804132) (lf 12416622761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d2310c2a90691 0x91c0f94623871a 0x120a095c0a30256 0x112c24141f388ae) (w 0x189e154834e8c4b 0x18a61d383a505bd 0x7b2315c4530695 0x14ac260462d83f2)) (q (w 0x17d407f85b28983 0x97413181708c5f 0x98e1df83e084bb 0x18c62f980ff0b61) (w 0x11fa319c53509f1 0x18de1a486358896 0x1464258c5350961 0x127e24f84ae8c73))) (q (q (w 0xb34267851f09fd 0x2840f644af82d2 0xc1418486368c77 0x5a425184d0860b) (w 0x134622883ca8613 0x12aa31bc24b08e5 0xe3419d44ab8a62 0x15ac2e8801c8c7b)) (q (w 0x18fe20f84768ba3 0x92c0f6438f871e 0x50c0fd4641814e 0x191620884768c87) (w 0x191e0e784890509 0x5a2324c45d0905 0xc3c21844cf899e 0x192e312834a861f)))) (q (q (q (w 0xea2326c45708d5 0x1134235436186c2 0x19461cc83488c9f 0x194e16686330a4d) (w 0x14c424b46558856 0x5c232bc00d0996 0xf2211bc2370492 0x9340b846598892)) (q (w 0x46c1e542398472 0x128625184a0849b 0x1112251c0a301b9 0x3bc1da4445862a) (w 0xa0c120825c8cb7 0x8c413f465d850a 0x30a32fc17104ba 0xfec0a746618156))) (q (q (w 0x199622b84668cc7 0x125e24c84970019 0x126602f83fb0579 0x14ba333c0cd01c5) (w 0xbac23346698612 0x19b602f81508cd7 0x5a2337c0cd01b5 0x11340f246578cae)) (q (w 0x132e26581688ce3 0xaf2339c449078d 0x13ec166467580be 0x8be117817089f7) (w 0x19de123823502e1 0x31233cc0cf06c5 0x106c1e8467b809a 0x19fe0c381ec8cfb))))) (q (q (q (q (w 0x32340c44d0905 0x9ea248c4930922 0x19dc0f6449384c2 0x1a1610c827a8d07) (w 0x2fa343c0cf05bd 0x19a2344c0ab012a 0x120c0cf842b04a6 0x46c331466988fe)) (q (w 0x1a2e1b2833a8cc7 0xed2346c05f0185 0x264062468f8732 0x1a4e06580d88d23) (w 0x79234ac06b010d 0x72c043464f8c9e 0x1a6618e83b68d2f 0x31234dc2a10681))) (q (q (w 0x17c331469d80be 0x15e41cc85888d3f 0x1a8e19886508d43 0x27c049c0cb0125) (w 0x1a9e06780d88d4b 0x1462354c1b504ed 0x93a319c2cd0c66 0x8ec1174215842a)) (q (w 0x38c1888686845f 0x8ee149862901ce 0x93e0f384510791 0xc461a6844f07c1) (w 0x18b20c2c18508e1 0x222314c1eb006a 0x9040b8462d80ee 0xa541ea42318462)))) (q (q (q (w 0x1aae0c480dc8d0f 0x1ab62138429095d 0x197a357c44f07c9 0x197632e81c9037e) (w 0x97232fc1bf045d 0x97613f82850392 0x85a13fc0770351 0x11c430a46b1819a)) (q (w 0x1ad6154834c8d67 0x8ba250c4a10019 0x8be142828304be 0x7ba142c07701cd) (w 0x1044221412f825e 0x1ae61df83e28d6f 0x16ca33fc67f03dd 0xcb404546bb890e))) (q (q (w 0x1afe01980dc8d7b 0xaa4360c3bf07c9 0x90c11981708d87 0x90e13081fa8467) (w 0x972362c4570901 0x4ca117c22f0cbe 0x197e08780330312 0xaca218c40f0861)) (q (w 0xa4415142938526 0x52608881488547 0x4c2099c10f0265 0x103c1874131821e) (w 0xc3e20284188567 0x4fa20bc405082d 0x4240a0413f8212 0x42e08581da8283)))))) (q (q (q (q (q (w 0xa6a0edc28d0669 0x101c216429b8512 0x1066203842a866b 0x18a2083c1070245) (w 0xfb4361412383f2 0x61612481848857 0xc1211dc0f90475 0x101c3564305873e)) (q (w 0x127624e800c885b 0x3224ac4950019 0x131c0b4400d8936 0x131e26481688937) (w 0x42a0b4c4cd02d1 0x137c08544c989ba 0x42e26d810a899b 0xb3226dc4f70599))) (q (q (w 0x13f416644dd89f2 0x13de27f82cc89bf 0x76a166c5010599 0x14340ed44f98a16) (w 0x139629984e483b7 0x136a24dc5330935 0x14d428844db8a66 0x125629a849489fb)) (q (w 0x42a263c535098d 0x14d426e410b8a6a 0x129e29884a689bb 0x12fa25cc5310971) (w 0x14c427844bf8a62 0x132629884c889e3 0x3227cc53109f1 0x14ac0b4400d8a56)))) (q (q (q (w 0x137e29584de82d3 0x1422279c51f09e5 0x147c28a44ff8a3e 0x142628f851c8a03) (w 0x13da24ec51f0939 0x13b427544f78a3e 0x131627684c489d7 0x136225ac4ed0969)) (q (w 0x173400e44d989da 0xb5e16b801c89db 0x72148c2910039 0xa1c00e450b8b96) (w 0xb46168801c850f 0x7216dc2db0039 0x170400e450d8aee 0x14562d1801c8a23))) (q (q (w 0x7228ec5d50039 0x16e400e451f8bb2 0x14c62e2801c8a57 0x72299c5bd0039) (w 0x6c16f401d8a7a 0x14d62ab82de8037 0xb7a009c01305bd 0x159c29a4017802e)) (q (w 0x13b62b384ec85bf 0xa1a285c5650a15 0x153428642878aaa 0x14462af85108a1b) (w 0x147228ac5510a29 0x15bc28f451d8ada 0x14ae2ad852a8a3f 0x14ca298c5630a61))))) (q (q (q (q (w 0x14dc00e45338aba 0x14d622881e6803b 0x78a127c11b049d 0x195a29bc11b09a2) (w 0x46429ec1d903ae 0x4ca2abc1e903ca 0x159e0f7867f005e 0x4c00b801b0ba1)) (q (w 0xbac25745778c22 0xf241e5840502f6 0x16e615485948b47 0xd3c19982ab092d) (w 0x49c0f745bd8696 0x171614a833e8b83 0x3722e5c03503d5 0x4ec32b45cd8cbe))) (q (q (w 0x6f40b845d58272 0xe5432441c7838e 0x18a623d84548bb3 0x12b2324c47d076d) (w 0x124a32bc0b1001a 0x5a4271465f81d2 0x3d429d422d845a 0xe34053833a8cff)) (q (w 0x5c00d85148d5b 0x5c28f46c38026 0x197a363c6190026 0x26c060465f83fa) (w 0x7f408981ea8d93 0xa2414785bf0796 0x102c23486128d97 0x138411446cd880a)))) (q (q (q (w 0x138620584668453 0x1202367c45b08d5 0xc3a368c1970332 0xb9c369c4db0a42) (w 0x1b4a36ac40502f6 0x126c26946d3880a 0xf3236cc1b90daf 0x136c28143cd8052)) (q (w 0xc3e0bd830e8a07 0x26a36dc1fd03d9 0x9fa36ec491094a 0x10241e4427f84ce) (w 0x1b8626484ca8dbf 0x136416646e3841e 0x5dc20284130372 0xe541cd84670da2))) (q (q (w 0x1152372c4570c9a 0x171c14786d90416 0x1b440bb828d0aa6 0x1b9622b864d0dca) (w 0x2c2270c40509c1 0x12bc06180050012 0x1b44372821d00be 0x137c256864d02ee)) (q (w 0xe541dc82fd09c2 0x1622b84670826 0xa3c26584c908a9 0x87414685530016) (w 0x1b4427086e5000a 0x16326817708ae 0x2605880010135 0x136c26f84a5095a))))))) (q (q (q (q (q (q (w 0x1b2c2d0409b811a 0x6d406280c30136 0x13840ee800500b2 0x8641ca83b905fa) (w 0x115c23384130c9a 0x26e10e86ce800b 0x104c171867308cd 0x12b627984d6894b)) (q (w 0xf921e1c3c308a9 0x65435c44d78086 0xefc1e446cb8332 0xc0418383e08dcb) (w 0x1ba611f86da8dcf 0x135a01ac0350265 0xefc1e344d78082 0xf3608e83cc8dd7))) (q (q (w 0x1bb60fe823f03d5 0x1492377c2570901 0xc3e202830f0612 0x1bc6205840708fd) (w 0x1bce129845f0905 0x1bd630f84890b69 0x135a37bc2ed078d 0x17c15f46f9877e)) (q (w 0xedc17f847e8df7 0x101436f46fd8736 0x10540bb84688dbf 0x1c0612982728dff) (w 0x11a21e1c4630785 0x23436e46738ce6 0x1c1601b82908e07 0x1bfa383c31d0581)))) (q (q (q (w 0x53a32cc4150cb2 0x5c28846ff804e 0x54a384c0130036 0x1472385c11d00aa) (w 0x17340f8470d8152 0x1c1608787048b9b 0x1062361c5af0d85 0x117c240470f8a52)) (q (w 0x13dc29184168e23 0x1c5629784188e27 0xeb400283950da9 0x6c422483bf0cd2) (w 0x47438583cd0796 0xb0402182fb0e06 0xd0414a85e9057a 0x17c06180c5012a))) (q (q (w 0x15640ee83ab06a2 0xfe42d285e10b6e 0x87438043cd8bba 0x6b40d884ce8dab) (w 0x89412a84ae8e03 0x95413a471784ea 0x129400287168e33 0x16dc2ac864d0136)) (q (w 0xe541dc82fd0bc2 0x162ee83f9076a 0x17a4002838d0bcd 0x162d283cd06ca) (w 0x6c00980170a55 0x3dc2e6409b8bc6 0x52c1b2823d014e 0x173605386da879b))))) (q (q (q (q (w 0x17a41e6864d0432 0x98413e43cd800a 0x61401a427d83fa 0x8fc37486ed04fa) (w 0x141e685e70912 0x8f432f40058296 0x1694076853f03a6 0xb02002c00501de)) (q (w 0x143c1b7403580be 0x1bcc257418589b6 0x9f614c82bc847f 0x17321e6c3bf0795) (w 0xb9c23345cd847a 0x74c07d82808cbf 0x1ba603380868db7 0xa8a002c0050bc9))) (q (q (w 0x28419d833d05e6 0xa5415e42f3801e 0x1c5e00982a28ddb 0x1c6e1cd839509ed) (w 0x1c761cd839509f5 0x1b1a38fc317076d 0xee2363c6190036 0x6fc0b8431b8636)) (q (w 0x74c2a347218392 0x1c960e080868e47 0x11fa2e5c5cb03d9 0x1b406e472788ae) (w 0x70403b80868e53 0x1a0e05386828e57 0x1c1a041c0730105 0x7fc2be470780b6)))) (q (q (q (w 0x1cbe02880c28e5b 0x7c2398c22504ed 0x104c1e34733814e 0xa9c15d43c7852e) (w 0x1cde37383b68e6b 0x6da39cc4f30a45 0xbec1f046d78dae 0x1cde39b873b85fe)) (q (w 0x22c03980670a29 0x18c28a473d8112 0x149c19a473f80c2 0x6ce0d982768e83) (w 0x1a623a1c22308d1 0x2ac0fd474581da 0x1d26243846e8e8f 0x7ea3a5c41b08dd))) (q (q (w 0xfc42bf474d828e 0x1abe35786208e9f 0x94405581fb026a 0xaa41f881f30c4e) (w 0x2b405784a08ea3 0x1d4e27d82cd0b7a 0xce2182c3050615 0x28c097430b852a)) (q (w 0xd9c1c983b48eab 0x1d6622b84548eaf 0xeea3adc24508e5 0xf2a3aec487065a) (w 0xa2c328475f87f2 0xa2c1a64761851a 0xff415e4763851a 0x1d9e144828b0ecb)))))) (q (q (q (q (q (w 0xa3c144811b0ebd 0x1da612284768ebf 0x3123b3c05f0ecd 0x1d842dd476b80b6) (w 0x1dbe08283ba8edb 0x1dc6144828b0579 0x1d66147828d0eb1 0x22a3b9c37506c5)) (q (w 0x1b5a3bac32b00da 0x100236bc5c70aa6 0xd242db47778296 0x1de6146828b08fa) (w 0x5023bdc19d0669 0xfc41f2477d897e 0xa3c14581350b86 0x1e061f883e08eff))) (q (q (w 0x1b5a3c1c28f0516 0x9d413981d70442 0x1de402d80bb08aa 0x1e0c15e84790852) (w 0xa2c2eb85c307e2 0x1d9c1478289051a 0x1e0e27f84c28daf 0xa341a686d70691)) (q (w 0x175a36bc5b70516 0x82c370447988f2 0x171c2a986e304e6 0x1de412c420b8016) (w 0x139c09f81b104ea 0x594266810b0982 0x67400580070416 0x2c05d82bc8017)))) (q (q (q (w 0xf841f2847908aa 0xa3c144828d0516 0xa2c1a6834907e2 0x170c36b85b7051a) (w 0x1dfc05582428017 0x804146828b069a 0x16843b385750b6e 0xd54166400b8016)) (q (w 0x67409f410b85da 0xeda105c3e107ca 0x7ba121c2bf0176 0x8e423a4289814e) (w 0x9c250810a88f3 0x78c23581e508d2 0x130629e81e48217 0x11b2266c22708d5))) (q (q (w 0x14f611381e302fe 0x43408482a907c9 0x4361b2864c8213 0x2a42e04553867e) (w 0x1b5e13381fa8b8f 0x10441e446e18286 0x18d631a834a8ef3 0x76a3bfc2eb0575)) (q (w 0xe6423f478589be 0xfc4084478788ae 0x1912084c5690ac2 0xe3423945618432) (w 0xdbe172836e8ad3 0x11ca322c3990cb5 0x112c328465b8432 0x9da3c4c6fd05f6))))) (q (q (q (q (w 0x4242ac478b81de 0x15660ff85c08213 0x1ae22e0c3eb0d81 0xfac37c46c187d6) (w 0x1e3e1f586e48f1b 0x1962117c1fd045d 0x3d439e465982ea 0x129617284a48e7b)) (q (w 0x1e461f983f90bf1 0x15a2126c3bf0499 0xff43a747938496 0x1e561f5824c8e9f) (w 0x53a3cbc12103cd 0x18da3ccc13b009e 0x1094222437b86f6 0xccc056834c888b))) (q (q (w 0xaa41f046378552 0xaea3cec3bf0f37 0x17f4384479f8b8a 0x108412484768e13) (w 0x11de01e813e8843 0x16223d0c0ad0695 0x14641d147a387f2 0xa4c02543a389ba)) (q (w 0x720d3c1a7085e 0x151c00b80130036 0x10be1c384748527 0x146619383850775) (w 0x11aa0edc35b03b5 0x3ac0d947a5844a 0x11741ce847e8367 0xe741cf84ae8f4f)))) (q (q (q (w 0xb941da47a98212 0x42433447ab876e 0x10b6084842c8cd3 0x17522abc1090aad) (w 0x4242d145d58212 0x124608484908b47 0x1252006c1090019 0x42425044958212)) (q (w 0x125e08484968943 0x133a24ec1090939 0x42418444cf8212 0x132e08484ca8613) (w 0x131a24dc1090935 0x4240b444c78212 0x16f608485bc82d3 0x8fa32bc1090cad))) (q (q (w 0x424257423f8212 0x1b8e08486e2895f 0x1b62380c1090e01 0x42411646d98212) (w 0x1b7608486dc845b 0xc3a381c1090e05 0x4243a9430f8212 0x130608484c08ea7)) (q (w 0x12ba084c1090215 0x137c289410b862e 0x1274267451386de 0x1274261813e8f5b) (w 0x14a23d7c08d09ae 0xc0c1558419092e 0x4fa3d8c6210ca2 0x14ca3d9c4cb097e)))))))) (q (q (q (q (q (q (q (w 0x17c400d8013002e 0x1ede25082cc8f6b 0x3723dcc11b03cd 0xdaa0c6c18f031a) (w 0xd220c7c4db0a1e 0x78a3ddc39f054a 0x7fc0f547bd823e 0xe5c1c984fa8f7f)) (q (w 0x1f0e0cc84188f83 0xcfa2e3c1ff0b8d 0x73c2c140a98152 0x11c620684708f8b) (w 0x54a3e3c05d02a5 0xfcc3e247c98236 0x16602c87228f8b 0x54c16081130d0d))) (q (q (w 0x44c3e34687881a 0xa4c20681ab07aa 0xb5416e82d903a6 0xaf4154809a8e47) (w 0x26e16e82d905aa 0x160c391829500ba 0xb7416c81d30526 0x17f430887c505aa)) (q (w 0x1f1602c81528e47 0x166202cc0590b05 0x1640a9811b03fa 0x1c8c2c183ef0356) (w 0xfbc0d587c48f8f 0x7aa3e2c5830e46 0x1f163e28113047a 0xfbc0d5805902a5)))) (q (q (q (w 0x16642c187230236 0x181c0e787c70f8a 0x1c56184871480b3 0x151a391c3810775) (w 0x103423747c583a2 0x1f2e07782748f8f 0x1f360e880eb0a8d 0x16bc0d580eb04e9)) (q (w 0x16ba3e7c7c500b2 0x6ac13b80590f9a 0x19123e6c0590b5e 0x10bc23a85f106ca) (w 0x86420682230c2a 0x7b434481fa885f 0x9ac217859903fe 0x1f3c12887cd0432))) (q (q (w 0x186402c85af0bc6 0x1a2605586b4885f 0xf223e6c3310691 0x18821e4c17d0302) (w 0x7642ea47cf8c4a 0xefc39d47d183ae 0xf5c28385fd063e 0xac14a82e3092e)) (q (w 0x54c15e813b0226 0x17c31b86fb02a2 0xaa40d585c9081a 0x178c30383f30c0e) (w 0x1640ea807d0c22 0x10bc2c1816d02d6 0xf5e08c815280fb 0x3140a980270ea5))))) (q (q (q (q (w 0x109c077805f0f56 0x1884225833108fe 0xfcc03e85e30732 0x6ac2e484030c22) (w 0x160c30380590b5e 0xaa4357407d885e 0x1f603e8618885f 0x54a283c05f0f91)) (q (w 0x88c35946af80be 0x1aba359c40d0432 0x1f140f585830226 0x9d413880eb0432) (w 0xfa40d581fb04a2 0x1f1602c85af00fa 0x151c3aa81d10801 0x172c10c827701d6))) (q (q (w 0x6ac05a80b309da 0x1f1402c85af00fa 0xa5402f809a8f8b 0x181c1c080a7067e) (w 0x26e03e858307d2 0x20410c84a309d9 0x9dc1b280cb00e6 0x3bc32280e301ce)) (q (w 0x26c07a85f10752 0x56c0ea81f703f2 0xb640b6816b0f8a 0x16bc03e81ab05ba) (w 0x2062f1861900b2 0xe0419f82a10bf9 0x78c0f2811b012a 0x2cc34484ed08a6)))) (q (q (q (w 0x160c10281fb016a 0x3ac2f8854703a2 0x9c413b825101de 0x181c2cc81ab0d66) (w 0x10ec02c85af0bc6 0x1d1a02cc08100fa 0x5541e8407d84a2 0x20602c840d02ae)) (q (w 0x181a04dc3090a5d 0x17f402c81350856 0x19b2040c5e30102 0x181c09a81ab07ea) (w 0x166040858300b2 0x130a040c45708d1 0x55e1058155893a 0x10b20adc68b0c99))) (q (q (w 0x46c0f1416d86ce 0x7de18a86fa83ab 0xb76310844f0f35 0x10ee08e82990795) (w 0x80408082610505 0x103c22182d9065e 0x128e16a8059081a 0x105a238c24508e1)) (q (w 0x136c290868702f6 0x1934234836705d2 0x40413082810432 0xa9c238861508ae) (w 0x17c37d83c10582 0xcbc25185830802 0x100c16c82d50be2 0xfa42d786190b92)))))) (q (q (q (q (q (w 0x103c2218315087e 0xb563038059081a 0xafc16cc2a90bc5 0xcb42a3805b065f) (w 0xc5430382d508e3 0x103c21f844307d2 0xeca16ac059081a 0x100c38e84fb06ce)) (q (w 0xe643a844a38b92 0x804343c5e309db 0x1bea344c6110c0e 0x1a2416cc58305b2) (w 0x110418a860707e2 0x186402c840d081e 0x122430a848d0be2 0x1152344c6110b5e))) (q (q (w 0x25c0ec80c10122 0x1a2e1608299092e 0x764080868503c9 0x16c24b8547012e) (w 0xa9c251868b00ae 0x115c02c85c9055a 0x186430383bf078e 0x82c25f84a28d0b)) (q (w 0xafc1f08051084e 0x181c1df83c70d0a 0x13e2251c61904c2 0x83c0f28455012e) (w 0x7cc23f84fb085a 0x11a41d68367082a 0x40413d82190c9a 0x128c18b831d0a8e)))) (q (q (q (w 0x100c130820109da 0x52c22b80590b92 0x184430383bf078e 0x2643cb44a38c32) (w 0x128e1f484a289f3 0x166410186870c21 0xffc30385fd0946 0x17c430c84890c2a)) (q (w 0x89c2ea44a3891a 0x78c00f8097043e 0x44c098814f03ce 0x160c2e4840302d6) (w 0x25c3db46858b32 0xd9c216847e8d17 0x11fa359c457075a 0x148c24d871b0852))) (q (q (w 0x1acc23384170a42 0x1724201821f044e 0x1d4c2f146b388ae 0xeb41d883670d22) (w 0xc6418b86b30c9a 0x17c2e4840305b2 0x122430a85990b06 0xf0424685f10c32)) (q (w 0xb6625183e90802 0x181a1d6c1d703c5 0xb662d7868905b2 0x186430881fd0d0d) (w 0x185416c86070b5e 0x16bc24685f10912 0xe6c213847e85b3 0xb5616c82d48947))))) (q (q (q (q (w 0x123a16cc0290e05 0xb5423082690756 0x18441f8832e891f 0xcb42a3805b0c0e) (w 0x10342078441062a 0x19643d6432f80b2 0x15c02881568b5f 0x178c1548637057e)) (q (w 0x19661df814b0b92 0xae418f87830415 0x1cec1e3805b00a2 0xa643d74687877e) (w 0x10ac3ce82bd0852 0x30c06285e30552 0x17f41df85c90d0e 0xcc41ce83488d0f))) (q (q (w 0x13742f186898552 0x1a1c075831f0a0a 0xefc1e386590e76 0xfa41ff86070bfa) (w 0x1724201814b065e 0x1eb2197c5f10c32 0x11412a8027011a 0x1b5406180c5044a)) (q (w 0x9dc336827502a6 0x1bec2a381b501d6 0x17242018315065a 0x1a1e02f861107fa) (w 0x1752359c49b0a41 0x54c00f81d70362 0x44c0988685029e 0x18dc15e829507aa)))) (q (q (q (w 0x5ac0ee85e30552 0xff42e4840d0806 0x5ae2c1805f0c22 0xaf2342c18f0c99) (w 0xe042f182a90b8a 0x10040b58599014e 0x110402f861107fa 0x17c430c85830d0e)) (q (w 0x1034207805905aa 0x45c0d8815282d7 0x140e281831e8b33 0x123c197816b0c0d) (w 0x2cc352416b85aa 0x4ec15885c0865f 0x17c41968546891f 0x1862352c0ef01d6))) (q (q (w 0x103420784430d0e 0xc0427d468780b2 0xee41db836706d2 0xa424b86870be2) (w 0x30c0628043011a 0x100c37d805f0582 0xc5421f83e90b92 0x103420784430d4a)) (q (w 0xc5432c468780b2 0xffc2fe860707d2 0x10fc22186870b06 0x1966206840f00b2) (w 0xedc343c3990bc5 0xb540b586588e8f 0xaf41b285c482d7 0xee232cc2a90c8a))))))) (q (q (q (q (q (q (w 0x1d4618c82c105d2 0x25430c86590bc5 0x160c02f83fd018a 0x17c416a80ef0c22) (w 0x181c0b58615090e 0x9540f0822c8cb3 0x3140a9820902fa 0x6d4201827704ea)) (q (w 0xcb42a3805f0c32 0x10fc1f4858302d6 0x196422182d50d4a 0x8b602c840d081e) (w 0x17c41dc83650f8d 0x110c18a86a5045a 0x164206840f0cb2 0x8b60b5861505aa))) (q (q (w 0x125c14c80270795 0x30c062878d011a 0x151e1df86110b92 0xc6414b86f70771) (w 0xd5c31085e28b07 0xae410545e3876a 0x13ec261854700a2 0x1a1c1db85e309ee)) (q (w 0x100c1df87370b06 0x1d1a201c0ef0b92 0x17f41ff8441062a 0x130e02c840d081e) (w 0x15c028849509a9 0x100c3034547836e 0x3bc30c814b0986 0x100e30a84870be2)))) (q (q (q (w 0x3bc20183f70985 0x184424386190be2 0xc5423844038c2a 0xee41b2846e88e3) (w 0x1a9430384710be2 0x10fc22183e9062a 0x5ac30a822d0806 0x164206840f05aa)) (q (w 0x5ae129871080b3 0x8b622c835508cd 0xb5605680af0941 0x100e22d821f08d1) (w 0x125a206c2010505 0xa5c15d42ab8556 0x95412984ce881f 0x1036130840c887f))) (q (q (w 0xf8a22dc0a50d35 0xda418d44718892 0x66c0cf83e28637 0x160e01581528987) (w 0xb5425082b10699 0x178e1ac84548b93 0xd242f8c3030e4d 0x105423445fd873e)) (q (w 0x54c0ca81408c0f 0x1140a74141829e 0xd36057804f069a 0x101420587430b59) (w 0x8ac0b484e28817 0x88408f81e882d3 0x138e27582568457 0x132a275c2250c0d))))) (q (q (q (q (w 0x83422a46078efa 0x160e01285828c23 0x54a30ac0210dfd 0x502010c021004e) (w 0x11741664027897a 0x18660bd81528283 0x120a025c0730095 0xeb232cc45f0412)) (q (w 0x12242d343ad843e 0x7642504687890e 0x1a9617584168d37 0x8e20b8c05902e1) (w 0x16433b423980b2 0x8c602c82308cef 0x97211dc0590475 0x164117425d80b2))) (q (q (w 0x8ce02c8232845f 0x4a11bc059046d 0x1640e3401380b2 0x5e02c8016838f) (w 0x1c5a00dc0590035 0x16434146f780b2 0x1bfe02c87208d07 0x11e232ec0590cb9)) (q (w 0x8f412e405980b2 0x2d40fd423d891a 0x23e047845484bb 0x11e60ce819b0d89) (w 0x11a2114c49b0451 0x3f43ae4717889a 0x1cde00d851c8e43 0x4c00d80170a61)))) (q (q (q (w 0x19fe07b867e8e8f 0xafa206c1cf0819 0x6c286403b8076 0x135c105477d8026) (w 0x1f1622681e28f07 0x1cde00980170e6d 0x1f1e10d8221099d 0x17023e4c0b30a21)) (q (w 0x5c23e9c2630ef6 0x36403587d5819a 0x1efa3ebc23901ba 0x9940b847d98252) (w 0xefc10547db84ce 0x1ef23efc4bd0fbb 0x5c3be47bd8442 0x1f860a2825c8efb))) (q (q (w 0x1f8e05980b50a65 0x1f6a3f2c17504ed 0x1efe11b87bf024a 0xb0220cc19f0831) (w 0x5fc0f147e785ca 0x12043e182708fd3 0x121c19083ba8f87 0x1976246865c8fd7)) (q (w 0x199e3ed866702e1 0x9c235dc48d0d75 0x3e432e47ed8da2 0x18bc35d840c8cbb) (w 0xb9415d462f8756 0x2d405985d085cb 0x8a60c082288fdf 0xdd42bb47f1833e)))))) (q (q (q (q (q (w 0xc8c19485768fe7 0x121c19683bc8feb 0x1fde1d38576877b 0x1d2a3fcc3a70fd5) (w 0xffc1e847fb890e 0xe424e47fd8836 0x33c2bb40398a66 0xe161c287f28fff)) (q (w 0x3023f6c2550fd9 0x146a3f9c0af00a2 0x2d428e451b892e 0x1acc20b48018166) (w 0x200e06780d68d67 0x41a317c2690c5d 0x20160f281e70442 0x10fa3ffc7ff01c5))) (q (q (w 0x7342494807893a 0x8240be8168839b 0x7a42b0824e82fb 0x124e03d8170849f) (w 0x15862bd83f90bd5 0x15c23d1c7a30c05 0x18b2404c59307f2 0x1ac40b8462d8382)) (q (w 0x1b961f786e49017 0x10b2406c1d903cd 0x203e241847f04a6 0x11d421187db1015) (w 0x13e02780c28847 0x542405c06d05ed 0xfbc126405380a6 0xc3e0bd830e849b)))) (q (q (q (w 0x1e72334c6f10cd1 0x6940d3479d87da 0x69e11c8422834b 0x1daa211c23908e5) (w 0xe943fb481181d6 0x1f6c14286668fef 0x199e06780e2850b 0xeea409c11903cd)) (q (w 0xc8c1dd481581f2 0x3e43fb83ba8647 0x7b611b81ec902f 0x1e442be83eb0afd) (w 0x15ec1f985ec8f23 0x19c613586709033 0x165240dc3f10bf1 0x8dc239481d87e2))) (q (q (w 0x206e1fb881a846f 0x1302127c11b049d 0x8ae11581e90242 0x9ca40fc0af0695) (w 0x27c31e4821887e 0x1da61c687688c7b 0xc5c15c86a30ea5 0x6fc14046a380ae)) (q (w 0x208e13082450846 0x3720d6c1ad0e31 0x39a412c067014a 0x222413c3a700f2) (w 0xc3603c80e7061a 0x8aa0d1c1a302e1 0x9ac11548298f8e 0xa64268482b84aa))))) (q (q (q (q (w 0xa8a268c1210f2e 0x941e542f185e2 0x20b60eb81e48f2f 0x7a2349c09f0d25) (w 0xa423f2c2210fca 0xa7416f80170036 0x1bdc19f482f8542 0x20c607782728def)) (q (w 0xd22419c0b90ec5 0x1c3a146c28b051a 0xd3c31a85bd0606 0x176412a87b08b7b) (w 0xc5c3a983310f4e 0x1254013470f8732 0x1ec607c87ea804f 0xa6a41ac0bd0581))) (q (q (w 0xb8c15e483789de 0x13e057804e9073 0x11ca397c0af0e5d 0x122e1c682450916) (w 0x18d41a5819f0c49 0xe3433c45bd8b7a 0x1d4438783b69077 0x26404b83990de2)) (q (w 0x20943498038907b 0x3d42f782190f8e 0x9cc12987008073 0xcc41a5469384ee) (w 0x1cc0424701873a 0x14dc04a85c4904b 0xddc19c4537849e 0x20fe08d878e8673)))) (q (q (q (w 0x15a2420c44f0691 0xd840734569848a 0xc3603b830d01be 0xd8608d83fb02a5) (w 0x1522421c7930b3d 0x20fc2f6484580b6 0x16442f9857b0bd6 0x211e32d8536907f)) (q (w 0x208a3f9c7f30981 0x208e2a6837f020a 0x14da3bec3270ef9 0x14de1bf865b06fe) (w 0x16e43ce84450df5 0x164c2b884010b2a 0x180a222c59b1012 0x1e8e3d185890a6e))) (q (q (w 0x11ca21dc3fb0875 0xe243da42338466 0x13443f9437786ee 0x19e21c4c1e9023e) (w 0x1d223f9c37f074a 0x1fcc3638809883e 0x202436146c786fe 0x1ec2361c37f0fe6)) (q (w 0x162a3d8c37f074e 0xf2436948098a6e 0x9340ea878f052e 0x9361df83f70236) (w 0x9321e4c7930b21 0x1e742298331084e 0xc6426e46d38c42 0xcc421384bd0486))))))))) (q (q (q (q (q (q (q (q (w 0x189c310879d0f06 0x16042c486a10552 0x21261df83eb0aea 0x1b4a425c7690b69) (w 0x1d7c230884b0732 0x212408d878f0822 0x1d7c2b485aa8ebf 0xb3434d824c8ebf)) (q (w 0x1b4c1758299073a 0x17b441f8795091e 0x211c1bb85f705f2 0x16ec2f7857b0ac2) (w 0x9360ee84610ebe 0x9143a286db0a85 0xe64310862504a2 0x17ac2d486030bf2))) (q (q (w 0x7dc21e424d849a 0x1e743c784250822 0xfac2c4811b0552 0xdde3de87b283ef) (w 0x10a437c869b88a6 0x10ac3ce86270c42 0x1b6e37986f107d6 0x7dc1cc87610da6)) (q (w 0x18340fbc4610802 0x3bc02f883c8803 0xfe43b0838d049e 0x9340fb84010afe) (w 0x15841c6884683ef 0x7ea0fbc1f70af6 0x2ac3128251040a 0x10bc3138621026a)))) (q (q (q (w 0xe643c8826903ba 0x7dc2f586030bf2 0x74c29c41f7849a 0x1e4c2c584450e8a) (w 0x9360fb88430732 0x93612681f70791 0xcc422e86210cd1 0x2240268599047e)) (q (w 0x108c0c981c100ee 0xc741b2853901ea 0xed43d58315062e 0x165c2a783f7076e) (w 0x167c077858d0732 0x7dc12687930ae2 0x164a126c1f70792 0x7de0fb824d0f26))) (q (q (w 0x8ac18781df0f1d 0x1542cc424d84ee 0x7dc1c6874a849f 0xc3e154867483ef) (w 0xb521e4c1c102e1 0x1e241db440180aa 0x189637886168ac3 0x19a22b0c3990ac1)) (q (w 0x1c3c31080210362 0x3bc1db85610d3a 0x19d61cc834b015a 0x11fa369c0670545) (w 0x12240fb44198832 0xc2c15e41f78756 0xe342d5830b8552 0xd440fb857300be))))) (q (q (q (q (w 0xff42b946f98756 0xd3a0fbc6f903ee 0x1884154844f0f06 0xcc4310857e8df3) (w 0x16042c485610a26 0x612387c28d08c2 0x1eac1db8461062e 0x18323a2c625051a)) (q (w 0xa343d586210cea 0x1d1419883590c4a 0xed43d5870f076a 0x1a841acc3b703ee) (w 0xd1c37683408c4b 0x17c34e80c3012a 0x18941c683ab06a2 0x7de0fb80ef06b2))) (q (q (w 0x1eac28982b70f99 0xade2b083b5076e 0xdba0fbc74f03ed 0x1be419884bd09fa) (w 0x128c27d43598c42 0x1be42258331097e 0x18121b7c6f10c42 0x1d02225c4070f3a)) (q (w 0x1e7421584dd033a 0x9414d444b8896 0x1f0227ec2bf0576 0xaec17484fd09e2) (w 0x103c22544fd8772 0x25c250440f8552 0x1bd42b445138132 0xd0c1f046258b6a)))) (q (q (q (w 0x7fc3204675889e 0x11841b786248c83 0x1eac14681f70296 0x190c351866086df) (w 0x1814244823304be 0x16ac10085630b86 0xd941db87ab03ee 0x8ce1b7860d076a)) (q (w 0x97e34881210f2d 0xedc0fb814b06b1 0x3121acc461076a 0xedc14686a3107a) (w 0x18142ca860d0f56 0x1e0a119c23306b2 0xd1c16a80230a6a 0x8e26280bf018a))) (q (q (w 0x8c04c80970b91 0x19d43bd83e48047 0x149c011844f0686 0x13f2011c4dd059a) (w 0xe5c1cc82a9081e 0xe642eb86170726 0x175c01183190466 0xe640fb814b0c2e)) (q (w 0x167c1198393072e 0xe6430682330732 0x8e0fb86410466 0x3a410082450c8d) (w 0x18d405d830a8467 0x50c13f842506a2 0x10e402c40bb83a2 0x108c04f873f0e7a)))))) (q (q (q (q (q (w 0xe340e880bb0fae 0x8cc2a885b50a76 0x3bc07481f70756 0x16d202cc02301da) (w 0x73204fc3990466 0x16ac2a282450402 0x3a40fb809f00b2 0x8e01180ed01de)) (q (w 0x12243b440599036 0x16420d83f10b56 0x1eac0c240598046 0x1f2205dc3b5013f) (w 0x8dc3ed86430fc2 0x18320e6c1ff0842 0xe6415b41f787e2 0x3bc1cc86f10ec2))) (q (q (w 0x164011846103ee 0x16640485a88047 0xf5a0fbc4870f25 0x13c418f829b036a) (w 0xb8c26e84fb0a0a 0xe740dac2bd057e 0xe341854233873e 0x8c2bd835100be)) (q (w 0x8de01185ed1032 0x91624388230ae5 0xdfc3ad848700b1 0x8dc3a78245090e) (w 0x9161bf87fa80b3 0x8dc1bf87fb00b1 0x1bda02cc23703ee 0x20ec07c85190fd6)))) (q (q (q (w 0xe2436d80950722 0x121c1bf82190f46 0x6742b885810aea 0x11cc2be879d0856) (w 0x164243837f0afe 0x6d20fbc74f046e 0x188422783310e76 0xaa402f86fb0466)) (q (w 0x14dc3d185bf0bf6 0x17520dac4870046 0xa64138859f04a6 0x17042cc84990356) (w 0x164c222805f0c6e 0x6d42c685970b72 0x1d3c02c81f7090e 0x17e202cc219046e))) (q (q (w 0x6d624385950a6e 0x7dc0da805908e5 0x1d3c11b848706fe 0x1e4c11b837f0ff6) (w 0x15ca02cc237090e 0x1ec436141b581fe 0x1a1c2b485a683ef 0x15a211bc0230467)) (q (w 0x8da146c0230d0e 0x189a0fbc28d03ee 0x1e0c11bc79d08fa 0x17da146c3bf0552) (w 0x11341bb42b78046 0x1ae4131847f0562 0x1a6a185c25504a6 0xf7c1a783490f1a))))) (q (q (q (q (w 0x190c05081ec8687 0x171c3f087e30a66 0x15020f6c55d03fe 0x20441c484d10072) (w 0x1e74214833b012a 0x17bc2dd83510c6e 0x1e3405687ac8073 0x1a0432584290f7a)) (q (w 0x1a0427c84850de6 0xe6011803886b3 0x15740f682670f7d 0x16441c6803883db) (w 0x8c2f582b703da 0xe43d886c68073 0x201a0f6c05903ee 0xd2c31583330f7a))) (q (q (w 0x1e3c175824c856f 0x20a408f80b70796 0x127422a843f0f8e 0xac415b80ad068a) (w 0xc2c23d834307ca 0x95412983bf0de2 0xade23e879c849b 0x412f80991055)) (q (w 0xefc15b86f1049a 0x1bc41ac424d8016 0x20443d780c284bf 0x9ca15bc0eb00b6) (w 0x20ec14942eb8cb6 0x1d743f583bb064e 0xe4417580e901d6 0x934243837f04be)))) (q (q (q (w 0x552126c00b08c2 0x18dc11b828d0f1a 0x8de02b827c82ab 0x2c0a582a902aa) (w 0xadc01482bc82ab 0x1c8429c805b1022 0x1f3c21584290722 0x1e4c1df85b90f3a)) (q (w 0x5541bf84870016 0xe40f6814b049a 0x7920aac05903ee 0x131c24a82210132) (w 0x1be40578453097a 0x93631b86270c42 0x2bc3d982210365 0x1c8418883e70a86))) (q (q (w 0xaa4126839108fa 0x95412985fb0016 0x157c2e381cc849b 0x20ec3fc8708839b) (w 0x1f3c1c880f90a32 0x5540e68593049a 0xe41bf848703da 0x206c0fb80590296)) (q (w 0x2bc158834e8073 0x73619987a082ab 0x55e154863702ad 0x6a40d281590ff9) (w 0x6ec133807b0c86 0x14cc3f18145034e 0x15741a8863d08b6 0xe41228023071a))))))) (q (q (q (q (q (q (w 0x1fcc3a3403980b2 0xdfc3fc8749083e 0xe401185ed01f2 0xe612d82168047) (w 0x1660db849b09a5 0xf820d3c0910cad 0x12343b741ed87e6 0x1024203878083ef)) (q (w 0x1cec17e8840842f 0x936246840c848b 0x156a12dc0230b49 0x8c2b5425f8046) (w 0x198c0ca815284fb 0x1cc2146c11b00be 0x8743d442938362 0xd9c16642b1844a))) (q (q (w 0xe6432287ab056f 0x139c12c84570dfa 0x9660778309098e 0x30c01e803f07c9) (w 0x2640f3403d8f1a 0xc2e07586a885d7 0x163a126c0ff0499 0x5ec0a643438046)) (q (w 0xd2208bc1170dca 0xb920a6c33106aa 0xbb40c742e585d2 0xd2e31983a0868b) (w 0x1cd21acc10f07a1 0xc04257436f8e76 0xe261f882be86ef 0x153a144c10f0511)))) (q (q (q (w 0xa242a743938e66 0x86411183928513 0xc3c2b14393821e 0x64008850d0797) (w 0xe7440f43d7802a 0x25c1b5849d0662 0x1aaa204c5010132 0x61e0c683d5030e)) (q (w 0xd22206c381067d 0x1252207c331045a 0x1440ab4421812e 0xda41dc415780ae) (w 0xfd418744238632 0x10ae1cb834e861f 0x10e602880410185 0x11161c583790025))) (q (q (w 0x11ce0c0817b04ed 0x1aba0d8c1b10d5d 0x85406e447b87fa 0xb8c14d421581ae) (w 0x80c0e7815c8933 0x5dc0ba81e889a7 0x14e402e838889e3 0x165418a832d0b72)) (q (w 0x43608683ba80bb 0x10c21c4c2ad0579 0x1c9a0dfc43d037e 0x6fc2234431884a) (w 0x15c0288496837f 0x1be03782f6887b 0xaea20cc4190905 0xe6c18b847f0606))))) (q (q (q (q (w 0xe6c18b83b28607 0x119c3f88726862f 0x115c0f9864d0412 0x130c240439b81de) (w 0xe6e1cd83b489f3 0x1964257822504ad 0x115c2418727033e 0x19e2274c4f709d2)) (q (w 0xde440144fd86f2 0x14160bb82748a03 0x19ba286c073010d 0x6f60de81c70462) (w 0xefc365803d0f59 0x108604c8420838f 0x68a122c2fb0489 0x12620c1c2130306))) (q (q (w 0x5fc1e286a50e72 0x67c04d41a38056 0x1e9c0f984190cb2 0x1e0a04dc457073a) (w 0x84e1a78349089e 0xbee1b882c306d9 0x1d921b6c0230ba5 0x20bc1e7437180be)) (q (w 0xc1c1aa86548a6b 0x9c424184810332 0x1d0c17684610d9a 0x14de111864d08ae) (w 0x194a114c2090451 0x193423487c305da 0x115c235835508ae 0x14e636281f3060e)))) (q (q (q (w 0x42a29dc3931061 0x1eac1da83b706ce 0x105c14c82ba8217 0xa6620384f705fe) (w 0xb9433282e70efd 0xbfc01d84968577 0xcc419984af0532 0x1494393834f0692)) (q (w 0x133c18484cb0f52 0xa660cf87268077 0x3f441342e583e6 0x153e245862e8a87) (w 0x8a2244c4890ad1 0x101c38a4229880a 0xa1607a82848abf 0x10aa08bc3ef022d))) (q (q (w 0x4040de43ef854a 0x10ae04b880c837b 0xf20abc05f02ad 0x1bc4274403d87d6) (w 0x71e1f581c689d3 0x5722b4c3f10c15 0xe22c9c1cf0402 0x205201cc23101a2)) (q (w 0x202068c375074a 0x8940d943758822 0x17061fe85868b6b 0x14bc166839d0831) (w 0xd5423541418282 0x1ac06d445988b2 0x170e196872481b7 0x1c9a180c3010be1)))))) (q (q (q (q (q (w 0x161a17ec2ff05fa 0x67c1f345878046 0x126415e45f18336 0xdf439b45f9857e) (w 0x33c3b9461786e6 0x18be1f586ea8c4b 0x100605f84010189 0x167a319c39905c9)) (q (w 0xec41cd46358732 0xa410983350d3a 0x1d4c15e84bf0a5a 0x55c0ce84fb09ee) (w 0x90c1f082450632 0xd3c217844f0662 0x16342cb86350c42 0xd0c2ce82a907e2))) (q (q (w 0x109c27486848487 0x16742c685970576 0xaa41f083310686 0xafa31ac3f1089e) (w 0x14a426e843d1072 0x11da26ec3350a4e 0x940288495097a 0xbfc1b782bf0df6)) (q (w 0x16342cb863509ba 0xf840ce83330662 0xfc422782a907ca 0xbfe16a86c8804b) (w 0xdbe14b84a50581 0xc3a14fc29f0681 0x72c1e443e1852a 0x125639784a08793)))) (q (q (q (w 0x84a1cbc3970e3d 0x11cc0404213897a 0x9641b384e9094b 0x1bf40f983b50f56) (w 0x115c07786d50c66 0x8a423542598732 0x1bea114c4570cca 0x1ac34b452787fa)) (q (w 0x19341a280808c6b 0x2041b484168c83 0x42c292826b0c9a 0x1bcc0f986330612) (w 0x63c3d246438732 0x20742dc82bb0f52 0x1e9c240839f04aa 0x16342cb816b0e4e))) (q (q (w 0xd0c2ce84570b1e 0x1882323c3ab0b36 0x192e2cd8025804a 0x192c1ce82b10d09) (w 0x165c40e85b90576 0xd0c2ce83ab0b1a 0x109c214858f0b36 0x9621cec6470b2a)) (q (w 0x16742c785970b1a 0x164212cc59b0686 0x163a12cc259073a 0x6641f342438486) (w 0xd0e2f88275032a 0xeca12cc2590b3d 0x16521cec3690cbe 0x162a121c59b0486))))) (q (q (q (q (w 0x15c41d9c259049a 0xf9e2cd859507e6 0xece12183b30b21 0xa040d181ab08f5) (w 0x4341b2821908ce 0x92086c4570776 0xc3c37d810d0722 0x9842cf805d0552)) (q (w 0x122c2ce859501fe 0x12341f383b30ae2 0x9642c582430b22 0x1952012c58f0b36) (w 0xba4335405d86ce 0x286050870c821b 0x1caa121c6150db9 0x1dc07a80e501aa))) (q (q (w 0xba61bc86a684b3 0xece195841f05ed 0x1892005c00b0b9d 0x87c36743bb874a) (w 0x38c18980de87cf 0x7f60fe80248627 0x7ea117c22f0049 0x92023c049008e)) (q (w 0x1d40d440498b9a 0x139c12b4075828e 0xfce0bf81e8828f 0x177a2b8c2270102) (w 0x8c2ed458b8046 0x163e01185dc8b1b 0x51a0b6c36902d9 0x16460f98147898e)))) (q (q (q (w 0x1a4a2cac0990d15 0x25c24e81ad0f8e 0x11343a145978132 0x26404b84948b37) (w 0xc261128308892b 0x10022cdc59b03c9 0xfbc27d4401892a 0xfbe04b80b9087a)) (q (w 0x972002c0050049 0xa9401d425d84c2 0x111414f44958cd2 0xd540c2429f8026) (w 0x19dc0124185876e 0x111602b869086ab 0x11a226dc4db106d 0x92234c2270fd2))) (q (q (w 0x264060459d8b96 0x129421f459f80ae 0x29e0538024894b 0x193a2dcc5730446) (w 0xfbc06145cb8446 0xd9c1da43ef817e 0x185631b843c8b9b 0x2ac13083a50ccd)) (q (w 0x8c3094625820a 0x1d0c0ba87c48c8f 0x192e110847304ee 0x92123c2470049) (w 0x7bc0124125824a 0x4ae095802483df 0x920f8c1f10049 0x27401240a38146)))))))) (q (q (q (q (q (q (q (w 0x80e1018024813b 0x92093c1270049 0x8d401241ff83fe 0x4a60948024846b) (w 0x812096c12d0049 0x774098420583ba 0x92e12580248263 0x92124c2490049)) (q (w 0x48c01241eb83d6 0x4be09780248247 0x92329c6ad0049 0xbcc01245678ace) (w 0x196e341802485e7 0x9232fc72d0049 0xdec01246638eaa 0x199e3c9802486f7))) (q (q (w 0x922e3c5c70049 0x18ec01240a98152 0x19ae3ec80248c77 0x85211ec23d0049) (w 0x134c01241dd83ba 0x134e2ac8024842b 0xafa012c0a10049 0x7a2050c2fd0602)) (q (w 0x2cc2954559822a 0x1adc040466f816a 0x204a13cc21904f2 0x8d40f846758132) (w 0xc2610e8308846b 0x193404084590689 0x125c3d584fa868b 0x96a33bc099016e)))) (q (q (q (w 0x96e2f382330916 0x161a2e0c54f0b81 0x16cc2fa854f0cda 0x16cc2e0825b0046) (w 0x66c12d80230bea 0x186212dc255032e 0xbb420b454f822a 0x42e38d810a8b83)) (q (w 0x2a230cc6fd095d 0x46c2e042a18542 0x17060b283ad0806 0x163211ec0ff0479) (w 0xcbc28e467986fe 0x1a0e02485b08d03 0x63a2cdc2230b35 0x1604407817b0f16))) (q (q (w 0x11ac04082ed0aea 0x1a16393842708ae 0x64c15884c70425 0x3e406c80cd02e2) (w 0xaec321857b0702 0x15342c082a907e2 0x4b4112821d0aea 0x9a410c85b903e2)) (q (w 0xd142be85870446 0xe7c2ba85810f3a 0x84e2c387870e4e 0x8943d9874f07c9) (w 0xd2422783310d0a 0x84c23e82a902aa 0x161c2c0825504a6 0xd1415d82b08427))))) (q (q (q (q (w 0xe641cf84290e9e 0x84c0f986c50552 0x84e2c385750b02 0x1294139421d8afe) (w 0xa0c13c8280844b 0x15e410e858884f3 0x115c24a421d8ae6 0xa0435886fe8563)) (q (w 0x98407f854d091a 0x502252c219043a 0x1624134814189c6 0xaa415285810aea) (w 0x15f622c818e89c7 0x115c23582ed09c5 0x161c2c484a50102 0x15f2271c579043a))) (q (q (w 0xbb41d585750b02 0x16e62c4845708d6 0x8bc296840903c9 0x15d42a68419091a) (w 0x83c2dc85890756 0x115c23582ed036a 0x161c2c484a50102 0xaa4152821d04d2)) (q (w 0x15f417241b58af2 0xbb415281b509c6 0x1294040845708d6 0xeac2bc85870b12) (w 0x63a0dac5810aea 0xeac2ba8581073e 0x1394287420f8b12 0xb941b5822f84ae)))) (q (q (q (w 0xeac04082ed041e 0x11ac0da814d04d2 0x8742c48457094a 0x110a271c5790b0e) (w 0x1bfc31282f90efa 0xd3c1038425031e 0x123410784e30e4e 0x10442a681b5029a)) (q (w 0x20422b846b05da 0x15e42c38589094a 0x8742c085750756 0x7cc22c820e836b) (w 0x20423582ed036a 0x161c2c48457094a 0x87c23541b58af2 0x19541b381410452))) (q (q (w 0x15d42c082690552 0xe740f986330f0e 0x161c180839908ae 0x1720a0c1b50af6) (w 0x5042b986450426 0x1e1c2ba85810602 0x15ec1cc839d0c66 0x1762c38457036a)) (q (w 0x3bc10985610ca9 0x18cc3c385750b02 0x161c22b8399073a 0x13a433b81e48283) (w 0x81c251857e840f 0x2bc0a085730092 0x19441a784530662 0xe640e6839d00ba)))))) (q (q (q (q (q (w 0x161c2ba858108ae 0x7c202ec1b50af6 0x1742c4412d825a 0x506036872a80bb) (w 0x186202ec05d0af1 0xda41b3817b0daa 0x1d0c07787ed04ee 0x6d622b82230c9a)) (q (w 0x1762103c3950b99 0x1c4c24d871b0532 0x105c18b85210a46 0xe2c394420f88ca) (w 0x17602e85848427 0x87603380a301b9 0x11c2114c50504e5 0x1b1214cc6d1032a))) (q (q (w 0xff402942f98852 0xc061c1863e80a7 0x179218bc3a70645 0x16742e843238c4e) (w 0x15ac37083550c76 0x1fba1a7c1ff0fc2 0x17421a7c34f0b8e 0xe0e02e806300c2)) (q (w 0xbf4213839f0609 0x105e335805c860b 0x312221c0430cad 0x1b4438c405580aa) (w 0x13dc16682250612 0x115c078831b040e 0x8960e7805c81e3 0x1e7a094c12900b9)))) (q (q (q (w 0x58402e42fd85fa 0x826104871082c3 0x1d32184c3070abd 0x7bc1338705016a) (w 0xa2432d832f067e 0x150218dc381014e 0xdc2a9445981de 0x28c09181ef0432)) (q (w 0x68418640378fc6 0x1f6c1aa856703f6 0x4bc095859d09a6 0x11c18641238146) (w 0xcbc0e082670a66 0x17d401b81230cb6 0x3bc2ae85f70b1a 0x3a418d80eb08b2))) (q (q (w 0xdc07785f2806f 0x19c2b380848247 0x1fd41a780a3025e 0x99c03b83bb0fde) (w 0x4bc2b5865a825f 0x4be07480370246 0x4bc0d0c0eb0a91 0xdc0d0412f806e)) (q (w 0x1fdc03688248343 0x18d43ed8285008e 0xc36196856b00e6 0xeec395806d0aed) (w 0x7ec2a1834f0292 0x174218dc30d065a 0x1f6c1aa812b0c76 0x15ac186831b04ce))))) (q (q (q (q (w 0xdc091812f0342 0x434317403781d2 0x121c33341238826 0x170c03687f68257) (w 0x362097c25900ee 0x37a0d0c0cb013a 0x29c06c425980e6 0x2d42a1801681b3)) (q (w 0xc6c148833e8637 0x33c05380dd00da 0x3660d0821d01b2 0x1f6c03580a701b9) (w 0x7e406f40d981b2 0x1f6c03b85c301aa 0x3820d0c24706aa 0x362070c0e503ea))) (q (q (w 0x3a401b81a10702 0xcfc1f0854481b3 0x36429f80a70702 0x3ac01b81ff00ba) (w 0xbdc14a83d681b3 0x1741fe850105be 0xa9417e40e58ad6 0xb7c1a9818f0343)) (q (w 0x1741fe80e500da 0xe042b585650aaa 0x212072c1ff014e 0x1e4070806501aa) (w 0xbb420880e5074e 0xe4c0f8846b0102 0x7422b832d014e 0x43c2b7856d0ab6)))) (q (q (q (w 0x36400c8011002a 0x3ac01b81ff01d2 0x17d2042c12b01de 0x92c1e4827f0862) (w 0x4d40f8823506aa 0x29c23d866d0226 0x17cc2ae81ff00ba 0x2142fb80eb08b2)) (q (w 0x17d206ac0ef006e 0x35413681f30b1a 0x3bc04285f30bee 0x3662c685f281ab) (w 0x18d4070862d0fa9 0x54c1928079009a 0x84c17481130f6a 0x29c10c826f03e2))) (q (q (w 0x17d42ed839f068a 0x3a406a839101b2 0x3ac22c81ff00ba 0x17dc2f7855d0b76) (w 0x20640778037010a 0x7fc07780850be6 0x121c1804037806e 0xec15482b0810b)) (q (w 0xe7c1a2403b8de6 0x13ac04087ed0076 0xeac12685510726 0x158a01dc3f708ae) (w 0x15ac01d805d061e 0xb8414a82870a16 0xa7413e851d0a22 0xa442b782910a56))))))) (q (q (q (q (q (q (w 0x14c415483708077 0xa541ff85d100ba 0x366154856281ab 0xa5402e85d106e2) (w 0x1c142c9852b0522 0x14ac06a82910222 0xa8a070c03b0546 0xdd41ac403b8076)) (q (w 0x8c28e839301aa 0x14ac2b582910aa2 0x15bc01d829101c2 0x81c11f403b8522) (w 0x115c1cc80d58dfa 0xa4414a83ca81c3 0x36415e40e58a56 0xa4407d808b009a))) (q (q (w 0xbc4072805d039e 0xa54383801d05ea 0x14ac151803b0a66 0x104c070856e81b3) (w 0x1e2c339817b032e 0x154407783930a76 0x142c011851d01b2 0x14441488295050e)) (q (w 0x15ac295803b0a66 0xfb429840d98522 0x36606c851101c3 0x2041c985930a29) (w 0x147408883fd00ba 0xd6420887050cfa 0x15ac1f480d90522 0x396148856f0522)))) (q (q (q (w 0x26421e83890941 0xb3427d81f1012e 0x2041b483670432 0x25422b84a30cca) (w 0x39429884110ade 0xa54382803b0a66 0x43e148850b050e 0x4ae02e830f0a55)) (q (w 0x14c4087835907fe 0x43e14880d9052a 0xb9c1ff803500b9 0x1994208820f06b2) (w 0x193c113821f0a3e 0xa441e082870a16 0x14cc14a80e501b2 0xec434e41358076))) (q (q (w 0xec41604153806a 0x7440af804d018a 0x4d40a9805d07fe 0x1c1c00e81110e0a) (w 0xa5407280d90522 0x19ea09ac03b0a66 0x7442a8815f01de 0xa2402e820307fe)) (q (w 0x11b20a9c11102a6 0xf442a884110726 0x4ac08883ff042a 0x74298813502a6) (w 0x39438282950e0e 0xec29980d90522 0x97c2b6401d821e 0x762e88291003a))))) (q (q (q (q (w 0xee28e825f0ad5 0xb6c16b80230aed 0x14ac28e803b05a2 0xe60b780388077) (w 0xc5a052c0a5053d 0xfec14640d981fa 0x43e20286b281cb 0x1c4a088c4070ca9)) (q (w 0x66414c412b880a 0x54e1f587d2826b 0xc120afc4570fd9 0xfdc1b7416f855e) (w 0xf61df803c82f7 0x17204dc2c90135 0x71402e41978386 0x496092805c8333))) (q (q (w 0x1720e1c3ff00b9 0x74402e41c58402 0x6ee0dd805c839f 0x172031c06300b9) (w 0x49c02e406180c2 0x7460ff805c824f 0x1720a1c14300b9 0x51402e415982b2)) (q (w 0x1760ae805c828b 0x4ca0a4c14b0291 0x52c09841338296 0x1960a580648263) (w 0x13720a5c14b0409 0x153c040415d880e 0x4a41e941f5844e 0xf4c0c5813083f3)))) (q (q (q (w 0x10a427c418b879e 0x8060e183d283ff 0x16ba0fcc1c303f1 0x3941b083ad0082) (w 0x39602f811b0d3e 0x43c11581550cd1 0x147c0af85fd0f52 0x118c176845303ae)) (q (w 0x166c0f281e902fe 0x142c14382230b96 0xa0a0bfc52b0076 0x984101c225038a) (w 0x892102c1e90236 0x86414081ab0a0e 0x6ae13083f7040a 0x62c098843707a9))) (q (q (w 0x147a0e4c2250392 0x44c1ea84110102 0x724140821903d2 0x7413081ab0a22) (w 0x145407f848d0076 0xcfa07fc5d102fe 0x3fe07f8095003a 0x5fe07585b51041)) (q (w 0x11a207fc38101fd 0x108426380af0c56 0x18cc22b825709ce 0x51a0d5c39903e6) (w 0x18cc1d681ab0ae2 0x14cc28f839903e6 0x142c01d852b01fe 0x2bc31541ab850e)))))) (q (q (q (q (q (w 0xd02102c1e50982 0xd94102809506a2 0x71413d82190c9a 0x804288811f0242) (w 0x944319801d044a 0x147c1cc80f703e6 0xec143850b0a56 0x47e08980ff0a66)) (q (w 0x72421a843304f1 0x46c288818b07aa 0x3dc0d58113023e 0x1e1c0f9842504a2) (w 0xec00e851f0732 0x145429580ff0a66 0x47c0da851e823f 0x14cc01d850b050e))) (q (q (w 0x12428a40ff81fe 0x1663688058823f 0x54c19885c90a5d 0x48631b82a90896) (w 0x137c16684a905fd 0xafc39d81210d12 0x18dc1e3823702ae 0x3fc28582870552)) (q (w 0xec0708531077e 0x1eda070c5d10a56 0x14420a9c6890876 0xb6406140e181c2) (w 0x17c01b804f0d3a 0xa1c298830f023e 0x7407f80e103f2 0x40c35e401d8a56)))) (q (q (q (w 0x40e03381cf01c3 0x1a40cb80630115 0x1cc031868080d3 0x47e07e808b010e) (w 0x35a007c00f00c9 0x3c01d802d019a 0x5c403980fd06fa 0xd8a007c56d00ee)) (q (w 0x1cdc1b983a501a6 0x1dc2b68171001e 0xd34013400f80f2 0x114c0ec81d70baa) (w 0x18040ea869f0236 0x184c0c883d50432 0x6340b985e70ba6 0xbc018802d0152))) (q (q (w 0x1a04045804d003e 0x1cc045811f001e 0x1e430b80fd010e 0x1102007c0fd010e) (w 0x109c131401f8386 0x6640dd8170805f 0x12340e184468077 0x1ce193841d044a)) (q (w 0x122043c1bd0a19 0x1c41ea80330262 0xa74039832705ee 0x17e2019c41d06fa) (w 0xa74405407189ea 0x1ce20e832906fa 0x186c11180a70819 0x15241858219010a))))) (q (q (q (q (w 0xcc2d8829d00e6 0x10740e185348067 0xce01982d3059e 0x9a016c02d00c9) (w 0x3040ec87d10082 0x17c08d87b909a2 0x10c06040278d3e 0x124c2e8403f807e)) (q (w 0x38c07380cb019a 0x1ce17185028087 0x20b2042c12903dd 0x18404140a9843e) (w 0xa142e8819700d6 0xbe2041c0f5065e 0x130c1bb40d384aa 0x10b424082630e4e))) (q (q (w 0x552071c457077e 0x91409040e78732 0x55c1e38237057e 0x3f61df83f10552) (w 0x72082c1050a31 0x4e00d80170026 0x1d4a00bc1c50cb9 0x188422983310cea)) (q (w 0x92409281ea8037 0xd5c2f1411f83a2 0x4c603c8012824b 0x22a0aac19d0f65) (w 0x55e07a806b032e 0x195a029c13b00a5 0x1afc0f8413b89ae 0x91c096418b8146)))) (q (q (q (w 0x11ac0c08466825b 0x16e02d85468303 0x18c06b80cb01fd 0x1dd41c5806d00c2) (w 0x5400e4063839e 0xaf2008c0190022 0x6141dc4015887a 0x59409584028033)) (q (w 0x1dd409880888197 0xc94009408981ea 0x3fe0e787750112 0x4c623f86710909) (w 0x7b20c2c20902d1 0x128c21382a70892 0x65e06683128323 0x5f60f2817d03cd))) (q (q (w 0x4ac279829b0605 0xeb40ea85230232 0x75c201821f0b82 0xd9c1b4845702ca) (w 0x6ae26b80b08333 0x11d207fc0f501fd 0x4411c85ff0836 0x72634c8548837b)) (q (w 0x12e03081450095 0xeca0f5c43907c9 0x3b43b541ed866e 0x806113855883f3) (w 0x81615382ad0b29 0x722103c4890b61 0xac14d420981da 0x90408080da841f)))))))))) (q (q (w 0xcac036808681b7 0x1522043c01101ee 0x83c17541018412 0x4400b42098536) (w 0xe2c1bc8012802f 0x84e36c8150841f 0x8e20b8c01102e1 0x441aa42158022)) (q (w 0x8c60088230843b 0x1f6a11ac0110cb5 0x4414242398022 0x60e0088182847f) (w 0x10a11ec0110479 0x4404140438022 0x46008803a8107 0xee09c813502a1))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026874047126208553),(4,84030527453283572114432018),(5,67),(6,1805979735667294212),(7,623989789551823229361815781480),(8,12483698728),(9,14631420108),(10,14647183207374101430290),(11,15101075496),(12,307041169856022777004009472032),(13,2150190462048136699010205729857577),(14,9798992004),(15,8781713154505847472168),(16,468400752277233669),(17,16979533911),(18,1134989028707237940),(19,262474724126350168241903837204),(22,81922811281449),(23,4685941425715100115014),(25,125909182554232),(26,57179973910569),(27,4362502177),(28,120409476784302),(29,4685941425711475925000),(30,544992186538917895),(31,4764893191),(33,67102393526067035731165304),(35,104465953792135),(36,1581108),(37,891795199323332648),(39,47831507533831),(41,544992182982221831),(42,22542136016901),(44,314473646126955815360006520848),(45,19949084011750379718066185),(46,8560118009300832780328),(48,79723788034088),(49,7563885727534887116840),(50,75325540171817),(52,7674624745369370665000),(55,8707854109071898083461),(56,15053011593488519725060),(57,262472305868950137101928120336),(58,8781505959783715446919),(62,101166210342935),(64,69827377856572),(65,8191029988394598858792),(66,1031425479670136872),(67,990904630916554887),(68,981899079788404872),(71,549493036112060435),(73,10067542163),(77,314474552821518707808121888812),(78,10000425012),(79,2515281263461055165612601259868192),(80,572025879132758024),(81,10000310324),(82,119861264629893),(83,1220660),(84,68723436593172),(93,307041169856085833995996643360),(101,309515236287600690278674423861),(104,140752589643984),(105,572025879065534511),(106,1416267481563032150045984118791972550156320800),(108,1153045214430617745),(109,990898032504684689),(112,1013406682913538184),(113,172884213733463819398723349341585698930732),(114,20771337627079353574700221342639341572),(115,572013784035155975),(120,314474552821496182661750202385),(126,38085775548871432930517058),(127,119856499327016),(128,79172891058270),(129,1013389639879270440),(130,1153045214564819137),(131,10773348923201055662084),(132,170161456337575601869779096912309474443270),(133,551278538441917069414191843611657147613216),(134,68727664648261),(135,4021840609816753848364),(136,33551455035463848864268334),(139,463926289976598566),(143,139099831173160),(144,2555883222683184024679523463741444),(145,4612235524109293625421),(146,53882311630898),(147,90718635196456),(148,125905154768936),(149,32946918338680239438708780),(150,125905692426292),(151,557135888831655108978899296376),(152,38387453479834795056046100),(153,1026915284114505769),(154,572014334193311791),(157,257522661627163358180719869956),(159,1324083581899038726),(160,936861434180272273),(161,11745419304),(162,11208286248),(163,3910998008641085620268),(164,95668719894569),(165,105565531840553),(166,51133398310982),(169,1416241616946128259159331978041594020624482310),(170,33551602465282556351012870),(171,936843839980765224),(172,101715899654184),(173,972858891896332348),(174,2555858464184223903071265800699922),(175,572025876515356719),(176,8560118003803140194344),(180,37480611406061045989883948),(181,69826370871355),(182,2576175538225075449395465035399212),(183,572025879065714767),(184,12483674284),(189,563016480653418504),(190,307041168638461093199873425428),(191,122106193817080500771586065),(192,68727664771117),(193,12819341489),(194,314474250737655756293862178860),(195,8449599685440746815636),(197,990895282853027892),(198,1067474069577007252),(199,32040076413534073967444034),(200,4686017986908496977961),(203,932349589020999830),(204,2576175536109233886111737078784041),(208,66496380887076301768941647),(209,59928820097061),(210,1076456528276422791),(211,3173213815732541898756),(213,84024181849908702689288210),(214,571992889958408224),(216,468410098394669092),(217,35738154803217),(218,38388006936217794929762357),(221,11879702568),(222,1139531663681716324),(223,9445795942808659017921),(225,15638241320),(226,12953526312),(227,164714279950016639465063052577125869699076),(228,648584323549347872),(230,6308945939),(231,11879456808),(232,12415565864),(234,454896551270432809),(237,1801492083522560018),(238,623988277804234894565006475317),(245,3837386691973973540871),(246,76472675635411556584530060),(247,101166076821556),(248,103365100077108),(249,69827377741886),(250,38388006927186405009727496),(251,1013431976714698945),(252,6509723665),(254,12953526324),(255,4686022491058282971183),(256,562979093499682836),(257,1153027620230922280),(258,262474421489111940856354873365),(259,16979525696),(260,11953940561512599298098),(261,88859885128367218314510342),(263,1810638),(265,17614380473222771239911257080391139336),(266,16980091054),(267,66527634972742),(270,12685000756),(274,12953460776),(276,35738289020960),(277,2150185501824687082370019671310342),(278,68726725271643),(279,1571791458552725550),(280,12953559214),(281,139103254085696),(282,12349456436),(283,57181383213061),(284,1564844),(285,1013422079700615318),(286,123708011642932),(287,122057334636689),(289,257511477366028790703046410246),(290,468430991934496847),(293,16980090932),(295,3837377666631099293701),(300,7010483408622471749767),(301,4686031507602916499503),(302,106115221471367),(329,562985690569449504),(333,1459221259950268420),(336,125908846420020),(341,14647106646730057334788),(345,16040648878),(347,1010196854899879905402200621122),(349,572025879132741702),(358,15053020595190753755202),(362,1842020080779714564),(366,495453140528382039),(370,69827377741871),(377,125358822285364),(381,191323345518685),(388,4095636603756207259692),(389,35738154770449),(390,68008866475800429675470968),(391,56630687858729),(392,4058752127208035762198),(393,932349587209011350),(401,65977610649622),(407,147),(410,1648386740299874350),(412,139102919524548),(417,3837386676580475330592),(421,262472306053458114634320543810),(438,68177841807427),(440,66525151658025),(445,140754468692020),(449,657605269384003624),(450,123709890871416),(455,140754468577468),(459,53332153065504),(461,38388006936217796809031732),(462,563017030140936269),(465,311992929976338370547801489474),(470,68723436593188),(478,9335065932173967360145),(481,37782953708079925550268453),(486,468430992873914404),(499,68725651234869),(503,2150175605558739445819580080193558),(505,490925348289355796),(512,15089828501749435277344),(513,68726724976693),(516,8214690355266556165292224770646037),(517,105561505751093),(519,563009333156831302),(523,125906698272808),(524,13503588686185123004494),(528,1769950940997263366),(529,68725986926624),(533,3557064723),(534,314470321470415540720478142508),(535,468430992404308006),(541,55531914207237),(542,218257487446025),(543,14905541226988472623148),(545,3173159772537013551108),(546,3557031941),(557,125908847100037),(564,563017027187785773),(568,554003234286264358),(569,59927746158624),(571,1324083581899038729),(572,69827377356839),(573,66523675041828),(580,2072769),(581,16980385985),(583,4464575992130506661895),(584,1751936540138848260),(586,778601282009826237391265603347612465114491582186443358252),(587,1787965337157812228),(588,1459221260285812740),(590,1823994134176776196),(591,3318039),(593,572024229798355023),(595,3252501),(597,3252503),(598,2662705),(599,262470492037476332793191841836),(600,3219739),(602,3350817),(604,3252517),(607,3252519),(608,2150098844208105591415719610859524),(610,3350823),(611,1769972931565568044),(612,1787960941393371154),(613,1783483730447679532),(614,563017029805056045),(615,1819512527466643500),(619,468430992672219143),(620,3350833),(621,262473514794756239832709087236),(624,8389484636),(629,563017030409134125),(630,55615273738284145050394711),(632,29140346839060),(633,3318085),(637,14610298737421724516418),(638,1818843),(639,3318097),(640,120407261872268),(641,262472305868950137102397882384),(644,3318111),(649,1842008535035191302),(653,1580799754298769412),(659,66525822763049),(667,38388006918186353922916405),(668,314474552821518694062750154812),(670,563000534513369133),(679,4021858611570007154696),(683,2150098844208105591415721020260358),(687,4095636594410358423596),(688,572010484829118496),(692,138546787590249),(696,572025875709927444),(699,119860593524856),(705,468412297619251205),(709,16979533926),(711,139103522725988),(712,314474552821482664165749669932),(715,2576128482901764983543865538682886),(716,3837377666631099293704),(718,103366442131508),(719,3556950021),(721,17282012711237326575327518455906025508),(730,68723839180817),(734,38387158331941711203450884),(736,13429792686745225437225),(738,14765162565),(740,123616465476733269268643844),(741,563000535318700052),(744,80273342496888),(746,2150190453584585897409895756611588),(748,69825498669118),(760,468430990793498671),(764,11953958589105315053572),(771,32040297616812779986280454),(776,441397847553171506),(778,1787985682753929225),(785,16980476092),(787,56631157776406),(788,4685972948162437439538),(792,88518739886144),(793,572025878663061551),(794,936843840987472014),(795,6912925715),(796,2875675),(797,103366442246196),(798,16980312211),(800,314474552821491685659997913148),(802,572010485164728385),(803,68177841971287),(804,4685972947612547407904),(805,562985691106353184),(806,69827377725500),(808,572010484829143110),(809,16980312116),(811,3173137230899041058820),(812,69825297096763),(815,1026922426577354792),(816,10133700616),(817,125906430500916),(818,69827377856604),(822,57177826205734),(823,10134519894),(826,29140413915141),(827,144295842370696156140246871918623695454214),(828,139103052963936),(830,139103792046244),(831,10805051408),(833,8053588020),(836,69825901322327),(838,2751725590),(839,572010485164728352),(842,7674638263316085088398),(846,2751725588),(847,55528894308390),(850,1639370194458026028),(855,57177826205732),(856,12752224443),(858,56630687973398),(861,141302344679488),(864,544996034964398118),(866,69827377872958),(870,16912310332),(872,69827176046639),(873,1026932878448140429),(874,572025876515348512),(875,101166815166614),(876,32038895664264827462058000),(878,2435204416456364179460),(879,58830852235300),(881,32038858743756181790359570),(882,486445391383175204),(883,468430992672809039),(884,7674638256168252850309),(887,96114288681857373589422126),(889,69825297129531),(892,10847153946333620658216),(894,572024229395554336),(896,69825095983126),(897,2435204417556077133828),(901,468429889805295621),(907,68726724984883),(909,122408425186410819356295234),(910,119688342092277903713206338),(913,1153045214564843680),(915,69827377872990),(917,936844940499099788),(919,5838733319),(929,563017030878896181),(936,468427692728123400),(937,262471701406067351385574752260),(939,563003285842878496),(940,69827377520690),(945,5839020054),(947,8120721449),(950,123153825849411),(952,6979870728),(954,923334691372802184),(955,15638233129),(956,1067410293070250020),(961,88859885128367218314510359),(962,262470492332655769768214151186),(963,572025879535558743),(965,53330676514864),(967,544994935452770340),(972,468430988847120391),(973,495453140528414807),(974,60480052568151),(979,69826371084375),(980,2576128491667288936085707345477676),(981,53332622811168),(985,32038674249289998237229062),(989,69824827506767),(995,14905446628856040955950),(997,53330676531248),(999,572013783833829438),(1006,88859885128368867581952006),(1007,118478567708927282362253318),(1009,123155436830816),(1010,292763115857379348),(1011,468425493705162760),(1015,10134519928),(1017,16980386011),(1019,123710025072760),(1020,1139534415548506272),(1023,67102983966009075858325624),(1024,138548599619708),(1026,722987208486467894123423760388),(1032,4362240017),(1035,9445746396615688159352),(1047,125908712800453),(1048,53330676531260),(1049,47833252274185),(1050,468418346275315733),(1053,16980361435),(1058,9664659465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732400,get4 s2732400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x100209cc0cd02e1 0x1d409c424181e6 0x1ba43f785d10626 0x1d619280790c6a) (w 0x179430483990645 0xb3c19088168273 0x7dc1c88322848f 0x1fdc27e857683ef)) (q (w 0xe0412381f7064e 0x4e42f98609091a 0x9ea09cc61d0b62 0x17420fbc0f70462) (w 0x83c0528577010e 0x1dc01c8170810f 0x21c06780db01be 0x3ec1978075041e))) (q (q (w 0x1e1c080842503a6 0x81c30d861d0732 0x179409c82610156 0xe61d583510b62) (w 0x1de24681050ffd 0xefc08d8779037d 0xc9c01985ff0eee 0xe0412380770fee)) (q (w 0x80c246860907ea 0xe42f98631091a 0x16c409c82610156 0x6940ac867c8073) (w 0x50c03d81a903f6 0x6f43f7801d04ce 0x18f41e081c308b6 0x1b4c19c4077871a)))) (q (q (q (w 0xe0c044808b0eea 0x4041db80f5062a 0x1ac203bc63d00ee 0x6ec008821504ca) (w 0x3bc2f2839900ee 0xb52008c61b0c3a 0xda416683ef088a 0x3bc22b868f0946)) (q (w 0x1ee1c180fe80ef 0x443ab80770c39 0x3bc1a8860f0b9e 0x179430480390be6) (w 0xb34289869c8023 0x1cbc1db86890632 0x187407783970732 0x179430785cf0c12))) (q (q (w 0x4600885f30072 0x1de3fb883b0aed 0x91c03b841f08dd 0x4430d848706fe) (w 0xcbc27e807a80ef 0x8fc034808280f7 0x33c037857680d3 0x1940c680d70062)) (q (w 0x1e40708385005a 0xb60e5869500d6 0x152403d80630fed 0x26404b849d02fe) (w 0x173c39780c5012a 0x4407c82230c1e 0xc62f2803900ee 0x2cc3f783830205))))) (q (q (q (q (w 0x1a607c806880cb 0x1fdc3ba832f0705 0xcb40e7806500d2 0xe401880eb0a92) (w 0xc630e801101f2 0x1a639785970189 0xb619680f90059 0x7ec3fb81410291)) (q (w 0xc340168239047e 0x35a037c32d01f2 0x33406080950702 0xb4033872b02e2) (w 0x1bc05580b50fde 0x1a40758549065a 0x179430785cf01f2 0x9a4018814b0022))) (q (q (w 0x8fa016c61d0072 0x3fc0ab8065074a 0x2114196805f009a 0x972008c011005a) (w 0x72016c01d028a 0xb540384031816a 0x1360ce83e48073 0x1c6a022c0450bf1)) (q (w 0x14415f40658576 0x1140a74069855a 0x133c0f084f3093a 0x1d9c1fe83e708d6) (w 0x162c30540458022 0xc058859e80df 0x1c624585a48007 0x31402880570981)))) (q (q (q (w 0x1c603885e680ef 0x187a001c003020d 0xdac270407b8046 0xaf2041c2c50596) (w 0x21e26d84fb0556 0x792044c8330ee1 0x2e401c408b8e2e 0x7cc18486c48073)) (q (w 0x4dc08440a5828e 0x11ec0a881e103be 0xff417286d1073e 0x115c04b805f0022) (w 0xbb420485228163 0x11405284030b82 0x115c04b809900be 0x1ea42de40458162))) (q (q (w 0x46c072817b075a 0xff405881f5008a 0x25c04c805f0022 0x12bc2f886c4808b) (w 0x1a2415d8571085a 0x2a415483f102de 0x14f407140b18022 0x63c043845307ce)) (q (w 0xb3404c86150b92 0x1a2415d80b109f6 0x18dc15483f102de 0x110c15e40878022) (w 0x1bc00840b38186 0x2e63c283c2816b 0x33611384150101 0x35e294871d0831)))))) (q (q (q (q (q (w 0x115c368847902a1 0x2940cc83e681b7 0x36c0fa8767036a 0x17b400883fd00be) (w 0x8ac01f82bc81bf 0x7641e2843d07ee 0x7940f484cb021e 0x1d0c176815f0ae2)) (q (w 0x44111864d08ae 0x15c405480a4807f 0x9ec10c815a814b 0x8940e2826101ee) (w 0x7140c981f681c3 0x1e1c2f740e384c2 0x25407040e5880e 0x16ac11280e3014a))) (q (q (w 0x177c05a835101ca 0x38400b85aa81c3 0x37e07280de81c3 0x36c3b380450149) (w 0x11600883fd00be 0x101c041822f0d89 0x37c1d5804502ce 0x3841fe805f01b6)) (q (w 0x1162ef8011016a 0x9a420581b50bd9 0x1eec32040838eda 0x11a405b84530e02) (w 0xfc204843f0c96 0x9a4205853704a6 0x1d0c111864d05da 0x20c1d5800b08ae)))) (q (q (q (w 0x183405a85df008a 0x169424485e6808b 0x104c03480028107 0x5b438d86650632) (w 0x127c25c86c503e6 0xfc426784cb028e 0x442b880a90bc2 0x10f40d580c08007)) (q (w 0x7fc26784cb093e 0xfc421581e708a2 0x9ea052c5e10022 0x9440f28219038a) (w 0x10a40ff86c508a2 0xfc433f80a50006 0x2a40fc822508ae 0x4404180450ae2))) (q (q (w 0xf940ff87b28007 0xc1458007051e 0x441f880a90ae2 0x11404185e108ae) (w 0x7cc15680648007 0xfc42678147093a 0x108c086883480cb 0xe5410240a58632)) (q (w 0x10a436287270be2 0x441f88457014a 0xd9c05c80ca816b 0x75c1d6840307ce) (w 0x13ec26d80148173 0x3342668367040a 0x29404b80990946 0x19400883f108ae))))) (q (q (q (q (w 0x128c2f080b50172 0x115c05280970132 0x2c00ac01107e2 0x176c02280830006) (w 0xe2f485a5002e 0xefc36086290f95 0x12e426a8805036e 0x4426584c70f66)) (q (w 0x4d412a87ca8017 0x764048800a80cb 0x178403b86570436 0x1443f280bf1022) (w 0x19407780c500ae 0x2e2db801107e2 0x4c031806d03d9 0xef419680d901a2))) (q (q (w 0x14fc24380f9070e 0x2c40885e70bb6 0xa6a005c003008a 0x1d4405981c709e6) (w 0x20c402d8253087e 0x3bc04b80990f16 0x442f083f100ca 0xab401e85f880ef)) (q (w 0x132c279849d087a 0x1dc10d87c70107 0x3bc04b80990bc2 0x1de00883f100ca) (w 0x82c1f182b90c91 0x14421084bd027e 0x30a052c01107e2 0x78c22880a50276)))) (q (q (q (w 0x884114878b02ea 0x3bc04b809900ee 0x16dc00883f100ca 0x1de15685f880cb) (w 0x71c052c4f3093a 0x96c129843f00b6 0x16e1f8827304ee 0x117c108835d0191)) (q (w 0x12c426381d70de6 0x2d613881b709aa 0x17e414b802f063d 0x12741568069057a) (w 0x2d2017c4f309fe 0xbc21f8271026a 0xfc402d80eb017a 0x1a604b80990022))) (q (q (w 0x20e1f88083099d 0x20c09a825b04e9 0xe8205cc01107e2 0x11c4373813d0a36) (w 0x1214240844908ba 0x9ac01787c70852 0x86c05c80eb017a 0x442f083f100d2)) (q (w 0x1a603280970132 0x81205cc21b0171 0xae423e82ef06be 0x82c06383e3056a) (w 0x12cc06182fb08ee 0x125c32b8517097a 0x441f885130842 0x7aa062c0970132))))))) (q (q (q (q (q (q (w 0x114422980c5055a 0x5d40bc81e3089a 0x1784114827708e6 0x8840b1816507e2) (w 0x1fe400940c58022 0x19e43f980630027 0x31407485db0a7e 0x1a411081b30bce)) (q (w 0x2c03280950022 0x2e2db80450006 0xa2c00384bf0fb9 0x15c401f84cb021e) (w 0xbb406983f10152 0x44111864d0102 0x34c36a8082807f 0x2d4017843e80c7))) (q (q (w 0xfc403180eb017a 0x25c04c822301a6 0xbe00881b5007e 0x18402581a50565) (w 0x19c00e801f0cde 0xcbc0ee81cf065a 0x3a42ed853f0bba 0x5cc32584eb0b6a)) (q (w 0x118413481b5005e 0x1044326836508ae 0xfc04a82230102 0x11400185e10016) (w 0x75c32587b2803f 0x1dc43ac83e5017a 0x7c1458007051e 0x178400580d3007e)))) (q (q (q (w 0xc008804507e2 0x66c0be40038bd2 0x194421787cf08a6 0x85c05883f10732) (w 0x17d2005c0110552 0x5c2d9401f8046 0x2c00bc01f0046 0x4415482170162)) (q (w 0x189c21386768017 0xfc41cc80e705ba 0x1a2415482170c6e 0x5c008402f8022) (w 0x85c005802f010e 0x27a005c0110552 0xe640778645072e 0x7411d804a802f))) (q (q (w 0x19c03682391002 0x73c196800f00d6 0x7c011854b065e 0xfc40588811002e) (w 0xaa410b800b0d12 0x2e402d400f8022 0xe435a40178022 0x5d40f1878f08a6)) (q (w 0x5c110847304ee 0xbc04380990c6e 0x44154821707e2 0xafc1cf8072802f) (w 0x2dc05e8627057a 0x3c017801701d6 0x85c1f886890016 0x17e2005c0110552))))) (q (q (q (q (w 0x12ec24884f300a2 0x1040aa400f896e 0x114c3cd83e50d6a 0xfc408381e708a2) (w 0x5e00882a9042e 0x11443cd815507c9 0xac0f481e7044e 0xfc40008057057a)) (q (w 0x4405482a9042e 0x89c1f9808a8003 0x3f4000800f002e 0x18dc1f882a90152) (w 0x2c008807b0022 0xc1c026815c8003 0x1ad4188844f0662 0x18dc15483f10c4e))) (q (q (w 0x10843ef400f8022 0x26400780af0072 0xfc4154800b0002 0x15c419a40018022) (w 0x67426287b30a5e 0x1e6c1f287830152 0xa3c1b687630112 0x85c00082c7000e)) (q (w 0x1141f880030552 0x13c40b440018022 0x1abc0f481d7026a 0x3bc1f881190cea) (w 0x1842001c0110d3a 0x1e0c2816907b2 0x10ac04881e5022a 0x304001865703b2)))) (q (q (q (w 0x17c01d87670bc2 0x4434e80ef07e2 0xf7c3624003855a 0x80436c814702a2) (w 0xec2f080030152 0x3bc0fc83f100be 0x792001c0110d3a 0x135c36c84510cb2)) (q (w 0x2e00883f100a6 0x2c2ab865902d1 0x45427886ae8017 0x2c0548590802f) (w 0x3bc0018527075e 0x5c060869d03f2 0x17c01d87670bc2 0xe82001c01107e2))) (q (q (w 0x69c003400b88ba 0x3040b481d70cea 0xec00b82ad0aae 0xfc43b385e100be) (w 0x2c24040078022 0x142433683df0262 0x1c3e3826b04de 0x1a7415682a70aae)) (q (w 0xec3b385e1002e 0xc00883f100be 0x79422884d6800f 0x1fc0a8400b8aae) (w 0x115425a83db01e6 0xd2c24c835b09ea 0x75c10686590cea 0x1a740c28169084e)))))) (q (q (q (q (q (w 0xec0058003004e 0x17c06080170bc2 0x149c17183f10ece 0xae008800706e2) (w 0x9bc27985830bf1 0x1c1b8802b0f8e 0xec00580270d3a 0x17c06080170bc2)) (q (w 0x1e00883f10ece 0xe84161810f0459 0x120c2408509084e 0x87c22b84cf028e) (w 0xc00580070446 0x1d9c2f0803b004e 0xfc400b805f0182 0x402285e90022))) (q (q (w 0x82425681b88007 0x2cc18e8053007a 0x1d440eb80190cae 0x17c01d868d0106) (w 0x6441f887670bc2 0x175410940078022 0x11fc0ed84548017 0x6e40a883df07ba)) (q (w 0xab4210800d09aa 0x1784005845f03ae 0x17c04c80970076 0x3600883f10ece) (w 0x124426c81b900a5 0x7542fc84ef09ea 0x3429383af0cb2 0x1c076800b03ae)))) (q (q (q (w 0xec04b8099002a 0xfc43b385e100be 0x1a7c05240078022 0x1d9c1f885d5099e) (w 0x25c04c805f0022 0x179c03882328017 0x13cc03b4007800e 0x170429085230922)) (q (w 0x1c10f83e703aa 0x25c04c800b03ae 0x1d9c2f0805f0076 0x1bba003c01107e2) (w 0x139c22685f907be 0x144c21081e309ea 0x1e640a786e502ee 0x59408a854f0d5e))) (q (q (w 0xec3b38099000e 0x1e00883f100be 0xd741d086390191 0x5ac4188211084e) (w 0x75c379825308be 0x4540d8400d8436 0x1784003800d0016 0x17c00883f10076)) (q (w 0x11400185e9012e 0x1aec39140038002 0x100400f80e901d6 0xe6416680870a06) (w 0x6c1c883150d12 0x9143b3830f05c6 0xaa410b83f10a4e 0x6bc12040078022))))) (q (q (q (q (w 0x1abc054810f096a 0x103c35281a30a4a 0xb8c008876700f6 0x172c03d400b802e) (w 0x9c1d1814d0016 0x6c34e8017075e 0x149c122830f05c6 0x1c154821707e2)) (q (w 0xe2005c0110ece 0x3c00580990242 0x149c12282e3000e 0x1d9c00182a9061e) (w 0x4402283f10002 0x1ea41fb84948003 0x94c1768457021e 0x14e4040864d02be))) (q (q (w 0x1e1b482b68007 0x18d411c819702e1 0x72005c079064a 0x1ac033823904b2) (w 0x3619780cf0a02 0xea44178187047d 0x10b2006c00d041e 0x188a007c79d0d12)) (q (w 0x1f2008c0010496 0x9413980bf028a 0x105c0428219012a 0x56000803703a2) (w 0xaa406180290071 0x5e02f830f0d3a 0xdc0378569002a 0x42e983c10bce)))) (q (q (q (w 0x5402485b2802b 0x432940158002 0x4620d80108033 0x4430d4015802a) (w 0x2740f74011802a 0x4343f340158002 0x43401a401b831e 0x19940c0812b05ce)) (q (w 0x90a012c3fd08ae 0xfc437c40278002 0x1c1b384c50222 0xed41cb863301ca) (w 0xeac1cc8787073a 0x1b54257400788ae 0xd0c0b786890576 0x6c01240298552))) (q (q (w 0x11a00dc45700be 0x74402e81610306 0x740e18001028a 0x105c0e88663002a) (w 0x2200ac0010252 0x132c04684a70956 0xa4c0d686d50186 0x17c2f080370d3a)) (q (w 0x442d280098002 0x17a400080150092 0x65436a8606804b 0x1b74013860d0042) (w 0x2b40008605006e 0x13c14980c3002e 0x1d9c02f80370d3a 0xa5419e40178002)))))))) (q (q (q (q (q (q (w 0x12405385ab061e 0x5c1d583510002 0xf040088015004a 0xc3c1c085c48043) (w 0x12405385ab0b4e 0x7f411e402b8002 0x84015402f8002 0x441e08025002e)) (q (w 0x5e00a83fd002a 0x8e400581c100e9 0x29c0968093001a 0x72421280ab01ea) (w 0xdc1cc87870186 0x17c01280110756 0x18740008017002a 0xa84021400b802e))) (q (q (w 0x198400080f90702 0x4b401982390fee 0xdc00a805f014e 0x400b800b0be6) (w 0x2e00080170d06 0x7f2006c00103dd 0x40f840118002 0x5e00080a6802b)) (q (w 0x92a010c0010145 0x410e40258002 0xce00084c88057 0x1b8a01ac00105e5) (w 0x436e40398002 0xf600087028077 0x8d2002c0010009 0x432f403f8002)))) (q (q (q (w 0x10e000859c8083 0x18ea022c00106f5 0x41cd40478002 0x12600080488097) (w 0xda026c001024d 0x40e840378002 0x14e000811e80a3 0x10fa000c0010315)) (q (w 0x16413a82550216 0x1b5427586fd01e2 0x7202bc4570846 0x3200ec0470086) (w 0x72006c021009a 0x7ec0a18145042a 0x7602880530472 0x19bc00e80570bcd))) (q (q (w 0x17740028051001a 0x2c01b85e10b6e 0x1602485a50bb6 0x8602881430dad) (w 0x344008043807e 0x72023c0510046 0x186c028800d0fde 0x1a00ec005008e)) (q (w 0x1e00280ef0eda 0x142d5805109d9 0xcea003c01d000e 0x5c347836506a2) (w 0x1c2d880ef000a 0x760898014800f 0xd241ef81170071 0xcc42ec87a7024a))))) (q (q (q (q (w 0x2ea01cc3bf0732 0x93c24b404781de 0x1e9c01c80d70abe 0x19143d5804708ba) (w 0x13c0e686f30ac2 0x184c2e983f9035a 0x3bc1cc861b0c02 0xd4400c40398016)) (q (w 0x16ca00cc0050072 0x6401cc5b10046 0x35200cc007000a 0x115c1ce86330526) (w 0x143b680e50732 0x4741e6404781de 0x6843a982950222 0x67c00b83510682))) (q (q (w 0x1c9c1b2836706d2 0x16c41fc804b03e6 0x11c2d485a10b5a 0x6400280070732) (w 0x3401640078016 0x1e02480068033 0x2c2ff858f0c01 0x1400f85f2805b)) (q (w 0x1f8c021401f800e 0x10e0038051001a 0x1c2c22a83310b45 0xce24e8033023a) (w 0x2b4199808f017d 0x16ec1df816f0066 0x132c267804f07fa 0x17ac22b84eb035a)))) (q (q (q (w 0x169c01b86d50bde 0xce0058005000e 0x152023c0ad0d19 0x11c24e804b804e) (w 0x13c26780330c0e 0x1b5402183fd035a 0x16ec2f584eb006e 0x169c00f84570bde)) (q (w 0x17cc0058005000e 0x4400c4033800e 0xefc31b81528023 0x17bc2dd8019891e) (w 0x2c00385eb000a 0x17c050817b0bda 0xfdc1a880350022 0x1c2f5801f0be6))) (q (q (w 0x1772002c00b0066 0xc401040078016 0x36006803f065e 0x6a008c00b0082) (w 0xa400181a10136 0x5c008829307fa 0x16fc1d580370702 0xb400380050bf6)) (q (w 0xbc2d440038016 0x17fc00580050006 0x3e400940038016 0xe1c0128045071e) (w 0x1e2f38005090e 0x24006c0510019 0x1401785a5000e 0x260248038800f)))))) (q (q (q (w 0x1a7431b843b0075 0xdc02783bf06da 0x1bca008c0070006 0x9c11b8607068e) (w 0x30c2cc80ad007a 0xdb4323869d00be 0xfe401b81ad009e 0x4600880070006)) (q (w 0x115c0918767001d 0x125a007c003000e 0x132c30380470096 0x86400e4013809e) (w 0x1d9c00986cd0dbe 0x1b5400783f9002e 0x13ac2308037035a 0x44003800308ae))) (q (q (w 0x24003400f801a 0x6240994009801e 0xa000c001002a 0x372003c0070032) (w 0x600580170002 0x1d9c2d680070b55 0xfe402f80a102f6 0x24002802f0006)) (q (w 0x4ba001c00d001e 0x99c1858549065a 0xe0400082190056 0x3401785b101f2) (w 0x1832000c003000a 0x17a4011861f01fa 0x2c00086030bae 0x10c3a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732400 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1425 91),(R (R (R Z2697 u100 100) u115 115) u124 124),Z4146⟩,⟨Z382,Z1656,(R (R (R Z3233 u59 59) u64 64) u191 191),Z382⟩,⟨(R u78 Z817 78),(R u37 Z1969 37),Z3670,(R u78 Z817 78)⟩,⟨(R u21 Z1085 21),(R u106 (R u78 Z2368 78) 106),Z4028,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z37 1),Z1511,(R u120 Z2794 120),(R u1 Z37 1)⟩,⟨(R u106 Z495 106),(R u106 Z1758 106),Z3327,(R u106 Z495 106)⟩,⟨Z903,(R u120 Z2045 120),Z3810,Z903⟩,⟨(R u85 Z1156 85),(R Z2404 u15 15),Z4065,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u78 Z1540 78),(R u120 Z2908 120),(R u1 Z102 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3503,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R Z962 u27 27),(R (R u106 Z2169 106) u122 122),Z3909,(R Z962 u27 27)⟩,⟨(R u120 Z1218 120),Z2541,Z4088,(R u120 Z1218 120)⟩⟩,⟨⟨Z173,(R u91 (R u79 Z1585 79) 91),Z3158,Z173⟩,⟨(R u79 Z772 79),Z1905,Z3598,(R u79 Z772 79)⟩,⟨Z1039,(R u101 Z2317 101),(R Z4003 u115 115),Z1039⟩,⟨Z1305,(R (R Z2615 u59 59) u179 179),(R Z4127 u107 107),Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1449 21),(R u37 (R u21 Z2719 21) 37),(R (R Z4151 u115 115) u124 124)⟩,⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u120 Z3305 120),Z404⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1974 37),Z3694,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),(R u106 Z2372 106),(R Z4033 u127 127),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1521 u14 14),Z2824,(R u1 Z44 1)⟩,⟨(R u106 Z505 106),(R u36 Z1773 36),Z3417,(R u106 Z505 106)⟩,⟨Z924,Z2052,Z3821,Z924⟩,⟨Z1180,(R (R Z2429 u107 107) u127 127),Z4071,Z1180⟩⟩,⟨⟨(R u65 Z117 65),Z1544,(R u57 Z2923 57),(R u65 Z117 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1879 37),Z3519,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z985 u115 115),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3915 u124 124),(R Z985 u115 115)⟩,⟨(R u120 Z1223 120),(R (R Z2563 u58 58) u178 178),Z4092,(R u120 Z1223 120)⟩⟩,⟨⟨Z285,Z1606,(R (R (R Z3180 u58 58) u64 64) u190 190),Z285⟩,⟨Z777,(R u37 Z1910 37),Z3611,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2343,(R Z4011 u124 124),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2647,(R (R Z4132 u107 107) u127 127),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1470 u157 157),Z2753,(R Z4157 u124 124)⟩,⟨(R u1 Z421 1),(R u101 (R u65 Z1692 65) 101),Z3317,(R u1 Z421 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z3743,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1128,Z2382,Z4041,Z1128⟩⟩,⟨⟨(R u65 Z65 65),(R u78 Z1529 78),(R (R Z2858 u115 115) u127 127),(R u65 Z65 65)⟩,⟨(R (R Z538 u15 15) u27 27),Z1785,Z3443,(R (R Z538 u15 15) u27 27)⟩,⟨Z930,(R u57 Z2076 57),Z3854,Z930⟩,⟨Z1193,Z2450,(R Z4076 u124 124),Z1193⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1553,(R u57 Z2927 57),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u78 Z654 78),(R u101 Z1890 101),Z3525,(R u78 Z654 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124),Z3988,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R (R Z2589 u113 113) u122 122),(R Z4098 u124 124),(R u120 Z1227 120)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3206 u122 122) u125 125),(R u78 Z293 78)⟩,⟨Z797,(R u101 Z1932 101),Z3635,Z797⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2355 u14 14) u42 42),Z4017,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u36 Z2655 36),Z4136,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R Z2777 u56 56),(R Z4161 u127 127)⟩,⟨(R u12 Z473 12),(R u36 Z1728 36),Z3322,(R u12 Z473 12)⟩,⟨Z897,(R u36 Z2022 36),Z3752,Z897⟩,⟨(R u21 Z1133 21),Z2388,Z4045,(R u21 Z1133 21)⟩⟩,⟨⟨Z88,(R u78 Z1536 78),(R u120 Z2899 120),Z88⟩,⟨(R u12 Z567 12),(R u36 Z1825 36),Z3491,(R u12 Z567 12)⟩,⟨Z943,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3901,Z943⟩,⟨(R Z1206 u56 56),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4084 u107 107),(R Z1206 u56 56)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1579 u15 15) u27 27),(R u57 Z3111 57),(R u12 Z158 12)⟩,⟨(R u78 Z720 78),(R u101 Z1896 101),Z3551,(R u78 Z720 78)⟩,⟨Z1029,(R u37 Z2284 37),(R Z3997 u107 107),Z1029⟩,⟨(R u57 Z1245 57),Z2606,(R Z4102 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z335 79),Z1643,Z3225,(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z807 78) 79),Z1958,Z3663,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1079 21),(R u106 (R u78 Z2362 78) 106),(R Z4024 u107 107),(R u21 Z1079 21)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z2662,(R Z4141 u115 115),(R u123 (R u91 Z1377 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1431,Z2700,(R Z4147 u127 127)⟩,⟨Z400,Z1657,(R (R (R Z3234 u59 59) u64 64) u191 191),Z400⟩,⟨(R u78 Z818 78),(R u37 Z1970 37),Z3689,(R u78 Z818 78)⟩,⟨(R u85 Z1104 85),Z2369,Z4029,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z38 1),Z1513,Z2797,(R u1 Z38 1)⟩,⟨(R u78 Z502 78),(R Z1761 u100 100),Z3328,(R u78 Z502 78)⟩,⟨Z906,Z2046,Z3816,Z906⟩,⟨(R u85 Z1157 85),(R Z2406 u15 15),Z4066,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1541,(R u120 Z2909 120),(R u1 Z103 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1875 37),Z3505,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),Z2181,Z3910,(R u91 Z967 91)⟩,⟨Z1220,Z2548,(R Z4089 u115 115),Z1220⟩⟩,⟨⟨Z179,(R u79 Z1587 79),Z3166,Z179⟩,⟨(R u79 Z773 79),(R u37 Z1906 37),Z3602,(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),(R (R Z2325 u105 105) u125 125),(R Z4004 u115 115),(R u21 Z1044 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R Z4128 u107 107),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1452 21),(R u37 (R u21 Z2720 21) 37),(R Z4152 u115 115)⟩,⟨Z405,(R u37 (R u1 Z1672 1) 37),Z3306,Z405⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1983 u167 167),Z3701,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),(R u106 (R u78 Z2373 78) 106),Z4035,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1524 u14 14),(R Z2829 u56 56),(R u1 Z45 1)⟩,⟨Z512,(R u36 Z1774 36),Z3425,Z512⟩,⟨Z926,(R u120 Z2053 120),Z3823,Z926⟩,⟨Z1182,Z2435,(R Z4072 u115 115),Z1182⟩⟩,⟨⟨Z139,(R u78 Z1545 78),(R u57 Z2924 57),Z139⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1885 37),Z3521,(R u79 (R u78 Z645 78) 79)⟩,⟨Z989,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3916,Z989⟩,⟨(R u120 Z1224 120),(R (R Z2565 u58 58) u178 178),Z4093,(R u120 Z1224 120)⟩⟩,⟨⟨(R u78 Z287 78),Z1609,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z287 78)⟩,⟨(R u12 Z794 12),(R u37 Z1911 37),Z3612,(R u12 Z794 12)⟩,⟨(R u85 Z1064 85),(R (R Z2351 u14 14) u42 42),(R Z4012 u124 124),(R u85 Z1064 85)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2649,Z4133,(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2770,Z4158⟩,⟨(R (R Z455 u89 89) u105 105),(R u101 (R u65 Z1698 65) 101),Z3318,(R (R Z455 u89 89) u105 105)⟩,⟨Z883,(R u101 Z1999 101),Z3746,Z883⟩,⟨Z1129,Z2383,Z4042,Z1129⟩⟩,⟨⟨(R u65 Z67 65),Z1530,(R u120 Z2896 120),(R u65 Z67 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R (R Z1812 u100 100) u107 107) u115 115),Z3445,(R u91 (R u79 Z550 79) 91)⟩,⟨Z932,(R u57 Z2080 57),Z3866,Z932⟩,⟨Z1196,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4077,Z1196⟩⟩,⟨⟨(R u36 Z151 36),Z1557,(R u57 Z2928 57),(R u36 Z151 36)⟩,⟨(R u79 Z660 79),(R u101 Z1891 101),Z3545,(R u79 Z660 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2276,Z3989,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1228 120),(R (R Z2591 u113 113) u122 122),Z4099,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3207 u122 122) u125 125),(R u79 Z331 79)⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1936 101),Z3639,(R (R Z801 u14 14) u15 15)⟩,⟨Z1076,(R u106 Z2356 106),Z4019,Z1076⟩,⟨(R Z1340 u122 122),Z2656,(R Z4138 u124 124),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,(R u120 Z2790 120),(R Z4165 u124 124)⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1737 u42 42),Z3323,(R (R Z484 u14 14) u42 42)⟩,⟨Z898,Z2026,Z3753,Z898⟩,⟨(R u21 Z1140 21),Z2390,(R Z4047 u124 124),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1537,(R u120 Z2903 120),(R u1 Z90 1)⟩,⟨(R u12 Z570 12),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3495,(R u12 Z570 12)⟩,⟨Z946,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3903,Z946⟩,⟨(R u120 Z1215 120),Z2485,Z4085,(R u120 Z1215 120)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u91 Z1580 91),(R u57 Z3112 57),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u78 Z721 78),(R u101 Z1898 101),Z3555,(R u78 Z721 78)⟩,⟨Z1033,(R u37 Z2287 37),(R Z3998 u107 107),Z1033⟩,⟨(R Z1256 u27 27),Z2607,(R Z4124 u107 107),(R Z1256 u27 27)⟩⟩,⟨⟨(R u79 Z343 79),Z1653,Z3226,(R u79 Z343 79)⟩,⟨(R u79 Z811 79),(R u37 Z1959 37),Z3665,(R u79 Z811 79)⟩,⟨(R u21 Z1080 21),(R u78 Z2365 78),Z4025,(R u21 Z1080 21)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u36 Z2663 36),Z4142,(R u91 (R Z1388 u89 89) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1446 u76 76) u124 124),(R u37 (R u21 Z2710 21) 37),(R Z4148 u115 115)⟩,⟨Z401,Z1658,(R (R (R Z3236 u59 59) u64 64) u191 191),Z401⟩,⟨(R u78 Z819 78),(R u37 Z1971 37),Z3690,(R u78 Z819 78)⟩,⟨(R u85 Z1106 85),(R u78 Z2370 78),(R Z4031 u124 124),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1515,Z2806,(R u1 Z39 1)⟩,⟨(R u106 (R u78 Z503 78) 106),(R u36 Z1770 36),Z3412,(R u106 (R u78 Z503 78) 106)⟩,⟨Z920,(R u120 Z2047 120),Z3817,Z920⟩,⟨(R u85 Z1168 85),(R u79 Z2412 79),(R Z4069 u107 107),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u78 Z1542 78),(R u120 Z2910 120),(R u1 Z104 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1876 37),Z3506,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),Z2185,(R Z3911 u115 115),(R u91 Z970 91)⟩,⟨(R u120 Z1221 120),Z2560,(R Z4090 u115 115),(R u120 Z1221 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 (R u79 Z1591 79) 91),Z3178,(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z774 79),(R u37 Z1907 37),Z3606,(R u79 Z774 79)⟩,⟨(R u21 Z1046 21),Z2329,Z4007,(R u21 Z1046 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R (R Z4130 u107 107) u124 124),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1456 21),(R u101 (R u85 Z2736 85) 101),(R (R Z4153 u115 115) u127 127)⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1677 1) 37),(R u120 Z3310 120),(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),Z3703,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1111 85),(R u106 (R u78 Z2374 78) 106),Z4036,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1525 u14 14),(R Z2830 u56 56),(R u65 Z63 65)⟩,⟨(R u12 Z516 12),(R u36 Z1775 36),Z3427,(R u12 Z516 12)⟩,⟨Z927,(R u120 Z2057 120),Z3824,Z927⟩,⟨Z1187,Z2437,Z4073,Z1187⟩⟩,⟨⟨Z141,(R u78 Z1546 78),(R u57 Z2925 57),Z141⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R Z1888 u5 5) 37),Z3522,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3982,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1225,(R (R Z2567 u58 58) u178 178),Z4094,Z1225⟩⟩,⟨⟨(R u78 Z288 78),Z1614,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z288 78)⟩,⟨(R u12 Z795 12),(R u37 Z1913 37),Z3613,(R u12 Z795 12)⟩,⟨(R u85 Z1068 85),(R (R Z2352 u14 14) u42 42),Z4014,(R u85 Z1068 85)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u36 Z2650 36),(R Z4134 u115 115),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1481 85),Z2771,Z4159⟩,⟨Z459,Z1712,Z3319,Z459⟩,⟨Z894,Z2011,Z3747,Z894⟩,⟨(R u21 Z1130 21),Z2385,(R Z4043 u115 115),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1532 78),(R u120 Z2897 120),(R u65 Z69 65)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u36 Z1822 36),Z3475,(R u91 (R u79 Z555 79) 91)⟩,⟨Z936,(R Z2086 u42 42),Z3868,Z936⟩,⟨Z1199,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4078 u127 127),Z1199⟩⟩,⟨⟨(R u12 Z155 12),Z1562,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z155 12)⟩,⟨(R u78 Z705 78),(R u101 Z1892 101),Z3546,(R u78 Z705 78)⟩,⟨Z1016,(R u37 Z2278 37),Z3991,Z1016⟩,⟨Z1229,(R (R Z2592 u113 113) u122 122),Z4100,Z1229⟩⟩,⟨⟨Z332,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3209 u122 122) u125 125),Z332⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1938 101),Z3641,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1077 21),(R u78 Z2359 78),Z4020,(R u21 Z1077 21)⟩,⟨(R u91 Z1373 91),(R u36 Z2657 36),Z4139,(R u91 Z1373 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1504,(R u120 Z2791 120),(R (R Z4166 u124 124) u127 127)⟩,⟨(R u78 Z491 78),(R u106 Z1755 106),Z3325,(R u78 Z491 78)⟩,⟨Z899,(R u36 Z2029 36),Z3755,Z899⟩,⟨(R u21 Z1142 21),Z2394,Z4048,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u78 Z1538 78),(R u120 Z2906 120),(R u1 Z91 1)⟩,⟨(R u12 Z576 12),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3500,(R u12 Z576 12)⟩,⟨Z955,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3905,Z955⟩,⟨Z1216,Z2487,Z4086,Z1216⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1582 79),(R u57 Z3117 57),(R u36 Z160 36)⟩,⟨(R u78 Z723 78),(R u101 Z1901 101),Z3557,(R u78 Z723 78)⟩,⟨Z1037,(R u37 Z2291 37),Z4000,Z1037⟩,⟨Z1288,Z2610,(R Z4125 u107 107),Z1288⟩⟩,⟨⟨Z353,Z1654,Z3231,Z353⟩,⟨(R u79 Z812 79),(R u37 Z1960 37),Z3666,(R u79 Z812 79)⟩,⟨(R u21 Z1081 21),(R u106 Z2366 106),Z4026,(R u21 Z1081 21)⟩,⟨(R u91 Z1421 91),(R u36 Z2667 36),Z4143,(R u91 Z1421 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1447,(R u37 (R u21 Z2716 21) 37),(R Z4149 u115 115)⟩,⟨Z403,Z1659,(R u120 Z3304 120),Z403⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),Z3691,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),(R u78 Z2371 78),Z4032,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1518,Z2823,(R u1 Z43 1)⟩,⟨(R u106 (R u78 Z504 78) 106),(R u36 Z1771 36),Z3415,(R u106 (R u78 Z504 78) 106)⟩,⟨Z923,(R u120 Z2051 120),Z3820,Z923⟩,⟨(R u85 Z1171 85),(R u79 Z2417 79),Z4070,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1543 78),(R u120 Z2911 120),(R u65 Z116 65)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1878 37),Z3517,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z979 91),Z2188,Z3913,(R u91 Z979 91)⟩,⟨Z1222,(R (R Z2562 u58 58) u178 178),Z4091,Z1222⟩⟩,⟨⟨(R u78 Z284 78),(R u91 (R u79 Z1596 79) 91),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z284 78)⟩,⟨(R u79 Z775 79),(R u37 Z1908 37),Z3608,(R u79 Z775 79)⟩,⟨(R u21 Z1057 21),Z2332,Z4008,(R u21 Z1057 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R Z4131 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1458 21),(R u101 (R u85 Z2742 85) 101),(R Z4156 u124 124)⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1678 1) 37),(R (R Z3313 u124 124) u127 127),(R u1 Z414 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z3742,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),(R u78 Z2375 78),(R Z4040 u107 107),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1527,(R u120 Z2842 120),(R u65 Z64 65)⟩,⟨(R u12 Z521 12),Z1782,Z3428,(R u12 Z521 12)⟩,⟨Z929,(R Z2059 u100 100),Z3825,Z929⟩,⟨Z1188,Z2444,Z4074,Z1188⟩⟩,⟨⟨(R u12 Z149 12),Z1548,(R u57 Z2926 57),(R u12 Z149 12)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1889 101),Z3524,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3984,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R (R Z2588 u113 113) u122 122),(R Z4097 u124 124),(R u120 Z1226 120)⟩⟩,⟨⟨(R u78 Z291 78),Z1620,(R (R Z3205 u122 122) u125 125),(R u78 Z291 78)⟩,⟨(R u12 Z796 12),(R Z1931 u166 166),Z3632,(R u12 Z796 12)⟩,⟨(R u85 Z1069 85),(R (R Z2354 u14 14) u42 42),(R Z4016 u127 127),(R u85 Z1069 85)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2651,Z4135,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1496 u89 89) u125 125),(R Z2776 u56 56),(R Z4160 u127 127)⟩,⟨(R u12 Z462 12),(R u36 Z1724 36),Z3321,(R u12 Z462 12)⟩,⟨Z896,(R u36 Z2016 36),Z3749,Z896⟩,⟨(R u21 Z1131 21),Z2387,Z4044,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,(R u120 Z2898 120),(R u65 Z71 65)⟩,⟨(R u12 Z566 12),(R u36 Z1824 36),Z3488,(R u12 Z566 12)⟩,⟨Z942,(R u106 Z2158 106),Z3899,Z942⟩,⟨(R Z1205 u56 56),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4083 u107 107),(R Z1205 u56 56)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1574 u15 15) u27 27),(R u57 Z3106 57),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u78 Z719 78),(R u101 Z1894 101),Z3550,(R u78 Z719 78)⟩,⟨Z1022,(R u37 Z2281 37),Z3992,Z1022⟩,⟨(R u57 Z1242 57),(R Z2593 u122 122),(R Z4101 u127 127),(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z3210 u122 122),(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1957,Z3661,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u21 Z1078 21),(R u106 Z2361 106),Z4021,(R u21 Z1078 21)⟩,⟨(R u123 (R u91 Z1374 91) 123),(R u36 Z2661 36),(R Z4140 u127 127),(R u123 (R u91 Z1374 91) 123)⟩⟩⟩,⟨⟨⟨Z35,Z1507,(R u120 Z2793 120),(R Z4167 u127 127)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u106 Z1756 106),Z3326,(R u106 (R u78 Z492 78) 106)⟩,⟨Z901,(R Z2035 u56 56),Z3756,Z901⟩,⟨(R u21 Z1144 21),Z2399,(R Z4049 u127 127),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1539,(R u120 Z2907 120),(R u1 Z92 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3501,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R Z3908 u107 107),(R Z957 u27 27)⟩,⟨(R u120 Z1217 120),(R u57 Z2490 57),Z4087,(R u120 Z1217 120)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u91 Z1584 91),(R u57 Z3118 57),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z771 79),(R u101 (R Z1904 u69 69) 101),Z3559,(R u79 Z771 79)⟩,⟨Z1038,(R Z2299 u173 173),Z4002,Z1038⟩,⟨Z1296,Z2613,(R (R Z4126 u107 107) u115 115),Z1296⟩⟩,⟨⟨Z373,Z1655,(R (R (R Z3232 u59 59) u64 64) u191 191),Z373⟩,⟨(R u79 Z813 79),(R u37 Z1961 37),Z3668,(R u79 Z813 79)⟩,⟨(R u21 Z1083 21),(R u106 Z2367 106),(R Z4027 u115 115),(R u21 Z1083 21)⟩,⟨(R u91 Z1422 91),(R u120 Z2686 120),(R Z4145 u124 124),(R u91 Z1422 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
