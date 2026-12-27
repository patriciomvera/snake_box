import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2692197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (lf 6789194545579406164104) (lf 13893165199) (lf 1135037413930401964)) (node (node (lf 756683911430455428) (lf 16644333688) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318524493969) (lf 9076798002144061472918) (lf 8389615675)) (node (node (lf 117657878806662) (lf 126459138850916) (lf 117657878806662) (lf 117657878806662)) (lf 8389107765) (lf 9298167940976811344076) (lf 3522841)) (node (lf 417827) (lf 14027382981) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 1089541) (lf 98965710602256) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14027432081) (lf 7449747505)) (node (node (lf 10035389090457605734408) (lf 13087703092) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 33538661834773) (lf 6376087635) (lf 141304224653501)) (node (lf 14698111123) (lf 1135011022429913260) (lf 123710025162959) (lf 3457321)) (node (lf 99517413531813) (lf 1044953874766020804) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 1744981) (lf 2056439)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 51133398294557) (lf 3162371)) (node (lf 88521223348365) (lf 1728707) (lf 141302345490593) (lf 3424567)) (node (lf 6912548903) (lf 1679437) (lf 15638257893) (lf 3408231))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 990909030104334484) (lf 25233924200)) (node (node (lf 46732801187861) (lf 15772319828) (lf 46732801187861) (lf 46732801187861)) (lf 12685107355) (lf 123709890978005) (lf 3383707)) (node (lf 14966513807) (lf 1630279) (lf 59930430971973) (lf 3260741)) (node (lf 57727112241161) (lf 14832738445) (lf 1958123) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 7449927727)) (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 136903762043093) (lf 16980598971)) (node (node (lf 18790645768) (lf 138553766936676) (lf 18790645768) (lf 18790645768)) (lf 68723570810925) (lf 9298167940976408625308) (lf 3391773)) (node (lf 1466531) (lf 14564335815) (lf 61029942616135) (lf 3539285))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 1728595) (lf 1657385143260479568)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136125460) (lf 16846135515) (lf 1153060609606910140)) (node (lf 33537050976269) (lf 21475328048) (lf 14967038159) (lf 3244331)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 9076870067985174806694) (lf 3473761))) (node (node (node (lf 2617319431) (lf 125354795368476) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 1531270608053633044) (lf 2056419)) (node (node (lf 14161240211) (lf 876611) (lf 14161240211) (lf 14161240211)) (lf 20804157478) (lf 53332555767837) (lf 3252619)) (node (lf 121508719730829) (lf 55531042021381) (lf 9445746397716005191888) (lf 3277117)) (node (lf 6912532487) (lf 5436448781) (lf 15638257833) (lf 3539303))) (node (node (node (lf 1140924423) (lf 14362001443) (lf 1140924423) (lf 1140924423)) (lf 3288719401) (lf 1540282755446358086) (lf 141303956299993)) (node (node (lf 117108525670547) (lf 125358687682646) (lf 117108525670547) (lf 117108525670547)) (lf 16845889723) (lf 121510733455517) (lf 3293449)) (node (lf 999887088542466190) (lf 12027736546106338197510) (lf 13134568226422340206628) (lf 3227975)) (node (lf 10920940892388331929636) (lf 5436465223) (lf 8389501029) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 53331750395921) (lf 7449927727)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 483379) (lf 15101272277) (lf 1711436586065690716)) (node (node (lf 1270046982634954770) (lf 138553901154406) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 103916399665309) (lf 53332690001999) (lf 3227941)) (node (lf 55528357437477) (lf 15637995657) (lf 61029808136231) (lf 3473751))) (node (node (node (lf 9463472261) (lf 9664552976) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 6107619411) (lf 1657384043480219696)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740181) (lf 14698569883) (lf 210014909087838)) (node (lf 10478164980977407000588) (lf 21475328048) (lf 193520556818524) (lf 3375413)) (node (lf 6641602578041397330052) (lf 1695949) (lf 57731273498665) (lf 3228003))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 121510330785989) (lf 1859763)) (node (node (lf 3556941843) (lf 16644595832) (lf 3556941843) (lf 3556941843)) (lf 16644513972) (lf 68725718556749) (lf 3326211)) (node (lf 8117414157133615939724) (lf 15369609413) (lf 9445746397715736690848) (lf 3408193)) (node (lf 127004935774343) (lf 14027432133) (lf 16712016041) (lf 3408241))) (node (node (node (lf 2751602697) (lf 15301640227) (lf 2751602697) (lf 2751602697)) (lf 3288703017) (lf 1540282755446358086) (lf 1153058410315186392)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 123709890928797) (lf 3227925)) (node (lf 10805813393) (lf 15503909063) (lf 130307497681093) (lf 3195211)) (node (lf 97318121824421) (lf 7449731143) (lf 8389500973) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 15101206735) (lf 131407344681134)) (node (node (lf 13892722831) (lf 15771959336) (lf 13892722831) (lf 13892722831)) (lf 12550824083) (lf 1794139) (lf 141304224768237)) (node (node (lf 12550643867) (lf 16913358972) (lf 12550643867) (lf 12550643867)) (lf 139100905971885) (lf 6376054863) (lf 3309863)) (node (lf 55528894341157) (lf 15637979273) (lf 13208364209366475784230) (lf 3178845))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 14295916691) (lf 811091)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 53332555817045) (lf 141304224751841)) (node (lf 121506572230805) (lf 680003) (lf 141302345490653) (lf 3506485)) (node (lf 1368103) (lf 1695939) (lf 7047258153) (lf 3457381))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 121510330671253) (lf 16712130775)) (node (node (lf 5704491029) (lf 123159530176596) (lf 5704491029) (lf 5704491029)) (lf 4094124059) (lf 105181121531399715726983244) (lf 3457285)) (node (lf 14966546583) (lf 15369543813) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 1384489) (lf 14832738501) (lf 909419) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 1925155) (lf 92918464454789) (lf 92918464454789)) (lf 3288670225) (lf 9076798002144061571270) (lf 1153058409375531192)) (node (node (lf 954862087519248530) (lf 15033262176) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570860085) (lf 139103053717709) (lf 3408153)) (node (lf 123156108116112) (lf 118211393151111) (lf 128108474179749) (lf 3342667)) (node (lf 101716705222821) (lf 14966989007) (lf 139104127590605) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 16040845519) (lf 1957999)) (node (node (lf 1155085) (lf 16912449571) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 9076798001593970114710) (lf 1007707)) (node (node (lf 18790645768) (lf 15301697636) (lf 18790645768) (lf 18790645768)) (lf 4094009373) (lf 8265136760400524181660) (lf 3244315)) (node (lf 811043) (lf 14564253893) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 1409359877) (lf 9664225296) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 123709085556881) (lf 7315726417)) (node (node (lf 97316510998665) (lf 116560312827956) (lf 97316510998665) (lf 97316510998665)) (lf 29140480991253) (lf 8255168603) (lf 141304224522429)) (node (lf 14698373275) (lf 1135011022429847708) (lf 15101321431) (lf 3522857)) (node (lf 95119098552453) (lf 972891882010476680) (lf 8781695141208057757862) (lf 3375457))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 51132995510293) (lf 2023651)) (node (node (lf 12013723795) (lf 15302418532) (lf 12013723795) (lf 12013723795)) (lf 846777897163456660) (lf 68725718605853) (lf 3187075)) (node (lf 103914386137229) (lf 1859779) (lf 141302345474257) (lf 3473719)) (node (lf 56627600613383) (lf 5436448837) (lf 128108608659625) (lf 3424615))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 990910679573102740) (lf 3080313)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 16845873339) (lf 139103322218715) (lf 3178761)) (node (lf 14966841495) (lf 56630687948871) (lf 57731139018789) (lf 3342661)) (node (lf 26940786647049) (lf 15906480269) (lf 1925347) (lf 3473779)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 1712209) (lf 909391)) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (lf 434227) (lf 15101272279) (lf 16846119099)) (node (node (lf 2293768) (lf 15435915366) (lf 2293768) (lf 2293768)) (lf 68723570810909) (lf 1826911) (lf 3440925)) (node (lf 1859747) (lf 15638077639) (lf 61029942616103) (lf 3359063))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 5839167571) (lf 1657385143260479536)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 14832853147) (lf 1153060609606779068)) (node (lf 51129237020685) (lf 2621500) (lf 1008928926708973774) (lf 3260715)) (node (lf 125905424130181) (lf 1044953874766004360) (lf 1908841) (lf 3490145))) (node (node (node (lf 4764803079) (lf 126454307012636) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2539558) (lf 68725987057741) (lf 3260675)) (node (lf 6936696433977169445004) (lf 11953868503918561476612) (lf 8302034753247350751392) (lf 3326269)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 16712016101) (lf 3309933))) (node (node (node (lf 2751537159) (lf 14362632278) (lf 2751537159) (lf 2751537159)) (lf 3288719377) (lf 188022797295698) (lf 141303956299961)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 12550824091) (lf 139103053766813) (lf 3457297)) (node (lf 999903581619568790) (lf 14430101703) (lf 107598382910851810972958756) (lf 3293511)) (node (lf 10920940888539839889416) (lf 6376005711) (lf 7315693645) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 5436448785) (lf 131407143362735)) (node (node (lf 9731956871) (lf 125355600674856) (lf 9731956871) (lf 9731956871)) (lf 417811) (lf 136904298930389) (lf 1711436586065690684)) (node (node (lf 1270064576834273307) (lf 16643981419) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 139100906021045) (lf 6510338135) (lf 3309861)) (node (lf 29139809902597) (lf 14564335813) (lf 13208364209916567371846) (lf 3490135))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 5839151123) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 16846119067) (lf 25636585582)) (node (lf 10478164998020038606868) (lf 1597507) (lf 1585320401457348688) (lf 3391797)) (node (lf 8412490009117514285188) (lf 1679555) (lf 8121032807) (lf 3375461))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 117112149942421) (lf 1728691)) (node (node (lf 5704425491) (lf 16912449603) (lf 5704425491) (lf 5704425491)) (lf 16644513960) (lf 51132995575837) (lf 3350935)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 9445746396616225063072) (lf 3440961)) (node (lf 127005338427527) (lf 14832771277) (lf 1117020816129425576) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 15302156388) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703017) (lf 119311441649815) (lf 1153058410315186360)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 4094124085) (lf 139103322218701) (lf 3277077)) (node (lf 15100813469) (lf 14430036103) (lf 130307497681061) (lf 3244363)) (node (lf 101716168335525) (lf 7449862223) (lf 68726792429645) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 14027448465) (lf 7449976913)) (node (node (lf 113811198713999) (lf 136350717116456) (lf 113811198713999) (lf 113811198713999)) (lf 837768498751226002) (lf 6376104027) (lf 141304224768221)) (node (node (lf 14698127515) (lf 138555109113976) (lf 14698127515) (lf 14698127515)) (lf 139100905971869) (lf 12913153249393756520526) (lf 3375401)) (node (lf 55528894275589) (lf 15638143185) (lf 128108608413863) (lf 3277149))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 14698602707) (lf 811059)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 846777897163571364) (lf 68725987057755) (lf 17249042680)) (node (lf 103914386186381) (lf 811075) (lf 123710025212065) (lf 3522869)) (node (lf 3154452519) (lf 1794255) (lf 66527500738601) (lf 3506533))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 990910679573217476) (lf 16577781975)) (node (node (lf 3556941829) (lf 125358553464916) (lf 3556941829) (lf 3556941829)) (lf 8254890043) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 12819062927) (lf 125908377247941) (lf 15504023779) (lf 3547567)) (node (lf 26940786663461) (lf 15906480325) (lf 876643) (lf 3539313))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 401449) (lf 8191327264458147414166) (lf 2056315)) (node (node (lf 954862087519248516) (lf 15772418144) (lf 954862087519248516) (lf 954862087519248516)) (lf 68723570860061) (lf 121510330736797) (lf 3424537)) (node (lf 1335331) (lf 127007486173319) (lf 130307497435301) (lf 3178833)) (node (lf 101716168319113) (lf 16040730831) (lf 139104127590573) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 14966972559) (lf 909415)) (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (lf 97318457409704) (lf 123709622509781) (lf 1007675)) (node (node (lf 18790645768) (lf 15772450916) (lf 18790645768) (lf 18790645768)) (lf 8389107757) (lf 9298167940976811344028) (lf 3277083)) (node (lf 1351843) (lf 15637995717) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 15101206673) (lf 7315529777)) (node (node (lf 114908697043081) (lf 117659824472116) (lf 114908697043081) (lf 114908697043081)) (lf 33538661720085) (lf 104576584825608357357961242) (lf 139104127525053)) (node (lf 981886983818403986) (lf 12819316910) (lf 15101321423) (lf 3162411)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 9076843046387410583718) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 1531274456545771588) (lf 2023635)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 20804157478) (lf 53332555767885) (lf 3195139)) (node (lf 121506572181645) (lf 1613893) (lf 141302345474209) (lf 3506487)) (node (lf 3154436103) (lf 6241787981) (lf 16712016103) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 14227767331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 1761367) (lf 25233924200)) (node (node (lf 83418980840616371454885892) (lf 138552693194836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325107) (lf 123709890977949) (lf 3211529)) (node (lf 14966841487) (lf 56630687883271) (lf 59930162274341) (lf 3162439)) (node (lf 57727649128457) (lf 8707854109071898083468) (lf 2056427) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 385069) (lf 6510223439) (lf 909359)) (node (node (lf 112710479093893) (lf 116559507521576) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 136904298930391) (lf 2072701)) (node (node (lf 18790645768) (lf 15772467302) (lf 18790645768) (lf 18790645768)) (lf 68723570745373) (lf 53332690034775) (lf 3522845)) (node (lf 1351717) (lf 15638143175) (lf 57731273252903) (lf 3408215))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 6107603027) (lf 1657385143260282928)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 16846151899) (lf 1139548160517701820)) (node (lf 51131384569877) (lf 21475328048) (lf 1843297) (lf 3309867)) (node (lf 125906229502117) (lf 745549) (lf 7047274597) (lf 3514795))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 1531274456545656852) (lf 2056371)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 136901614280873) (lf 53332555702301) (lf 3293443)) (node (lf 8117288054694580748428) (lf 11953940561512599404548) (lf 9445746397716005191840) (lf 3350935)) (node (lf 96218610196615) (lf 7315497029) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 1140924421) (lf 15033172003) (lf 1140924421) (lf 1140924421)) (lf 401455) (lf 188022327492678) (lf 141303956185273)) (node (node (lf 99516339626117) (lf 14362173526) (lf 99516339626117) (lf 99516339626117)) (lf 16845856923) (lf 123709890928845) (lf 3522833)) (node (lf 999903581619568782) (lf 15503843527) (lf 13134550210374361710628) (lf 3342663)) (node (lf 10920940892388331929608) (lf 7449747535) (lf 7315693613) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 6510223377) (lf 131407344877774)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 16711885013) (lf 1711436586065559612)) (node (node (lf 1270064576834265106) (lf 16644923512) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100906021021) (lf 6510338127) (lf 3326245)) (node (lf 55528894308389) (lf 15638077637) (lf 13208364209916567371814) (lf 3539287))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 14430150867) (lf 1007699)) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (lf 103916265447573) (lf 9224371956933029675162) (lf 25636585566)) (node (lf 10478164998020038606860) (lf 565315) (lf 193520556818512) (lf 3424565)) (node (lf 8412526037914533249156) (lf 1794253) (lf 7047274537) (lf 3391845))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 121510599237781) (lf 1126035161941164210)) (node (node (lf 1946329093) (lf 16913031292) (lf 1946329093) (lf 1946329093)) (lf 1531963) (lf 68725718556701) (lf 3416479)) (node (lf 10805797015) (lf 15369674949) (lf 1859683) (lf 3473729)) (node (lf 783718705347707014) (lf 15906513101) (lf 1925227) (lf 3457393))) (node (node (node (lf 9731907719) (lf 15435874339) (lf 9731907719) (lf 9731907719)) (lf 401453) (lf 122609976631495) (lf 1153058410315055288)) (node (node (lf 810733704834072708) (lf 125359358771296) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094124061) (lf 123709890863261) (lf 3326229)) (node (lf 15100813457) (lf 15503777927) (lf 130307766132933) (lf 3260747)) (node (lf 101716705222823) (lf 6375989263) (lf 68726792429613) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 123709085573265) (lf 7449976881)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 6241869907) (lf 141304224768189)) (node (lf 120407060603027) (lf 139100905906333) (lf 123710025195735) (lf 3408169)) (node (lf 88253503491431971867082756) (lf 15638077577) (lf 127008828350631) (lf 3293533))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 14430134419) (lf 679987)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (lf 846777897163571348) (lf 53332555816989) (lf 17249042656)) (node (lf 121506572230797) (lf 1614019) (lf 141302345490641) (lf 3359031)) (node (lf 56628003282983) (lf 1794243) (lf 8121032745) (lf 3539301))) (node (node (node (lf 13355835527) (lf 548899) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 990910679573217428) (lf 2039929)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 12819341499) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 14966841499) (lf 125908377182341) (lf 8634112179769926238370) (lf 3178821)) (node (lf 22542605918217) (lf 13758931085) (lf 1007723) (lf 3359091))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 3288670225) (lf 9076798002144061571222) (lf 1024123)) (node (node (lf 14429642899) (lf 136354475212896) (lf 14429642899) (lf 14429642899)) (lf 4094074925) (lf 139103053717661) (lf 3473689)) (node (lf 303139) (lf 127008023044231) (lf 1062977070778040516) (lf 3211601)) (node (lf 128105521225897) (lf 14966972615) (lf 130307497500845) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 16040714383) (lf 7449927759)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 97318457409680) (lf 14564384981) (lf 16980599003)) (node (node (lf 2293780) (lf 136354743648356) (lf 2293780) (lf 2293780)) (lf 8389107741) (lf 9298167940976811278492) (lf 3293467)) (node (lf 1368227) (lf 13356277897) (lf 1892455) (lf 3490133))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 1008921229322190992) (lf 7047094321)) (node (node (lf 114910844559501) (lf 123157382692916) (lf 114910844559501) (lf 114910844559501)) (lf 1387141674136125476) (lf 14967087323) (lf 1153060609606910172)) (node (lf 1286173) (lf 21475328048) (lf 14967070935) (lf 3195179)) (node (lf 99517145063557) (lf 1044953874094915720) (lf 9076870068535266164902) (lf 3440993))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 1531274456545771540) (lf 2023603)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 2539570) (lf 68725987057749) (lf 3227907)) (node (lf 121508719730837) (lf 55531042086981) (lf 141302345375905) (lf 3522871)) (node (lf 6912598055) (lf 7315529805) (lf 136904835915945) (lf 3506535))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 52232641470535) (lf 25233924200)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 12819325083) (lf 139103053766869) (lf 3227913)) (node (lf 855771900466610318) (lf 12027664488512300269574) (lf 13134568226422340206660) (lf 3211591)) (node (lf 10920688686960707141640) (lf 1695823) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 6510223437) (lf 7449927759)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 16711885015) (lf 68727731888189)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 95509714816837451367415836) (lf 6510338139) (lf 3178789)) (node (lf 29140078370853) (lf 14564253833) (lf 56631493189671) (lf 3424599))) (node (node (node (lf 78582687194285503361908741) (lf 126453501706256) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315234853) (lf 5704933395) (lf 1657385142991847472)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973740197) (lf 14967070875) (lf 1153060608667254972)) (node (lf 51131384569869) (lf 2621488) (lf 53332690051153) (lf 3326251)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 66527500755045) (lf 3539297))) (node (node (node (lf 9666409167489381498887) (lf 15771861020) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 7449468967) (lf 119311307530389) (lf 1859795)) (node (node (lf 1946329107) (lf 16643981379) (lf 1946329107) (lf 1946329107)) (lf 12416614568) (lf 68725987057693) (lf 3318163)) (node (lf 8117414157133615939732) (lf 14295867589) (lf 9445746397716005126304) (lf 3375425)) (node (lf 127005338443943) (lf 7315628109) (lf 15638241449) (lf 3375473))) (node (node (node (lf 2751537157) (lf 15033720928) (lf 2751537157) (lf 2751537157)) (lf 3288719377) (lf 188022797295686) (lf 141303956054201)) (node (node (lf 117108525670533) (lf 15772336214) (lf 117108525670533) (lf 117108525670533)) (lf 9224227824150620029082) (lf 139103322218709) (lf 3391763)) (node (lf 999903581619536014) (lf 13893165191) (lf 13134568226422339960868) (lf 3162443)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 8389501005) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 12396644407632502292496) (lf 131407344877742)) (node (node (lf 11745239183) (lf 11275165736) (lf 11745239183) (lf 11745239183)) (lf 12148170899) (lf 16711950553) (lf 1711436585126035516)) (node (node (lf 10537361555) (lf 16912449643) (lf 10537361555) (lf 10537361555)) (lf 103915996946589) (lf 6376087639) (lf 3227943)) (node (lf 55528088969221) (lf 14564237449) (lf 13208337187768711561254) (lf 3391835))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 14698586323) (lf 1007667)) (node (node (lf 10109185075051814354963) (lf 14228676692) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 101716973625493) (lf 1810525) (lf 25636487262)) (node (lf 86322065875085) (lf 581699) (lf 193520556802128) (lf 3473717)) (node (lf 8412526040113556504708) (lf 1925325) (lf 8121032805) (lf 3424613))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 119311307415701) (lf 16712130791)) (node (node (lf 3557007381) (lf 117661971955796) (lf 3557007381) (lf 3557007381)) (lf 4094124083) (lf 68725718491165) (lf 3449251)) (node (lf 12819062935) (lf 14295801989) (lf 6913040483) (lf 3506497)) (node (lf 1035923583015338118) (lf 14027432077) (lf 893035) (lf 3482023))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 3288702993) (lf 135804653068439) (lf 1121531562716496056)) (node (node (lf 954848892909928580) (lf 126458870415456) (lf 954848892909928580) (lf 954848892909928580)) (lf 8389107771) (lf 139103322218653) (lf 3375385)) (node (lf 123705863938193) (lf 127008023109831) (lf 130307766132901) (lf 3293515)) (node (lf 101716168335497) (lf 14027448519) (lf 110016824868412175078228012) (lf 3539321)))) (node (node (node (node (lf 873787397950718084) (lf 92368640737296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 15101206733) (lf 7449944113)) (node (node (lf 44533509398537) (lf 12080144436) (lf 44533509398537) (lf 44533509398537)) (lf 33538661834789) (lf 8255152219) (lf 141304224653533)) (node (lf 12550627475) (lf 851282596235411612) (lf 15101321435) (lf 3424553)) (node (lf 88255274414894044026257412) (lf 15638143113) (lf 9076870068535266394310) (lf 3211615))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 14698569875) (lf 1666398938913718322)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (lf 828761849185206420) (lf 68725718605909) (lf 17249009888)) (node (lf 121508719730843) (lf 1630403) (lf 123710025113761) (lf 3408183)) (node (lf 2751782919) (lf 1053962173398220994) (lf 136904835916005) (lf 3359079))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 972894631594852500) (lf 25233924200)) (node (node (lf 5704687637) (lf 14227955796) (lf 5704687637) (lf 5704687637)) (lf 12685107379) (lf 105181121517887267174711324) (lf 3358983)) (node (lf 12819030159) (lf 8412670172895966150788) (lf 1876069) (lf 3227973)) (node (lf 57727649128487) (lf 15906611405) (lf 1941739) (lf 3391859))) (node (node (node (lf 11342585993) (lf 16643981347) (lf 11342585993) (lf 11342585993)) (lf 401425) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (lf 4094074909) (lf 139103053652125) (lf 3490073)) (node (lf 319523) (lf 8486466157489704943750) (lf 1062977070778040484) (lf 3375445)) (node (lf 128105521160329) (lf 16040714439) (lf 1067481769849749676) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24761b1851108d1 0x247e37d87f10f4d 0x248607681a70585 0x11aa491c67d0d69) (w 0x18d435a49258856 0x5bc0308408924f 0x24a612982570a4a 0x1ed2495c5c90749)) (q (w 0x24be3e8892d9002 0x1bdc370878b08dd 0x24ce1ee808e9263 0xa2c49ac0df0551) (w 0x24e6406878a926f 0x1bdc49dc80d0e79 0x24fe08382c7127b 0x250e06f89418516))) (q (q (w 0x1e944a2c8010ffd 0x25262988691128f 0x252e035806f0015 0x1bda4a6c6050d65) (w 0x18dc163494f9272 0x1d144a9c6b512a3 0x1e4c36b86db1022 0x147c1df49558f1e)) (q (w 0x18f423549578a4a 0x104074801e92b3 0x11724adc45b08ba 0x257e353895d8c96) (w 0xc924b0c28b058d 0x10ac22349638532 0x259e406880a92cb 0x7ec15e49698ffa)))) (q (q (q (w 0x39c0a5496b8582 0x1914240496d822e 0x14841b5847b88f6 0x25be06c81028903) (w 0x3cc4b8c35708bd 0x25d64a287d092e7 0xaa24bbc6290d22 0x19da4bcc2ff01ae)) (q (w 0x1904353497b859a 0x25fe2ab859292fb 0x260645884951145 0x1e94384c8010e11) (w 0x202c40687ea9307 0x19e24c3c663130b 0x20343bf49898ba2 0x1fc4385498b8f16))) (q (q (w 0x20043a8470b8e6a 0x263e3fd8770931b 0x202c4c8c80d0f45 0x18fa4cac5351327) (w 0x1cd23eec6e10fba 0x1f5c3c849978fe2 0x24ec39849998f8a 0x267640087809337)) (q (w 0x1fbc331499f8f4a 0x26443c549a18dae 0x268e1b885a49323 0x1d5c4d2c7ad0f55) (w 0x1cca4d4c535134f 0x1ccc15549ab931a 0xdc423f49ad8daa 0x26c63f88782935f))))) (q (q (q (q (w 0x1ac24d9c52308f9 0xd3c22d49b58c6a 0x6a44828222936f 0x11ea4dcc1850342) (w 0xb344c449bb86e6 0x26fe406874e937b 0x1d3a4e0c80d0ff9 0x271616289c39276)) (q (w 0x191c15e49c7865e 0x272e1a784629393 0xaaa4e6c3e30d59 0x260c29b49cf8516) (w 0x20343e749838262 0x18bc4e9c7bf13a3 0x198c36d87f493ab 0x1e843bb47ab8f56))) (q (q (w 0x275e10783af0e5a 0xaf24ecc6590ce9 0x277607589db852e 0x19da4efc0eb003d) (w 0xdcc00f49e18ba2 0x83c369872e93c7 0x1ccc40087ec8e5f 0x273c4f3c66313cb)) (q (w 0x27ae21a845c93d3 0x1aaa4f6c92708d1 0x13f422e49ef8636 0x13a427d83be93e3) (w 0xe9c1e883a893e7 0x27de400873293eb 0x234644088d1003d 0x27e63c387ad0e71)))) (q (q (q (w 0xa2c22489fb8556 0x1ee43eb878493fb 0x28062b6844913ff 0x11fa501c99f0a6d) (w 0x26fc4054a0586e6 0xcc2503c32f137f 0x280c22649ab9356 0xb0432984609407)) (q (w 0x282e3d687869413 0x19ca506c9f90891 0xcfc4f14a0f859a 0x28462a086aa93c7) (w 0x284e0c28187040d 0x1fba50ac5e70d5d 0x28663a98a178fe2 0x28761978a1b8cc2))) (q (q (w 0x287e224899d0fd9 0x288e2158a218cc6 0x1ecc512c80d0f7d 0x28a634186b4944f) (w 0x1122515c6870969 0x1cb41074a2d8c7a 0x27464e8880a945f 0x7441044a318d66)) (q (w 0x13dc4f74a338b92 0x10fc08e84b4946b 0x28de4df894c823b 0xcaa51cc92708d5) (w 0x1cf416449c39386 0x265c4014a3b8dc2 0xc2c34a82a9132f 0x256a51ec0d7099e)))))) (q (q (q (q (q (w 0x1fc4401495b93e6 0x277e07989de93e7 0x28fe13d89ab0559 0x17a434b4a41832a) (w 0x1b543a8832a9487 0xa2c522c2a90e66 0x35c524c2ff148f 0xb02526c8a51497)) (q (w 0xf4c19183ab006a 0x7c1a7846309f2 0x194c21b8439077e 0x29462548654949f) (w 0xd3c00f83bf052e 0x293c22f845d06ae 0x754108821b13be 0x61c0938a4d059a))) (q (q (w 0x277e32b867711de 0x13ec1a780ef08c5 0x10dc21c83bf003e 0x13ec4e5495b92b6) (w 0x293e13d8330949b 0xeaa529c27b138d 0x1ff252ac40b00ce 0x270c1624a579276)) (q (w 0x296e4c687fe94b3 0x1fc43a94a5d8656 0xf6c3004a5f8e3e 0x14ae257852a94c3) (w 0x298e0b7816707fa 0x299632a869b08b9 0x27b2533c3550b01 0x1b5c36d88110f26)))) (q (q (q (w 0x144c16287410e8a 0x1e3e3f8878e93db 0x29ae2348a699022 0x18dc31e8a6d8d6a) (w 0x1d024f6c51313da 0x29be40887418fe2 0x29ce35a8a71858a 0x1ca453ac7e90d8d)) (q (w 0x8fc3004a778016 0x82a53cc57d0b02 0x29ee3008239047e 0x1c7a53ec3190445) (w 0x29fe3e9871f8fe2 0x29f2540c4b708c1 0x29d43b943138626 0x1a5253ac3af0016))) (q (q (w 0x1fa43b94a7d928e 0x2a1631985689507 0x12d2543c51308d1 0x15f2544c11b09d6) (w 0x1a2432a4a8b8bf2 0x18ec1624a8d8532 0x2a4614582c4951f 0xc5618a831d0445)) (q (w 0xc92549c1950ad9 0xb9e0b7816905ce 0x2982368c6d30da1 0x15fc10585810472) (w 0x159a369c2cd0352 0x1e043da84450c72 0xd142be47b58daa 0x1eb43c94a61888a))))) (q (q (q (q (w 0x276a54bc745152b 0x248400f89db81ce 0x2a6e0ca81e89533 0x1e8c2984a9d8b72) (w 0x2a863c586e1153f 0x1952551c67d0d21 0x6341554aa58d0e 0x251e4a38536954f)) (q (w 0x2aa629889a70655 0x1a52555c7450595 0xc045224a5d94ba 0x1cf41654aad8516) (w 0x29f42984aaf8dc2 0x19c2558c30114fb 0x12543384ab38912 0x2ade13d832e956b))) (q (q (w 0x2ae612881f503a9 0xcc455dca5b0d25 0x2a5c1644abd8602 0x2afe1b089ec952f) (w 0x17c43494ac18372 0x1a4a562c3011587 0x1b743804ac78c3a 0x2b26293847c8e03)) (q (w 0x2b2e13d85e91579 0x1a42566c4150a69 0x36441e4acf8bd2 0x2b4e4d8880295a3) (w 0x179c1a28691089a 0x111a56ac57f0b02 0x200c3c386950c6a 0x1cd439c86d70db6)))) (q (q (q (w 0x131c18089370e6b 0x1b1c005478781be 0x1e0c2234ad78d92 0xaa4401863d0dae) (w 0x23a23c1c7350d2a 0x2b662f385e90afa 0x223a3c1c3010f05 0xb2256dc9ed156e)) (q (w 0x2b7e3488add8c6e 0x1a423c1c0df0f05 0x3342264ae1879a 0x1c8e36e872295c7) (w 0x7a3a3c6dd0e8d 0x2b9615e8921052e 0x273a573c1cf0445 0x1b7439d49cf81be))) (q (q (w 0x29de53b820e8dbb 0xaa2574c5e70d21 0xc0406f86370e6a 0x1e0e44387358f06) (w 0x111a575c729041d 0x2bbe3488aed95a6 0x1ff422386350d21 0x18f45774af18efe)) (q (w 0x18cc2b34af38c6e 0x1dce3b983ae95eb 0x2bde18b83110445 0x1a5a572c2cd15ca) (w 0x18d434a4af994b6 0x1b543c087ff088a 0x1f563eb87d495f7 0x14dc3188afd8f52))))))) (q (q (q (q (q (q (w 0x2c0632682c095ff 0x2a32581c11b0969 0x200437c4a8d887a 0x9ec54e4b058e66) (w 0x2c1e51682aa953b 0xaf2584c1710165 0x37c1554b0b8476 0xaec34e8654961b)) (q (w 0x2b4606f8ad08d3b 0x1ad2587c0c70535 0x2c4e1628b118c6e 0x2c56370873d1016) (w 0xb0258bc289138d 0x1d4c1974b198512 0xbbe08c82ee9637 0x42a58ec5fb0afd))) (q (q (w 0x1be249ec2cb127a 0x4342248b1f933a 0x1b0c360800a9643 0x1b0e1668a988d83) (w 0x1e2c37086f70215 0x2aaa3c5c36108da 0x1b6e23687930db6 0x2a6621581b906c2)) (q (w 0x1c82591c37111e6 0x2c9637e87218fae 0x2c9e083894f08d9 0x13242984b298856) (w 0x2cb654b846c9657 0x41a36dc42b0db5 0x2cc62238b2f963e 0x2c360be81811619)))) (q (q (q (w 0x2b62599c52d0d79 0x1ffc2268691068a 0x41c37c86d50f02 0x16742cd867d098e) (w 0x2cd61b88b231532 0x2b960c38ae503a9 0x298259bc3450889 0x1a5447485e70c6a)) (q (w 0x1ffc3c08a430d2e 0x2b642168b369487 0x23b445c83c7075e 0x14c429b83f515be) (w 0x1b7c39e87a7009e 0x1bdc37d86e10dae 0x1ddc4a5800b0216 0x1cb436486cf0d8e))) (q (q (w 0xc1417b820f0e52 0x131c3c087ff1486 0x13e47688691172 0x1b24363894b0215) (w 0xc1417b820f0e52 0x1b5437c8751149e 0x9240e7888f009e 0x37406c884515ca)) (q (w 0x229459a80cd01a6 0x21a447688ef0f0e 0xd8419f8a991172 0x16742cd80630372) (w 0x2ca2027cb2306e2 0x1fc437d43f581be 0x41c364c7530d8f 0x229236bc32f0d9f))))) (q (q (q (q (w 0x1b7e0dc836113da 0x42a37dc0cd020d 0x2a84543472980ce 0x10ac598472d8a26) (w 0x290e06c8b289297 0x1e9419786210a6d 0x1acc3c086d50ea2 0x6e41628637088e)) (q (w 0x202c39e80d90992 0x2a6631e82c494c3 0x298639e81b914c2 0x298437086f7020d) (w 0x2abc3a746e181b2 0xc6c3618adb14c3 0x1b7c56086e1108a 0x61c1b0833f1286))) (q (q (w 0xdc402780630372 0x1b0e0c38ab8809f 0x1e0236fc42b150d 0x10ac23646e1931a) (w 0x27b41b888d68f03 0x13e02781b906c2 0x21124c6c4b708b9 0x27b447749df93be)) (q (w 0x2b0631085349573 0x2ae44ad8abf13bd 0xd8419f837106da 0x166c03181b9030e) (w 0x13c24a804f0b3a 0x1b5439982a8809f 0x167624a86768b37 0x16024adca9908d9)))) (q (q (q (w 0x18f423649df86ba 0x2ae6364810a9533 0x19f452e4abf8662 0x2b6e180869295b3) (w 0x53a56fc0db0219 0x18dc34a4ae5822e 0x1ccc3ff82a91647 0x264429a46d58daa)) (q (w 0x1ffe289873388de 0x14da59ac35d08c5 0x203438d4b37934e 0x53a39ec73d1673) (w 0x2ec0b44b3b8236 0xbb41758654967b 0x2d063128330967f 0x1e7e1d7898f0f3d))) (q (q (w 0x2b3a4c7c2790661 0x27443154b43900e 0x9a45a3c6b1168b 0x144c4914b498c1a) (w 0x2d36530832e9697 0x152a5a7c4970ce1 0xf6c2bf4b518a46 0x2b4c2224b538b02)) (q (w 0x2d56367833095a7 0xcc25abc43508bd 0x20343d94b59860e 0x2d6e31d8568901b) (w 0x1cec3db8b5d8556 0x2024401875b0fe2 0x2d7e24486768e77 0x164a518ca310c55)))))) (q (q (q (q (q (w 0x2d8e2368b618c72 0x259606c84d512c9 0x1ac24ecc48d13b1 0x20344054b658c0a) (w 0x20363f888109017 0x16925b3c4930ce9 0x2da632b85bf0ab6 0x11e25b5c9f30f6d)) (q (w 0x147423c4b6d8a42 0x10f423f4b6f8876 0x24944c5844696e3 0x41638081049317) (w 0x165434989c10f7d 0x19da4e0c5570bd2 0x2dd624b8b738b96 0x2bb626a8aed0d29))) (q (q (w 0x85414a81b30575 0x2dde0c682c2842b 0x275a5bcc3ff0c31 0x165a5bdc60f0c22) (w 0x171433b4b7d8c72 0x1f4a5c0c49716ff 0x1f0c31587d38fe2 0x18142f48b838b2a)) (q (w 0x24bc3154b858aae 0x1eb43e38596970f 0x164a3c9c7930c76 0x1e4c5964b898c66) (w 0x107c2a9479388da 0x1fc43db4b8b89e6 0x27fe4ff85668f6f 0x255a406c80d0f85)))) (q (q (q (w 0x160a4abc8a1115e 0x1f5c3e242b98572 0x2e3629185508f8b 0x2e3e28e84e50a99) (w 0x1a4a3dfcb390f7d 0x27e42254b398bd2 0x1ee63eb87b89723 0x2e4e32b85bf0ced)) (q (w 0x1a544f9c9f30fdd 0x2df65be846c972b 0x197a5cbc9390fd5 0x2e5c2354985930a) (w 0x2e6e2158b998cbe 0x248a5cec3450745 0xd142b64b9f930a 0x2dde0668b769743))) (q (q (w 0x23aa5d1c60511b9 0x16925d2c8dd0856 0x25d43184ba780ae 0x194415d4ba98d22) (w 0x2eb632882be9757 0x2a5d7c65b0b51 0x19f45d446d18da2 0x2ec63e886289753)) (q (w 0x1a525d9c0930161 0x86c1914bb589aa 0x2ee60d782be976f 0x16525ddc9bf0d6d) (w 0xdd41d44bbd8aae 0x2c2e58582be977f 0x18aa3e9c7d30fdd 0x1d6c3ac47ef8c0a))))) (q (q (q (q (w 0x2f0601d81528eb3 0x10225e1c67d0d29 0x203435b4bc58132 0x1f0e3f887c2978f) (w 0xeaa5e4c4ef08b9 0x16d44874bcb87ee 0x262e215898a979b 0xcba5e7c67d0d65)) (q (w 0x2f4e3318bd19432 0x2f5648883071095 0xd341d78a830ebd 0xec11e81b29507) (w 0x24ce01e893297af 0xa6a5ebc18517ad 0x178430a429b8312 0xdfe19f837e8c2b))) (q (q (w 0x157230bc5e10c2d 0xcf41af455d8686 0x1206245848086bf 0x75a0eac18703a9) (w 0x178430c41d7830e 0x17fe2ef85fe8c33 0x6ca300c5df0c01 0x6140d841b3830a)) (q (w 0x6d60c281b48363 0x2aca0dbc185036d 0xbac5874ab38cb2 0x2d7e32c8b5e961f) (w 0x17da5bcc5e116f1 0x5fc0e545f78bae 0xd3619a834c8397 0xda21b3c33706cd)))) (q (q (q (w 0x5f40ce4369866e 0xd2e19a834a833b 0x67a2acc5db0ab1 0x1dc519419f82fa) (w 0x2e0632b8b809467 0x85253dc5df14f5 0x16b45c24215843e 0x2dee2ec8b7a970b)) (q (w 0x270212ac2551251 0x1b3400549298b5a 0x1b16362800a8d9b 0xba005c6cb0015) (w 0x1bbc05b402f8db2 0x1b2e392820e816f 0x83a36cc727041d 0x1dbc1d7420f8e56))) (q (q (w 0x1c963b883ae8ddf 0xeba393c775075d 0x1de41d7472b8eee 0x12963cb84a4875f) (w 0x18fa2acc7b10ab1 0x1f8431f476f8fbe 0x1dd63f3863e8ee3 0x18fa3bbc7e50c7d)) (q (w 0x200405b463f8fc6 0x129640084a4816f 0x1baa3b7c8010edd 0x1f5c01746eb8fae) (w 0x1dc63f88770805f 0x1c3237fc7ad0dfd 0x1d6c376470d8eb6 0x1d6e3fc87648ddb)))))))) (q (q (q (q (q (q (q (w 0x1bba365c7f90d95 0x1fec36246ef8ff2 0x1b663fd86d88d8b 0x1b9a392c7fb0e49) (w 0x1fa437846e78fd2 0x1c463f487108de3 0x1d7a38bc7e90e2d 0x1fa43b4475f8fd2)) (q (w 0x15663f485588ecb 0x2a3b0c7cd0ec1 0x1f34107400b8f9a 0x1c9e3e68726841f) (w 0x1c1a374c7a10dd1 0x1e843b547078f42 0x1dae3d0879c8ed3 0x1caa366c7a10d99))) (q (q (w 0x1d3438a472b8f42 0x1bd63a686f48e2b 0x7a3a5c74d0e95 0xd0400f43b98772) (w 0xcf619e801e8683 0x7a3a6c85f003d 0xccc00f4779919a 0xcfe19f801e8667)) (q (w 0x7a1a1c343003d 0xef400f43b38766 0x1e5e445801e877b 0x7a3cec8c3003d) (w 0x235400f47a1916e 0x1ec645d801e8f5b 0x7a3e6c8c7003d 0x228400f47d7917e)))) (q (q (q (w 0x1f86412801e8fbf 0xefa00fc841003d 0x218c1df401d803a 0x4e00983be8fc7) (w 0x1f8a00cc019077d 0x62c2ae43bf90fa 0x1f8e0c48b0e8abb 0x1de20bdc17b0e99)) (q (w 0x2184199474d90f6 0xd0e0c583428667 0x1e5a2acc1830ab1 0x21cc3ce477990ae) (w 0x1e7643387a08f2f 0x1ec23d0c8850f59 0x21dc3e647ad90d6 0x1f3643787d68f63))) (q (q (w 0x1f823ebc85b0fbd 0x20e400f47df903a 0x1b4e2e686d2803f 0x160a3f0c19516b9) (w 0x1f9e34b87e58bce 0xd023f4ca1b0661 0x1174231843906ae 0xc0442947f189de)) (q (w 0xa3453b47f985fe 0xaa40c987fb851e 0x744684801855a 0x207648a80130032) (w 0x1d44412c92d0ad1 0x17a456583310c66 0x1d42420c5b9032a 0x1d1c163485f8daa))))) (q (q (q (q (w 0x1aaa43ec81710c7 0x192c445c5ff0486 0x257c22e846307b6 0x8cc0db48a189de) (w 0x7442e48a33040e 0x22ee4f282a8916f 0xa5c15f48bf8cc2 0xcaa463c1a91187)) (q (w 0x287c33248cd9432 0x2706466866091ab 0x287250dc6051155 0x69c15f4a1f84fe) (w 0x2c3e2db88a89597 0x236a5aec5b71211 0xc1c41e4bd98b6e 0x222c3534bdb8602))) (q (q (w 0x2f761a285669117 0x198a5efc9551249 0x29fc3184a199432 0x9f4038841503de) (w 0x2f863dc856894ff 0x2f963198be38e6e 0x2f9e04484210165 0x210613d83011081)) (q (w 0x19ec2d486030d65 0x1a1435a4be98c92 0x2fb614482c697d7 0xcc25f7c48708bd) (w 0xfc15d4bf185e2 0x65c3ae834a97e7 0x10342b485670dde 0x18cc33f84c70996)))) (q (q (q (w 0x1f5459c86970c62 0x1d443aa892d128a 0x9ec2f485b90662 0x2fde3ac832e97eb) (w 0x2fe633e86911012 0x25142b486330d21 0x17a45fc4bfb925a 0x10b453a4bf984f6)) (q (w 0x3645014a75885e 0x2c7c2264a038992 0x3645ffc10d17fb 0x103c57f4c018992) (w 0x8fc2ff4c038bd6 0x301e0358a74980b 0x1aac15d83df1809 0x302632086470d52))) (q (q (w 0x27dc4ce8a2d0551 0x6f40e18a76945b 0x30363ac8ab69817 0x2f64607c6670fee) (w 0x304e0dc81e89823 0x165260ac4ff02a1 0x305e2ab86050382 0x28a2608cc1111c5)) (q (w 0x103c1d74a298a1e 0x19343564c19881a 0x21c04482c10bfe 0x18a260dc15317ae) (w 0x3540864c1d8bd6 0x30860e08bbc983f 0x29da611c1d905a5 0xbc45274a778522)))))) (q (q (q (q (q (w 0x175c2ec862a984b 0x5fc0be81e8984f 0x149c21d8a889853 0x1c043ed4a898d0e) (w 0x10f407e80ca9857 0x45c617c297185b 0x1c040854c3181ce 0x30d638081069867)) (q (w 0x434223806f180d 0x17da603c4c901b2 0x41a2fbc72b0f96 0x1ac36847cb81a6) (w 0x1f2c0858c3780de 0x131428a83ae8f97 0x30e660c85370a6a 0x2c043564c3b8f96))) (q (q (w 0x30fe4c98530987b 0x310625c850f1452 0x18bc2f5860b075d 0x1ea43ea8c438c62) (w 0x31163e58c3b1832 0x6ec3978291058d 0x311e0f781ed0322 0x311a624c293058d)) (q (w 0x1c8461bcc49186e 0x1b1c49d87a71872 0x30e662286f70dfa 0x30a433387210fe5) (w 0x1f4c3334c4790fe 0x11223e9c913184e 0x16e44834c4b819a 0x12e42224c4d8b7a)))) (q (q (q (w 0x31462878530989f 0x12dc50a4c538972 0x315e29b863118ab 0x111a62cc3df0bfd) (w 0x1e8c4ce8967124e 0xb1a62dc5310f4a 0x2ddc2b64c5d8c7a 0xcd419d88c10892)) (q (w 0x314c60c4b778672 0x7641698b770f96 0x1f5435f8c57189a 0x1c044ce892d134a) (w 0x1fdc3f687f50fe6 0x14b43338c470fa6 0x31123e5cc11189a 0xcbc62087530d8e))) (q (q (w 0x233c489887f189a 0x1a2435547d3920e 0xc3c107874896ef 0x300e2628c028e93) (w 0x1f2e60887cb0fa5 0x310a3e9c0fd0685 0x304661b8a291832 0x3142005c00b0de5)) (q (w 0x1b4460c8c43897a 0x1ac0378107019e 0x311e243845c988b 0x10d427e8c5181e2) (w 0x317e6268a1c98af 0xcca630c1c10b2d 0xeba631c0eb01e6 0xf3c1f9849b186e))))) (q (q (q (q (w 0x14dc29a86310c5e 0x30da632cc271852 0x42a633c7470e46 0x30dc3a286ff188a) (w 0x254a622cc431832 0x196c1b884790a16 0x1c6c49d8c17121e 0x319c3e48817188a)) (q (w 0x244c6218c1910fe 0x310e2438435119e 0xe8c22e83d91039 0x19c06685290a4e) (w 0xdc423c8c33186a 0x289460b890f0cb6 0x121c21a87af0f46 0x11e2621c40b1886))) (q (q (w 0x142c622c371090e 0x243c32d84350a6a 0x31a6626862f0c0a 0x259c5148c67075d) (w 0x182c63487af0f46 0x3134318862f0bd6 0x241c467891310fe 0x142c32d8c4498cf)) (q (w 0x269460b8535121e 0x319c3e787d9144a 0x10d44838c4d1886 0x311462b8850988b) (w 0x315e078845c988b 0x13e44db4c6789fa 0x31ae079845c98d3 0x31b629485271039)))) (q (q (q (w 0x317c3e58c4511e1 0x311606786cc8f97 0x275630289d5182d 0x155c62fc6050b25) (w 0x301c206853698df 0xcc2601cc030992 0x31343f44c078eb2 0x3192638c7cb05e2)) (q (w 0x300c47188cf1886 0x233c489887f189a 0x1c7c3ea89a5120e 0x1d5c49d899d0d8e) (w 0x1d3c3a887530eaa 0x31c447888510662 0x1f2e3e582f10636 0x310e042807b0165))) (q (q (w 0x14da5d9c0751765 0x78c0864c65881e 0x60c2b4887083c7 0x3345404c7182fa) (w 0x31ce1b8884a9503 0x31d60bf81810591 0x26ea63bc6fb08b9 0x259c4a949bb81fe)) (q (w 0x1ebc3d1874712a7 0x1f2e13d87ca98f3 0x230446985e90acd 0x14da63dc3350676) (w 0x1a4c48b4c7d898e 0x2ce263fc5d70bba 0x131c5fd4c818cfa 0x31346074c838bd2))))))) (q (q (q (q (q (q (w 0x321e2ee8690990b 0x2812312c6250a6d 0xa443b74a0581fe 0x322e34086949913) (w 0x2ece6218bb311a1 0x246a646c2d30585 0x6f45c14bf997f2 0x3fc4684c8f8c12)) (q (w 0x2fe44834c9181fa 0x31425fcc7cb190a 0x238c4288c51886a 0x2fe425b84c7099e) (w 0x1f2c64288f11236 0x2fe612686b28f97 0x324e19c83350889 0x2fe264ac06b0215))) (q (q (w 0x15ba64bc24b15ba 0xdc423c4c998056 0x1b443b14c9b8cb6 0x327619a802b0696) (w 0x327e21a848708f9 0xb2a650c5db0ad1 0x175c6434ca38496 0x32961148696990f)) (q (w 0x329e2f983470f69 0x1a42645c2f71915 0x32a62f983c315ea 0x2ef2005c00b01c9) (w 0x432655c24d0496 0x1fca656c06f01ba 0x19942b48caf8f72 0xfcc2c94cb18aae)))) (q (q (q (w 0x1d8c1a54cb387de 0x32d638087f68ec7 0x159a65bc6650216 0x65c64c4cb98aae) (w 0xf2c1e7856e9933 0x34c06784de9977 0x1dcc3938ad70f36 0xb0432686aa997b)) (q (w 0x17742ec86b0997f 0x330e1e785669983 0x167a65accb50ccd 0xbc41954cc586e2) (w 0x14d41f686b0998f 0x175c6504cc98a2a 0x17d411486929943 0x2bd657a86929997))) (q (q (w 0x332a666c0430679 0xb02542c5f5150a 0x643cb4ccb819a 0x3292667c013003a) (w 0x1bc0f74ca58456 0x121c4d74cd1832e 0x1bfc0834cd3886a 0x1bf439081ec99ab)) (q (w 0x43459281ee99af 0x33360c28ccc99b3 0x336e1e183c70f69 0x141a66ec6850d65) (w 0x1fca66fc45f07b2 0x1e5a670c6650f8a 0x7419f4ce381fe 0x339e009879699cb))))) (q (q (q (q (w 0xcaa674c91f0215 0x9c45174ceb85ee 0x643d64ced84ce 0x33be477801d0026) (w 0x33c63a789670d69 0x33aa5d9c1711765 0x7b2679cc8b14b6 0xba52fc32f14be)) (q (w 0xf240cb806f1932 0x325429b8ad70786 0x1c043db89a51892 0x200c40288070e8e) (w 0x275c2f986911012 0xbe133827115d6 0x1a4461b85f3075d 0x1d4c49d89450e3e))) (q (q (w 0xbc197874f0ea2 0x33cc33e85150a1e 0x30de61f86b4805f 0xcaa64cc7590655) (w 0x205c35a4cf199e2 0x33d6216844499e7 0x33de36387530655 0x432098c3c90261)) (q (w 0x259c35b43c98d92 0x2eee5dd832e8d93 0x308267cc6890d59 0x31b423d4cfb978e) (w 0x24ec4a94cfd9922 0x33fe197874f12a7 0xf0c3488b6b0acd 0x10d464d4d018be6)))) (q (q (q (w 0xdc41d44c9b890e 0x11142b086909a07 0x1d4431e899d128a 0x7940f0832f138e) (w 0x30fc49141e58cfa 0x794017c02f0ac3 0xc6c42741e5898e 0x34163a387c8987f)) (q (w 0x2976267830714b9 0x1caa55dcabb0655 0x1dca683c5150a1e 0x316a684c5150a1e) (w 0x313a62dc4c901b2 0x646734c4f885a 0x1b243d14ce7920a 0x342e4b38b128d93))) (q (q (w 0x343621a848908b9 0x42a687c8170d6d 0x33a429a4b25964a 0x344e26385309a23) (w 0xaea68ac4110a6d 0xafa68bc189030a 0x247c29a4d1981ee 0x17a43da4d1b821a)) (q (w 0x3cc00f4d1d898e 0x348607f8d1f81e2 0x3392691c92d0acd 0x2972672c36b06e6) (w 0x2f5c0a54d258cfa 0x16e461c4d278582 0x24ec1634c399882 0x18dc695c74f1a53)))))) (q (q (q (q (q (w 0x3ac19f4d2d8656 0x34c657e85329a5f 0xeaa699c43512e5 0x1a4269ac42106a6) (w 0x2be41984d378cfe 0x11e257cc3050be2 0x339269cc36b0a52 0x327c23f84af069e)) (q (w 0x3ac07e80cb08be 0x34ee6998435052e 0xea269ec0750751 0x4c1b58d3f8836) (w 0x1ec0768c1b09fe 0xd7c1d34c1b8636 0xefc19e4d4193ea 0x3f4690845f069e))) (q (q (w 0x34cc23c847f0a4e 0x347a690c4351a72 0x13a41df4d1f81d6 0x34ea6a1c01f067e) (w 0x351600d8c31109e 0x117c686834f1a85 0x34e46998d211a3e 0x19642478d45086a)) (q (w 0x254c3a78ab69a43 0x351623c850b1a87 0x34943d04d478cb2 0x12bc1db85069a93) (w 0x32c69d8d0d193e 0x6c14b80eb01fa 0x49c699852d1a92 0x123c21a8a051a42)))) (q (q (q (w 0x2a941df43b78cb2 0x2a961a1833f0312 0x3ac69d85e314c9 0x31a4552801b052e) (w 0x34e45028d47076e 0x123c32c84351a66 0x167c12e81d494cb 0x1b1c58d4d218b4a)) (q (w 0x24f408581df1637 0x77e26381e5005e 0x1d340f2c27b1871 0x1e743cb817b0666) (w 0x5c45448c1a82f7 0x34ee4708843104e 0x193c009852708f1 0x31e429a4d498bc6))) (q (q (w 0x4a6a5c4790a16 0x194c21d82c1187e 0x106c02180411a96 0xea44fa83a70816) (w 0x20c40f24c3f80f6 0x206c41688319046 0x34d261fcc3f1a97 0x20dc0f24d3580f6)) (q (w 0x7926a6c84d107e 0x306c2ea88791196 0x7646a681711512 0x21245448ce69837) (w 0xdac6a58d351836 0x7640bd8d3b187e 0x21246a688429837 0x19645998c1b1862))))) (q (q (q (q (w 0x2cce532866d091e 0x209c00c807513e9 0x1d46a54c1b91c2 0x10ec2948c1b1a82) (w 0xdcc07f8a0508f6 0x306e2478659001a 0x30fe0bd843d1a8d 0x237413d85b913a9)) (q (w 0x35246908a0311b6 0xe9c205841b068a 0x76403d8d350752 0x20b4418882693ab) (w 0x275461f48319036 0x33ea4eac48f0cb2 0x236c46e85b90c0a 0x21e40f289049407))) (q (q (w 0xeac210801d1982 0x11340338345066a 0x1c044ce8967021a 0x14c43d787a50f46) (w 0x149c50184c901b2 0x10f407e847d0a16 0x2fdc3e441e582f6 0x30fe13d85b9182e)) (q (w 0x300a660c8db11ba 0x26946498c29184e 0x2674363871f0faa 0x1d443a987550eae) (w 0x132413d85b9065e 0x70458b86549807 0x157413d843b0d0e 0x300c4828ce71202)))) (q (q (q (w 0x34d4660836b06e2 0xdc41b581e5001e 0x2ccc35e883113aa 0x19642968a651836) (w 0x7963e5866d091e 0xe82418c5e30ab9 0xe824eac3a9006e 0x1d3c1974b1786be)) (q (w 0x2ae655c832e9667 0x300e03884151a21 0x9e460dc0711571 0x30ee4608c3a84f3) (w 0x1f2a0f2c27903c9 0x3ac22f4a6594ca 0x339e17886969983 0x33ee298899f088d))) (q (q (w 0xa245f9cbf30579 0x1d1c19582c505e2 0x8fc3564d118eb2 0xaec07b81b309fe) (w 0x6cc68c4d3b857a 0xc6669d83190636 0xe141c583e50039 0x1a6c343869917ae)) (q (w 0x195434e847f0bca 0x28140bd829701fa 0x14b435e81d91a72 0x21e44658c38870b) (w 0x14a450180190baa 0xdcc07f847b0a16 0x10f421d831902f6 0x7641c2864b0ca6))))))))) (q (q (q (q (q (q (q (q (w 0x9ec29686bd1062 0x305c68887c882f7 0x30e218cc8dd0382 0x305c6148c27118a) (w 0x1d54512871f0faa 0x9ec197874f0ea6 0x16ac0bd8319070b 0x79433b8a650b8a)) (q (w 0x5ee3e5848f0cb2 0x18dc18cc9670d65 0x70419789c70e9e 0x9ec0bd89010c0a) (w 0x19640f286770b8a 0xe8a0bdc7cb091e 0x10841d141e580a6 0x2e121a9c07b06a6))) (q (q (w 0x2374472869b8382 0x17141db827b070a 0x19640bd86710b56 0xcba1dbc7cb091e) (w 0x240434ec67d146e 0x171413d83b71212 0x123c32c817b0ce2 0x3f455243b78f96)) (q (w 0x34e46348c9f08f2 0x33fa501c435140a 0x34cc13d8a030a16 0x236c60b88dc9407) (w 0x29941c28c3a94cb 0x26945148c29184e 0x259c363871f0faa 0x1d4c3aa8757144a)))) (q (q (q (w 0x16ac13d832f0e9e 0x19c42e283b71406 0x1f2c32c848f02f6 0xede21e8340870b) (w 0x264e29889930d61 0x1ac2501c74717d9 0x1c340994a658cfa 0xbc322898c9873)) (q (w 0x3c435e85b90ce2 0x21140ef88d7092a 0x1f2c296867d14ba 0x23cc47688b910d2) (w 0x1a6a017c38511d2 0x171447581df84f6 0x23a447987cb005e 0xd841d4402f870a))) (q (q (w 0x1c7c3ea8c108d37 0x1d4c3aa893b12ce 0x16e413d832f0e9e 0x23a447688b910d2) (w 0x191422e47cb870a 0x18624c6c59d01e2 0x1eac2984a5d87f6 0x30ee1788cca9823)) (q (w 0x344620587ab0a6d 0x22d268cccab065d 0x32cc29a4d3b9926 0x351e02683669967) (w 0x1eee3dd8a0b0889 0xb126a4c0670409 0xfa42c94d4b838e 0x822659ccb307da))))) (q (q (q (q (w 0xafa6a6c1b904ca 0xc40574d4f831a 0x3f43cb40318162 0x26743f686629aa3) (w 0xd2406e844c9aa7 0x355e50b865e9aab 0xcfa3d3c5310f4e 0x13b427080b90026)) (q (w 0x3566030845b08be 0x141628483b50a09 0x6ca284c9a50fe9 0x10642a84d5b86aa) (w 0x203a6afc5251abb 0x19f45a34d618ede 0x1ae433a4d638c0a 0xf840a280909acb))) (q (q (w 0x2ac05882370072 0x17a433e8a3087c3 0x14ee29d8a109463 0x222a508c4ef08c5) (w 0x20543594d678aea 0x2e9a6b5ca951ad3 0x26442354ba780aa 0x16dc44949918a62)) (q (w 0x35be20a86309adb 0x35c613f841515fd 0x26ea6b9c6050d6d 0x18d44c84d758a16) (w 0x356e1ab8d5a9aef 0xd326bccbad0b01 0x1a5a3aec6c10eba 0x195c3394947928e)))) (q (q (q (w 0x167c02785a09af7 0x35f63f5865e809f 0x35fe2df855b0af9 0x10d423f4d818bce) (w 0x361607387789b07 0x1de26adcd5b08c5 0x16526c3c0f301d6 0x156c0274d89901a)) (q (w 0x1ac26c5c6570b7e 0x26642c94d8d8c16 0xdc41d0499988de 0x18a26c8c48f1b1f) (w 0x18145b289d193a2 0x365621a845a9b27 0x172c6cbc48f0ced 0x2dfe2478b7e9b33))) (q (q (w 0x12446cdc35508b5 0x356e2488d5a9b3b 0xafa242c48513d5 0x28945b149eb9ab6) (w 0x13bc3574b639272 0x368640686b29b3f 0x11b26d1c9ff0891 0x16b42b44da59272)) (q (w 0x3b46c24da78aae 0x143421889909b0b 0x32941984da98976 0x261c3594ca5860a) (w 0x71c53b4dab8cfa 0x29de16582c71892 0x6420c81e50901 0xdcc270845909da)))))) (q (q (q (q (q (w 0x126c250844683cb 0x11b45cb86628943 0x36be19c83371b5b 0x31ec6d8ccaf0cbd) (w 0x28826d9c8c10b6e 0x36d619a833901be 0x36de331893b0fd5 0x36ee1458db9858e)) (q (w 0xaa26dec55b0ca9 0x335439c4dbf8516 0x370e06b8a449b83 0xa2c08d883f05fe) (w 0x116c020845c9b8b 0xd641b888309b8f 0x1a8412183229b93 0x172c16086710b0a))) (q (q (w 0x19641b8855d035e 0x165c4e986309b97 0x102c2f385b504f6 0x7042e583ab0b0a) (w 0x23142ae82b70066 0x19546e483711b96 0x196419d88cb066e 0x23026e4c2cd1112)) (q (w 0x165c2d585b10b02 0x70416487430f8a 0x22f26e5c33b066e 0xd641c087cb0a96) (w 0xabc1b888c51b96 0x48c6e482890ca2 0x11f423c81550236 0x12ac25784b10966)))) (q (q (q (w 0x484199865908ca 0x371444f82cd1112 0x371608d883e8967 0x41a259c48f0965) (w 0x3642648bfd97fa 0x372e26a8ad89b93 0x35944698dcd860e 0x46c41f8dc9117a)) (q (w 0x371c45a84b3066a 0x12bc23e80c10666 0x123c25884ab0cb2 0x324e2638c928967) (w 0xb0c15e82971999 0x36966d2874e9b9f 0x11326e8c4951b8d 0xcca6e9c0d90992))) (q (q (w 0x12546e8845d0176 0x25526e8c4ab0962 0xce42368dd58a26 0x172c4454dd7866e) (w 0xca456386b29bb3 0x1d4440787fd158f 0xa2c180876f0fba 0x376e33e833b0672)) (q (w 0x362a6e2c4c91b89 0xcdc2364ddd8c06 0x3640834ddf8672 0x1e546f1c7011bc3) (w 0x46c41f8de59bbe 0x379c6e888b49bcf 0x324a259c4b31172 0x1a346d94d539aa6))))) (q (q (q (q (w 0x379e49c8d7c9ba3 0x116c05d804101e9 0x37a625584b108ba 0x22e26f5c46d1171) (w 0xd5c2314ded9b5e 0x371469d4def81de 0x22d433187ed133a 0x37c62438dea9b8b)) (q (w 0xce419b87eb1272 0x11746fac6631be7 0x3bc6fa8de89bef 0x37dc05d8c630666) (w 0x12c625584b11b8a 0xa2c15482ff107d 0x318c199889f01de 0xcaa6e2c0cd0176))) (q (q (w 0x37c26f4c75905fe 0x371422e8339066e 0x1fdc3f586dd1272 0x32bc2b34dc58cc6) (w 0xcd42db8caf8cc2 0x5d42a54df18676 0x22e4212848b1beb 0x2f4c13f88231b5e)) (q (w 0x12c445e84ab095e 0x37e6212854a8963 0x12c625984b1119d 0xb02259c5e91be1) (w 0x6a41614dfb835e 0x37fe3fb86629bfb 0xcec19c82db1911 0x28860668a2085b7)))) (q (q (q (w 0x32262a5841f0025 0x380629084190a95 0xcca701c65b1989 0xaa2702c01d0026) (w 0xd5422f4b919722 0x382607082a89c0f 0x3482705c65b08fd 0x8fc0d84e0d8ab6)) (q (w 0x384608b883e9c1f 0x31824d7c65b135d 0xcca630c33b066e 0xb0c15e81af052e) (w 0x38562bd84609c27 0xe9a6f3cde708d9 0x13f43564e1786e2 0x2c5e4ea8b169c33))) (q (q (w 0x386e05d80ef0665 0xc1c466c8cd0cc5 0xd745f74e1d907e 0x322270fc43517df) (w 0x148c0b9848b1c02 0x34ec6a984b7117a 0x26741998e1f116a 0x232c33187ed022e)) (q (w 0x322670e8daf1172 0x322405d80ed0665 0x2fbc1994c899c3a 0x22d421a8e1b022e) (w 0x3874644889f1b6a 0x22e25f7cdaf1172 0x3742644cdaf0916 0x2fbe46984b117de))))))) (q (q (q (q (q (q (w 0x1fb449685b70ad9 0x230419d83350cc6 0x33842c94dd18352 0x196c46285b30c0a) (w 0x387643187949c03 0xb04169818d1ba1 0x197419582f1057a 0x374633187f70eb2)) (q (w 0x161270fc55b14cd 0x2ec6e84e2186aa 0x37a47084dd1818e 0x374444f86630fee) (w 0x37a62488dc69ba3 0x37a46f6c4351bd9 0xb4a6f4c33309de 0x388e15e82c1034e))) (q (q (w 0x36441f831b17da 0x1d1c4ce8449019a 0x198c44f87f70fda 0x197419a83391b6a) (w 0xccc5f78de9116a 0x8a43a44de99ba2 0xcac64b82db85b6 0x259c6e98bd31c4b)) (q (w 0x1fac3ac8747133a 0x36d433187f70fda 0x1a3419a88c910ba 0x388e6318e229c4f) (w 0x198c17f80d71175 0xb84711889f0516 0x12c4093812505d6 0x22f471388b50cba)))) (q (q (q (w 0x2fbc6e883331bd2 0x13f46f68dc49177 0x389c45a88bb107e 0x22ee5f78de9117a) (w 0x1bdc5f7c28b1a51 0x3346318107113e 0xddc2ae835d08be 0x4c59f852908f2)) (q (w 0x371c27e84f9024a 0x22e432c8489086a 0x157619988cb1bae 0xb840928e1b0fe1) (w 0x13bc6e3864b0d56 0xccc43086b90926 0x2cfc2ae88bc967f 0xf4c2fc86ac8abb))) (q (q (w 0xeac1d383f70026 0x1b841954b3f8b96 0xce407082ff0896 0xd6459f46e1866a) (w 0x1f2c03388b9091e 0xb344448c011bae 0xbb4370889f17e6 0x20fc09284c905c2)) (q (w 0x1f2a370c3351196 0xb044448dd7035e 0xc6c5f980ed059a 0x77404f8072967f) (w 0x1ba406f89cf17fe 0x14dc17e8c97145e 0xcac1978a910d0a 0x1b744b387dd0f4a))))) (q (q (q (q (w 0x1dfc4ce87590e8e 0x217419c84450f12 0xcd400480051192 0x227c002c28b0676) (w 0x2312004c6e1167e 0xcd454946e98b8a 0x19ec3ee4bff8676 0x802600c33b0672)) (q (w 0x99444482050cda 0x2a4419781b903ba 0x19c1788c010d56 0x1c0436e810d126e) (w 0x1dfc0c687590e8e 0x37c22489fd0f12 0x27f614583350672 0x227a600cdd50dbd))) (q (q (w 0x12dc59f8c9793fa 0x22d419986e10012 0x12c445d88cf0aba 0x14941ea80128013) (w 0x283449b46e18aa6 0x227c19a833901be 0xbc417081250636 0x1b86370854c941b)) (q (w 0x227c0668bc10581 0x2674163828b0892 0x377c3ca878d0e8e 0x5cc370848d1172) (w 0xce446584f70d5e 0x1b8650686b9066a 0x2cfe19a80d917f9 0x49417686ab096e)))) (q (q (q (w 0x1ae450686e1107e 0x157445a8009117a 0xccc45d88cf0962 0xbb635c8a348013) (w 0x1cb445c848f1a71 0x13fc0098339066e 0x22f446589ef096e 0x5ec444455d85da)) (q (w 0x22e40768e131242 0x5ec3378d3882f7 0x13fc0098dd71172 0xbb445e831b1196) (w 0x191c32686530aba 0x54c0aa847c8dc3 0x1604009803d0a52 0xb3444487cb0bf2))) (q (q (w 0x5ec157866f0cda 0x19444658dd71172 0x157417688bd01da 0x1b8435686470ca6) (w 0xbac092864d0636 0x233c25880090fc6 0x1ef2004c3331176 0x5ee155803d8dba)) (q (w 0x227a175c36b08fd 0x122423e455d857a 0x123c23e46e18cb2 0x32432c85290fc7) (w 0x2836465801d0182 0x1ab42fc89af1061 0x32432c80c70caa 0x267c6e94d298182)))))) (q (q (q (q (q (w 0x22f445a883f0a62 0x12dc27984f909fe 0x27f42ae499f866a 0x343469488b50cde) (w 0x34a606380bb0d56 0x11f4002866f0ab9 0x22f445a86a90a16 0x13cc27c83df133e)) (q (w 0x19645068d29096e 0x31c06080c90176 0x13cc39688bc8abb 0x267e19c8337096e) (w 0x1ae4506cdd71179 0x1cb24cfc99f0d56 0x1cb625b8339066e 0x4ce154870b0265))) (q (q (w 0x20fc385ca431169 0x1cb445e84f709de 0x300445e472d866e 0x1aac22e86b9116a) (w 0x2ec06483370e5a 0x1aac24a85028e5b 0xa2c44f82bd0cde 0x11b43ca8747058e)) (q (w 0x1cb419c8337022e 0x140e05d80c7133e 0x12dc27b8b3f107d 0x1ae424986ab116a) (w 0x157445c872d0a06 0xcdc249870a8a07 0x1f7439882a88abb 0x37945e488b48e17)))) (q (q (q (w 0x2ec0648e110aba 0x1ad440585668abb 0x1abc2f385f91182 0x14842d5801d09e6) (w 0x123423e86710a16 0x232c35c855d1172 0x304064833b066a 0xb3413d88888abb)) (q (w 0xcbc17f889f057a 0x1ad440b87590656 0x1cb645c87e30a16 0x20fc396851314d9) (w 0xcdc2ae88bd022e 0x30406480bb0672 0x12344d940c7818e 0x1cb627c8d0c8abb))) (q (q (w 0x140c320867b018d 0x140e32b8670818f 0x3845c847e38b8a 0x374a070c3350672) (w 0x22f41958751133a 0x196419a883f0aba 0x7439688b5022e 0x232c23e847f07fa)) (q (w 0xbc406080c90176 0x4fc64b472d8cb2 0x30e43c4413f8636 0x20fc06c8dd30992) (w 0x122445e88b5027e 0x43c19a872d091a 0xbc464c413f85e2 0xce419b846d0f2a))))) (q (q (q (q (w 0x2f2209fc13f1172 0x4fc063472d8926 0x22ec46784b10012 0xc2c06b81328013) (w 0xf6422f40c78516 0x34342448cde8267 0x4cc22e413f886a 0x202e66f845c8267)) (q (w 0x222446081e10ad9 0x1140c681a7035e 0x202c064834106ae 0xcec19a8861092a) (w 0x42c033878d125a 0x1c3409a80830e02 0xcdc19c846d0f2a 0x227c631813f1172))) (q (q (w 0x234c267810f018e 0x2cb2064c83f117a 0x1e344a280c91646 0x22e419b833908da) (w 0x31c44f8c63027e 0x234c41f88bd099e 0x20fc4698307021e 0xccc70d8970818f)) (q (w 0x22ec4678009018e 0x318444440c98962 0x16ac2e88135918a 0x102c1d183ab06da) (w 0x12dc27d85370026 0x42c033835708c6 0x24e438087c50f46 0x22e423687950f22)))) (q (q (q (w 0x232c19b80c9086a 0x31c1998e1b0672 0x12c445d88cf0012 0x22ec4678495117a) (w 0x233c25880c7022e 0xcaa063c0091176 0x3b46fd40c99a56 0xc1c444883f005e)) (q (w 0xbc44698bf3059a 0x45c183883e805f 0xa2c44f802f0666 0x19f43ee86950512) (w 0x1dfc469833b0672 0x324c2638a0b100e 0x233c45a88d3117a 0xbe00480c71176))) (q (q (w 0x324c3bf89391bbd 0x22f406388b5005e 0x248a017c00911a6 0x227a063ca95102a) (w 0x3584491413f9bb6 0xcec19c850b0cfa 0x172c33841e18516 0x253440685928963)) (q (w 0xcec19b870d8c0a 0x267e54a87769017 0xcdc5c0870d1189 0x1c36469867d0676) (w 0x1ef24d9c5bf0a05 0x2d32536cc7b17ee 0x1acc30185a10372 0x29b42ad8bf7102e)))))))) (q (q (q (q (q (q (q (w 0x222413d87e30cda 0x227c46282cd0cae 0x125c3868ddb1016 0x24469867d005e) (w 0x22e2386c8bb119e 0x20443c7852308e2 0x234c19c83371246 0x2cfe2468dea9647)) (q (w 0x22e25c8c4970cf1 0x19dc32c8bf39bbe 0xce419b8b3e97ef 0xce419b8470967f) (w 0x30e629188b89803 0xcec19c828b0eed 0x303444447778cfa 0x1ddc44f8795059a))) (q (q (w 0x25344624777952a 0x1ddc24b86770cae 0x2a5440a85ab0cfa 0x324e27684628eef) (w 0x156c690837117e5 0x16e446288c10cae 0x16ac16688890b6a 0x24469870d0eee)) (q (w 0x2fdc45d88cf005e 0x1c343bb8b3f0b56 0x233c017800911a6 0x24469813f1176) (w 0x31ec5138c608013 0x6540bd402f9112 0x18423e413f97fe 0x1964502417b88f2)))) (q (q (q (w 0x1744017470d886a 0xbe2e586e90b56 0x24386c4890e19 0x22ee1ed85fe8eef) (w 0x119424683851179 0xa2c06f813e967f 0x4fe4608b3f113e 0xb8410a866d0d51)) (q (w 0xb0409c86ac842b 0x10ec10a81250636 0x6342f3864b0ca6 0x15b42b3817b113e) (w 0xcd4460813f17fe 0x196400680150676 0x4962e588890b56 0x4940e0850b1625))) (q (q (w 0x1f143a3892d1026 0x222463087c90f82 0x171446285d10b56 0x240178777116a) (w 0x4e624789ba824b 0x22f44fe84b70009 0x283c246889f000b 0x1209fc6590ce2)) (q (w 0x365a002c13f0d72 0x123c338413f859a 0x10d4244817a842b 0x16d440547778cb2) (w 0x2c543d18d1293fb 0x7042858523117a 0x10d42448a049627 0x2c4e32c8b13116a))))) (q (q (q (q (w 0x19640f0813f113d 0x4fe09c8b131112 0xcdc3028bc70b25 0x1dc1d34b138676) (w 0x230445a837306aa 0x19dc16785ad000a 0x2c4c247889f0cb2 0x16d44444b3f8a16)) (q (w 0x19642478677059a 0x234c2858b3f1626 0x4940048139027e 0xfe421d80188273) (w 0xea44fa847f08f6 0x15402f8659091e 0x2cfe07f8482827f 0x196423f815902f5))) (q (q (w 0x2fce1be848f0c9e 0x2fcc5fbc13f0b49 0x49409c88c506fa 0x49632c80091196) (w 0x18a209cc05f08fd 0x169a497c567125e 0x27b40dc86b70c06 0x16e453649ed8a26)) (q (w 0xea25f9c27b1182 0x167c0e98c9794ba 0x2fcc2ad8b69174e 0xdd45c082cd1112) (w 0x227c66fc6570b8a 0x22f435c88d31bb6 0x5cc2a64d299bae 0x1f8a6e8c50b1b8b)))) (q (q (q (w 0x49445c80091a52 0xce406f84489a53 0x20544f64de5866a 0x125c45e8ddf152a) (w 0x22e419b85c506ea 0x1ee463d49ed8cae 0x375e6eb88b898f7 0x2409289ed1a51)) (q (w 0x34a624b88bc93db 0x191435582b51791 0x13bc33886790c82 0x37ae29285489bd3) (w 0x284432285750ce1 0x190c369495f92be 0x1dc16688c10cee 0x202c44485ab0b5a))) (q (q (w 0x19f46ed889f13fa 0x37ee46586b911a6 0x1f24708c7470589 0x27f42cc86371c27) (w 0x70419d83370c0a 0x26f4711c8891c37 0x1d1454a8dde9c4f 0x227c14582c71c53)) (q (w 0x22f46948dfb1c4e 0x49445c89ed118a 0xd542be49ed8012 0x27b40928dd69a53) (w 0x4946d788ce824b 0x12dc6ba853093db 0x375e243843508ba 0xcbc1958ca305b5)))))) (q (q (q (q (q (w 0x1d1c3ac88c910ba 0x22d46a98dc91bca 0x1fd44ce89a51bae 0x2419a86630fda) (w 0x41c06689ed1172 0x37fc09288cf0e02 0x31a216dc125119e 0x36e24f6c435090e)) (q (w 0x192c3554db98c6e 0x375e29489ba9b93 0x2c26fdc6270a69 0x38941974dff84aa) (w 0x259c42ec8c910ba 0x1fb43f587590e8e 0x23266da86630fee 0x22d421a8e0102f5))) (q (q (w 0x1a3419d83371192 0x5ea464c1271172 0x1dba700c6410c96 0x148c4dd4e258516) (w 0x148c24589ba9c4f 0x233c6d788b91c57 0x2409282db117a 0x49620f854a8013)) (q (w 0x2c8216dc0cd1445 0x20fc41180d900e2 0xcd419c817302ea 0x19f44c386b49047) (w 0x2c863fa8662930f 0x20fa716c35508c5 0x112406c8e2f82e6 0xcd419c87ed133a)))) (q (q (q (w 0x22246708c609c63 0x10e422e4ce1918a 0x38d664d88c49c67 0xcc2702c0191c09) (w 0x232c7024a199432 0x17042e78ce09c0b 0x9143004ce18b56 0x38dc67085849c6f)) (q (w 0x38ee21c8e069c73 0x36bc45c8009185d 0x38f62ad8580985f 0xf5c0d783591c71) (w 0x148c713854b0666 0x20fc0a7831b029a 0x34ec22484b701b2 0x198c3f68e31133a))) (q (q (w 0xce46d788b9185e 0x11046448009066a 0xf5e19a83391442 0x79621a81e508b5) (w 0x318c0f28b271171 0xce44658337019a 0x193c6708a7883cb 0x118c7038a1109da)) (q (w 0xf5c45a835503ca 0x152a1ebcc891196 0x12cc4694a218a4a 0x30be4608ded1792) (w 0x23126f6c51d1455 0x642908c9b18de 0x234c3f58a251bda 0x36bc25986611172))))) (q (q (q (q (w 0x7941a7845908a6 0x232c19b8c2f18c6 0x23042db8c890012 0xce446a41e587ae) (w 0x23042db8453866a 0x3340f288b507ae 0x13dc18d814e91ab 0x3644698e31107e)) (q (w 0x235422984b30cca 0x23042db81e5116a 0x227a0f2c00907ae 0xf5e0f288b51b6a) (w 0x371c46480e90665 0x22e421a85231792 0x13c419c833708da 0xf5c33187eb1272))) (q (q (w 0x90449944539912 0x1094231814f029a 0x784154854b019a 0x1b7422988d30602) (w 0x322400486630fee 0x13c40f2889f0516 0x3812120c17307ae 0x114e29283d78a3e)) (q (w 0x90441f828b12f1 0x227c33187f70dba 0xc2c07041e583ca 0x13cc27a88d3107e) (w 0x192c35340e1896e 0x9061e883d508b6 0x12ce35c8ddb11a5 0x30e41458e1d1801)))) (q (q (q (w 0x12cc27985490a16 0x22d2464c1e5119e 0x1522070c4ed01c2 0x232446980e103c2) (w 0x794467828b0966 0x12dc2768d3a81c3 0xcdc5218e2e83c3 0x41c06689ca9193)) (q (w 0x7842a988c9116a 0x1e543c68701133a 0x7862858c391802 0x142c0f086b91645) (w 0x23261828ac283c3 0x13d446ac1730a95 0x2b0e0dc82ca92f3 0x156c2df8b238b42))) (q (q (w 0x231430188c10cae 0x25144a686b31672 0x1d3c3a889671276 0x25e441f83070656) (w 0x78435c88d30cfa 0x293a4bcc1e5119e 0xb344448c2f860e 0x24e46ef88b913b2)) (q (w 0x112c3c4877f0eb2 0x22d4469883f01b2 0x12dc27684f309ea 0x227c0f089790a92) (w 0x233c19a833901c2 0x258444f40e183ca 0x16640e08889059a 0xcdc32b88c50c0a))))))) (q (q (q (q (q (q (w 0x140c46741e18676 0x1f040f0444b83ca 0x19f43ba876f0e8e 0x25e6145833b0672) (w 0x22e433c8e2903c1 0x79446786710cb2 0x276643187c883c3 0x388a0f0c28b03c2)) (q (w 0x78461cc89f059a 0x23140f288cf0cf2 0x27642c941e18896 0xcdc0f085ab0c0a) (w 0x233c61c828b0676 0x2624444444b83ca 0x794467844b1c36 0x79446781e10dd2))) (q (q (w 0x112e121860083c3 0x190c323857f0576 0x230416681a90cee 0x27f42d585ad1112) (w 0x1ba6469867d1016 0x2fcc66f836d1c19 0x195c33b82cd1112 0x12cc44f86e9118a)) (q (w 0x233c07081e10d72 0x9ec536480b83ca 0x16ac2df85c71112 0x1954254854a93b3) (w 0xccc14b843f1046 0x337c1aa8359116a 0x156c53c880b1c0a 0xb344448bf31196)))) (q (q (q (w 0x195c22989d90cee 0x12cc44f86e9118a 0x233c0f086b901c2 0x10ec0bd40e183ca) (w 0x337c1c08d2083c3 0x386c5f988c514f2 0x232c0178677059e 0x76407081e5119e)) (q (w 0x106470244538d1a 0x150c01786709017 0x114c324864f096a 0x384405868d0012) (w 0x2312017c1e5119e 0x79446786571c36 0x138c405402f805e 0x202c3438dd888a7))) (q (q (w 0x1ae4070867108a6 0x794467802f11a6 0x2425a880a9047 0x208c320864508a6) (w 0xbe070802f11a6 0xbc1ebc3f907ad 0x138c445402f81c2 0x18fa229cddb11a6)) (q (w 0x114c33d868718f6 0xa2c33885ab0b9a 0xcec19c82cd113e 0xbc44481e5119e) (w 0x114e0f288cf0cea 0x231431fc5c70ced 0x12cc44f86e9059a 0x79446784530d72))))) (q (q (q (q (w 0x384405802f1112 0x12d427188d288a7 0x262444f8e0512f2 0x38400489bd0832) (w 0x1914320802f1112 0xbe0f288cf08a6 0x1ae425986e9113d 0x114c32b88c5005e)) (q (w 0x3841eb81e5119e 0x233c24b80e1083e 0x171409a402f83ca 0x3862d587c50ba2) (w 0xbc45e8ddf0f95 0x19642478674826b 0x2ffc09a889e83cb 0x230463087c1125a))) (q (q (w 0x17142e58889118a 0x3843c885ab0ba2 0x12541fa88b481c3 0xcdc5078671113e) (w 0x2a5440a86b6826b 0xbc45e85131bbe 0x4d432b88c50c0a 0x30343ca413581c2)) (q (w 0x4d609a88891bbe 0x8521ebc27b0c5d 0x4d445c82158cb2 0xc0434b40e181c2) (w 0x114e3ea862c826b 0xa9a259c02f1419 0xa7416746758602 0xbc34686bc8dd3)))) (q (q (q (w 0x4fc69040e181c2 0x22241c2855b16d2 0xbc45e88cb059a 0x171445c83710cb2) (w 0xe163a38d0e827f 0x33fc16385350c42 0x22d464d850b18f2 0x227c167828b000a)) (q (w 0x171401788bd027e 0x12cc45c865916fe 0x348209fc0e111a6 0x17141b8865917ee) (w 0x2c4c63c8dfa9017 0x181423c850b1776 0x22d421a802f117a 0x19dc166889f000a))) (q (q (w 0x22242e88659091e 0x234c09f88c51c36 0x208e25988b901c2 0x142c46085ad1625) (w 0x139c22d84b506aa 0x208c1b58e050d0e 0x1445a89ed086a 0x174433b82cd113e)) (q (w 0x4fc4628e1b1112 0x22e432c8009091e 0x1607088d30966 0xe9a004c9950d6d) (w 0x156c40540e183f6 0x12ce58f8108827f 0x80a411c5ab0ccd 0x295429b49798372)))))) (q (q (q (q (q (w 0x116c06684b7021a 0x1c044d28e07132b 0x1fd46f98355086a 0x338445a88b90fee) (w 0x22f46a98daf0cc6 0x276600288cf005e 0x22d46da8dd310b9 0x1d1c3ac89d9066a)) (q (w 0x259c3f6899d0fee 0xbc45e86630fd6 0x117a42ec005119e 0x37cc1aa8435132a) (w 0x1fd438089a510ba 0x198c67088b90fee 0x233c01788bd1b5e 0x1c0437d485d800a))) (q (q (w 0x198c4ecc7f7132b 0x283600288cf13fb 0x36bc45c84351bed 0x29565068005119e) (w 0x227c41f831b1879 0x295445a8db51ba6 0x36cc6f885e7141a 0x24b42b6818d133a)) (q (w 0xbc45e86630fda 0x23042db83350676 0x283600288cf10ba 0x14c4637850b1c69) (w 0x269450684b71a76 0x1fac3fa899d144a 0x36bc33188b90fda 0xcdc42e88c10b6e)))) (q (q (q (w 0x14467802f117a 0xbe1aa83a0800b 0xe8a42ec36d0751 0x7441034a0d87f2) (w 0x29b61ba859e94ab 0x2b22589c3551b29 0x10ec23e4ac98876 0x2fce327857c963f)) (q (w 0x193c2c08e0f0af9 0x2a9e0668aa697ef 0x379a61cc27b180d 0x116a61ec339066e) (w 0xcdc62f4c6189de 0x8f40d84c5f8676 0x31ee18d82c098c7 0xcaa644c5b70ccd))) (q (q (w 0x1ec1d14cdf8602 0x27541ed835e99c3 0x37c0834d0f8742 0x354e4ac82c89a77) (w 0x64009801d0f39 0xdf41db4d9591c2 0xede32d847b08fa 0xaea6d7c2570c31)) (q (w 0x1b7a6d9c1a9052a 0x10ac6d646df86c6 0x334e32d8cd29b5b 0x6c26dac4930ce1) (w 0x17a46574dd98086 0x2f1620d8bc4995f 0x33e26edc67d1325 0x2cf26f3c223062a))))) (q (q (q (q (w 0x10ec6f64b3d8172 0x107c00c4ded89c6 0xae43564df18832 0xb1a15cc64f0c96) (w 0x37ce49c893b12b2 0xa6e05e82b10535 0x812158c7fb0551 0x1e603c81a30506)) (q (w 0x1a5a0d1c4ed136d 0x27dc18482a7045e 0x13423647fb928a 0x1fac3a389390592) (w 0x1cf46144df78fee 0x9ec2dc873d858a 0x28e26fdc18102fe 0x37ec42a4e058a26))) (q (q (w 0x28ec38d4dfb859a 0x1cf613d873c9c1b 0x383e0c0817f0b56 0x19d60be81810ce9) (w 0x30a270dccb5020d 0x125422e4c2984f6 0x33de67b81069c3b 0x2b2711cb8110e9)) (q (w 0x16520a0c0b10282 0x3cc5654e278c0a 0x34ce2438d329597 0x41c590c6ff1641) (w 0x38be248845c9c53 0x11aa718c50b08d5 0x1c408649b5936a 0x38e66db82c49c6b)))) (q (q (q (w 0x21fa71fc653057d 0x6040bf86b91c72 0x36de6db8c749c73 0x19c432b85b510e9) (w 0x2e441668855092e 0x36dc43f8e390b56 0x5fc70681ea9c83 0x2154720817d0302)) (q (w 0x21fc71c8b91059a 0x290c41b4e419b6e 0x19641b082ed10d2 0x19c41d488650c82) (w 0x206c24b84251bd2 0x2154720806700e2 0x21fc71c8b91059a 0x37a6707881b9b6e))) (q (q (w 0x206c6f485d110a9 0x381a40dcdb710fe 0x299a6f4c435090e 0x198c43f4e0f8c9e) (w 0x39063a38c749c73 0x36dc43f4e438fee 0xb3461488549b6f 0x1c843f5866710fe)) (q (w 0x3312614c7431276 0x30a41624cc58ab6 0x389a614c18102fe 0x5fc16287430f8a) (w 0x21a2713c1830302 0x205c35b851316fe 0x6040bf82c50e8e 0x391632b881b10da)))))))))) (w 0x723c93b1665 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,60479649857616),(5,1703885830509216145507382959587332),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(23,8560320693277451485382),(24,7674638256168252850309),(30,2924853),(39,75264709141079201391853665),(60,8560068465856640852101),(91,15384953880132746117139),(99,23019364446),(100,491570),(112,70125667422908825434661029),(130,29058301960),(142,9224371956933029240979),(146,8302034753247350726816),(152,85837127758382136922685460),(153,972894631594926228),(154,1711436585126035509),(156,74356907868128918665224327),(159,9187532518029124100264),(160,62870636581021727692275848),(189,9076798002144061571207),(206,10773132750418941878276),(207,10773348927599370608644),(209,1013428677710069965),(216,810742502202318980),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(229,10847144907794660253702),(234,95668787273862),(235,126455515504774),(239,68726389776425),(240,9076798003793396162695),(241,1261034836450385940),(242,140754200223928),(263,14794766160564486242338),(266,140754200363223),(288,77380587498748243787522253),(298,68009752131199995640807559),(316,335889),(333,102266997989525),(344,419245489656327939787882393938688118669316),(348,626468994951359375908892221589),(365,671102870770851908),(371,999894785526513806),(373,9076770979996205965462),(374,9335178538108174377117),(375,9224227824150620029085),(393,9335106447525834768546),(394,9335106447525364908189),(396,27716960366),(409,80273342496835),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(422,1459221259950268420),(425,972890232742617221),(431,1026937276964839556),(435,1468220762757849094),(436,1468229558850871302),(447,1035945575865442438),(450,20871757918),(471,15053020595190753755202),(473,923326993851793540),(475,69823657410009289765077124),(476,932334193106534532),(478,986377388634980484),(479,119860593524899),(484,21542109192),(491,1657385142991847465),(496,66800826099900788803485832),(506,47834460635189),(549,138554371571901),(553,1914090322020401200),(573,999917878962077846),(576,123709488226454),(578,1013430876867567764),(592,1531276106215890964),(594,126035018123768025208995866),(600,1153058410315161816),(601,22884286472),(641,1153058409375654104),(642,1135030266232471708),(644,3088737),(661,1008928926440472731),(669,9335178524913900683425),(684,1787985133870800962),(686,9187586557925178097814),(688,68725987065948),(717,1878034033519509524),(718,1121531562716471480),(763,2515288693821595319438654726225964),(767,130307430383788),(768,138554371571884),(778,16040902862),(779,16040902830),(780,16040706222),(786,1585326998728441905),(799,9187586561223779877033),(826,169333179719715),(845,1044953874765512775),(846,8389451824),(864,14351864145614343290884),(865,101716705206406),(866,14499438098204019703812),(867,3449113),(868,23690330206),(869,14352044302795457003554),(870,14942159955973048942596),(871,2629652),(872,15089733908562725355524),(873,623997044066210344282984095880),(874,15385147558008749203476),(875,393236),(876,14499618255385133416482),(877,47834460635174),(878,3547445),(879,12618036870511105581135),(880,9187478466036428849302),(883,3252489),(884,12416516149),(885,3481873),(886,3547409),(887,14352044320389790793794),(888,3252501),(890,3350805),(893,2293909),(895,3514649),(896,3547417),(899,3318043),(900,3416349),(901,36875853429412795251048468),(902,136903627808903),(904,3252517),(906,3350821),(907,3252519),(911,3449129),(912,3481897),(913,3547433),(914,14499618272979467206722),(915,14794766178158820032578),(916,2293897),(917,14942340130748496445506),(918,9335174021313602404500),(919,15089914065743839068194),(921,436900846740570182),(922,68725651447861),(925,115154169283443240294711316),(926,468401851789000739),(928,3449143),(931,3547447),(932,2515281252579394438835855339831324),(933,3350845),(934,80273342496875),(940,3547457),(941,3187015),(942,247610979993596671374374518788),(943,3252549),(944,3285317),(945,1837514832556367876),(946,3252551),(948,3318087),(949,3318109),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1945622115810689074),(955,1121518367436087431),(956,756685010740740136),(960,188022327517254),(961,6641584539998488272936),(963,68725986992181),(965,109407246106632),(967,3449175),(969,3837386685927465205798),(971,1026900988382969956),(974,954843394345042004),(975,12950091770787864870978),(976,1134987379439861884),(979,544992736026804316),(981,2891897),(982,963850593599782998),(984,1035908187637710950),(986,126034501659974905484714052),(987,3449189),(988,3481957),(989,1607835650211070020),(991,2941225),(993,3449191),(994,3481959),(997,1026920227353051177),(998,1008886589873487968),(1001,1022435323047624836),(1002,3481969),(1003,810728206269186100),(1006,1860053722890649650),(1007,657604719426961424),(1008,881506399244266231986032812052),(1009,140754200355032),(1010,1031448572636463213),(1011,940903649198873063455611125820),(1012,66527433293872),(1015,1657384043480408112),(1016,76472860098353092971626630),(1020,138548934582325),(1021,15385147558008279416877),(1023,53332153073734),(1024,419245489656327939787882393942537349005318),(1029,9187532518028922773672),(1030,3137895),(1037,139103321890851),(1038,1117012568181407864),(1041,25234841721),(1042,15385071003414905503780),(1048,15436906723),(1056,68726255165481),(1070,8560329700476370673800),(1071,11843372695856515293204),(1073,3547186),(1086,3137586),(1093,9445872513899271258316),(1104,77380587534781988810170516),(1115,571997213710776280842255786116),(1117,130307430326444),(1119,4464580473187864035348),(1121,828761848245551251),(1123,8449437547607555735699),(1124,208915598884909),(1126,991292),(1128,1116972980930379896),(1130,8302034753247350751389),(1166,12618036870511105556559),(1167,2892057),(1168,6936804533563372576901),(1169,25636610142),(1170,188022797295701),(1171,25636356179),(1172,37783433363963737478234150),(1173,8523332619641111781512),(1174,3416421),(1175,33249445004552116728627268),(1176,154487692648518),(1177,108313439240333),(1178,1387155418501259314),(1179,169330495422517),(1180,3383639),(1181,3383607),(1182,311304),(1183,409620),(1184,434196),(1185,696373),(1186,3416445),(1187,4612172460519632535612),(1188,4612235516962065334364),(1189,50583374045204),(1190,25636585575),(1191,2810137),(1192,2539643),(1193,3383390),(1194,2809950),(1195,1013432525396541492),(1196,188022797295667),(1197,1540401502702059558),(1198,1130524467246309524),(1199,42540427931310390674857142852433633428),(1200,2539573),(1201,105015374364819),(1202,1531292598621872157),(1203,3383679),(1204,3137917),(1205,6936791021115222950025),(1206,6936791011218812985484),(1207,153937332379656),(1208,972894631594459269),(1209,972894631594729605),(1210,3121521),(1211,37783433363966486458892368),(1212,8560118009301034106919),(1213,9187586561773535666345),(1214,1153060609405583580),(1215,13208364209916567396422),(1216,977380083239649332),(1217,29319845686868234897358860),(1218,25703686248),(1219,8389599326),(1220,1153058408301527209),(1221,423388948346871828),(1222,616564265379197312453949431965),(1223,175925887311889),(1224,436900847076171858),(1225,549499634189058140),(1226,3547285),(1227,3121461),(1228,33249297426094277889024070),(1229,2548021),(1230,3416405),(1231,1544801748974714930),(1232,3448953),(1233,9076843046387410722982),(1234,3514721),(1235,2892097),(1236,176478126587984),(1237,20737130544),(1238,1878030185027371028),(1239,1040450275608510614),(1240,3449173),(1241,1153058409308528856),(1242,1720563081526624343),(1243,990910679573217485),(1244,6863004042621361627236),(1245,122060287959175),(1246,1153058408301502633),(1247,3137857),(1248,8121024572),(1249,2547772),(1250,21542354982),(1251,3355836454),(1252,1112492474403037332),(1253,990910679573176468),(1254,9335178522163913654413),(1255,169330495365156),(1256,1724939137671037008),(1257,3023207),(1258,1044953874766020741),(1259,2150158270771006118241827568320546),(1260,3088533),(1261,846777897163399315),(1262,959370087072440467),(1263,8560320698775009263749),(1264,1121531561642492073),(1265,968383332164452484),(1266,3088693),(1267,2531449),(1268,66524010545172),(1269,4564086918821000524256616455143572),(1270,139102651064525),(1271,9445872513898734067869),(1272,9335025395928627650708),(1273,3121529),(1274,1044953874564694152),(1275,3416373),(1276,2793781),(1277,1535756613347213332),(1278,1220729),(1279,12581165904211053658180),(1280,257522057164249056065618214932),(1281,3547315),(1282,1108004270019068039),(1283,3137584),(1284,66498779274588898083504276),(1285,3514709),(1286,8228220748206714683528),(1287,9445854497302006636713),(1288,9335065929974743072916),(1289,1044936279962443912),(1290,1153060607593250925),(1291,3449209),(1292,8120664112),(1293,126455917699124),(1294,8121024560),(1295,8121024529),(1296,8302025743848535875744),(1297,544983389372448788),(1298,3383655),(1299,2941285),(1300,25636380763),(1301,9335052421375286984858),(1302,15384967400829514850324),(1303,14905446625006743552034),(1304,563010433540988976),(1305,1040432680804884615),(1306,9445872513899069612189),(1307,21542944871),(1308,210029672906839),(1309,27716370470),(1310,4612235510911798231069),(1311,270245117452124180),(1312,454896551270359060),(1313,47834460635165),(1314,32988906012692),(1315,4026966036),(1316,3557007380),(1317,434205),(1318,972894631258988692),(1319,21475328041),(1320,9076816019291618558130),(1321,3355779110),(1322,70126220762165797121491079),(1323,3121463),(1324,4026941478),(1325,3121473),(1326,16040730798),(1327,468400752277372936),(1328,2629670),(1329,67707742001203571661652110),(1330,210015110414430),(1331,1044961022799683748),(1332,3137879),(1333,1724930340168548422),(1334,9076870068535266394247),(1335,3137847),(1336,25703104550),(1337,67076517937190),(1338,2150145892881844370974053398265860),(1339,767554864691482099061698379780),(1340,76170960756909156876255428),(1341,76171071437359852419358856),(1342,4612235510914550038588),(1343,3984965147611575386129),(1344,959382182504931349),(1345,262473514794756239832709087236),(1346,940942028866989159237143601188),(1347,1540284404713799750),(1348,139102919516317),(1349,9335097462319832735940),(1350,9335160511064610136211),(1351,20804558886),(1352,20804182054),(1353,107598235323386771133603881),(1354,3514711),(1355,23018749990),(1356,188022327394355),(1357,89464348029142593159110694),(1358,1333121018595975206),(1359,226505905651804),(1360,188572754493532),(1361,208915598770268),(1362,5132058759699407531524040141357188),(1363,1387199404939059250),(1364,53332622934076),(1365,3506214),(1366,8389042196),(1367,3383334),(1368,4612235510914550038581),(1369,1153058409375523029),(1370,1153058410315186389),(1371,2621481),(1372,393224),(1373,68727664902204),(1374,563017030878797872),(1375,4026925064),(1376,1585328098240086065),(1377,2539687),(1378,1711436586065240109),(1379,14095024016102748274748),(1380,1108005919353659542),(1381,7859141737249454235781),(1382,193520556818449),(1383,1711436586065633372),(1384,98966516178965),(1385,1715922041267961924),(1386,4706086072895540145821421006397460),(1387,14647012050793696116740),(1388,8389361724),(1389,1711436586065690677),(1390,20804755494),(1391,153935184723973),(1392,14020088513049064480837),(1393,1531305793096949828),(1394,8117414157133615890579),(1395,70730683680981960566825122),(1396,1711498158918287452),(1397,14610298719827390726178),(1398,37783433251362199170162708),(1399,37783433354950489835978772),(1400,15200680126069894455316),(1401,4612172457770383466516),(1402,940942028867007175288410374204),(1403,8633927506343123763357),(1404,68725651144749),(1405,15385147558010427047996),(1406,3023201),(1407,3984965147614998298672),(1408,1130506872711053460),(1409,9224371956933029675165),(1410,2531609),(1411,102770058244436240212721684),(1412,7674638254518985392264),(1413,828761849185280148),(1414,169330495365155),(1415,1026919679208005684),(1416,25636356147),(1417,1031445275444175061),(1418,27716730918),(1419,70126110225840185393381574),(1420,846776246755033139),(1421,2302000),(1422,9335097462319832473764),(1423,9076798003793396162710),(1424,2302073),(1425,11438089342065709998306),(1426,2433032),(1427,47834259308564),(1428,47834460635156),(1429,1585320401457291293),(1430,391858252256002086),(1431,2793492),(1432,50583239802900),(1433,3375152),(1434,8449599696438547349637),(1435,176478126571600),(1436,1711436586065633340),(1437,8117553784115428565140),(1438,999887088206897294),(1439,9076798001593970114695),(1440,175929175973948),(1441,1927609368179417180),(1442,1724939137671036976),(1443,4501501009324749340720),(1444,4501491999925799870505),(1445,210015110307927),(1446,393254),(1447,1153058410315186401),(1448,8302025743849005645984),(1449,1044961022799618212),(1450,4026925076),(1451,972895731307806868),(1452,175930249445405),(1453,13134568226422339821604),(1454,1135032458745421929),(1455,1121523864994226360),(1456,13208364209916567248966),(1457,15237506058024617959494),(1458,210014909030494),(1459,9445854497301537136824),(1460,1121523316177813670),(1461,3121509),(1462,74357239914028594649227462),(1463,9076811514592278274246),(1464,9076770979995400192147),(1465,1121531562515169464),(1466,1121531562515243192),(1467,1153060607593251003),(1468,16040648878),(1469,274853821881965740856030101538),(1470,108211478896886720403914790),(1471,1121531562649379000),(1472,136904701649080),(1473,33249445004553216239992870),(1474,563006585048530982),(1475,1607845547359404080),(1476,13208422760010325221446),(1477,9445872500154570481824),(1478,9445746394417134698656),(1479,77379554476576516559077533),(1480,1153058409375604920),(1481,1121523316177961144),(1482,1697925787183448124),(1483,3088727),(1484,544992735825420370),(1485,544992735825420373),(1486,972891882009985093),(1487,68727597760606),(1488,13134969046789176180772),(1489,126458065182804),(1490,1035945576267300947),(1491,9076843046387410083975),(1492,4612172464367923232816),(1493,1022420481855627428),(1494,1022418282630906004),(1495,8781690634858913120422),(1496,1873557925374263376),(1497,74961075454361527884324984),(1498,14020088513048594579485),(1499,1135011021691650204),(1500,8449437547608159715461),(1501,7382745136),(1502,13208364209916567396390),(1503,8560329700476370092167),(1504,66497856797758229383905413),(1505,208915598639164),(1506,1071978770998018193),(1507,24092983390),(1508,9335065929974743187604),(1509,8560262141533553721480),(1510,1117019159479001129),(1511,25636610158),(1512,3088432),(1513,991280),(1514,1135033560404377661),(1515,125355601207437),(1516,1026937271394050132),(1517,98966516506685),(1518,13134969048988400787554),(1519,6308946005),(1520,15680218908594258329636),(1521,11400574283493642354724),(1522,11400641839687277518884),(1523,7563957791726800871560),(1524,14094443011076001415334),(1525,25636356155),(1526,2539699),(1527,3383349),(1528,21476384816),(1529,1062977070777917636),(1530,37782843027617681242554409),(1531,70126147096801536703266948),(1532,210014908588079),(1533,126035128867289459990429732),(1534,50583239688212),(1535,13134550210372281212969),(1536,188022797295683),(1537,53332622516241),(1538,130307430383781),(1539,29058629680),(1540,77380587620352029118365877),(1541,17614360195764927671581866039235985412),(1542,3547177),(1543,8121024553),(1544,66526963810396),(1545,10921224649951651635236),(1546,76472122102460217629556876),(1547,1612345848116322345),(1548,15053020599039849799746),(1549,3221561361),(1550,13577299091390624038989),(1551,153933574111237),(1552,13208364209916567396393),(1553,16644513833),(1554,21476384809),(1555,202317321011248),(1556,101716973125667),(1557,3023129),(1558,968371786755506323),(1559,175930249388061),(1560,118209647976595),(1561,3547144),(1562,3547156),(1563,67076719624284),(1564,29058629673),(1565,815249400095285269),(1566,66527433515075),(1567,6913040425),(1568,6510305365),(1569,7674638256169058181253),(1570,122406174359337265258348548),(1571,990910129817403540),(1572,2539539),(1573,1531305792627163204),(1574,136354743525417),(1575,1531277205727518788),(1576,990910129817165981),(1577,193520556793941),(1578,1153060605445120093),(1579,8117540287063797440669),(1580,130307430523052),(1581,53332622876701),(1582,2539603),(1583,196819561537603),(1584,9335065929974743187652),(1585,810740302977540228),(1586,193520556802125),(1587,9335025395928627847325),(1588,1139529467276443853),(1589,8117540287063797440645),(1590,1117015317564457080),(1591,1612345848116322374),(1592,1603406818918072355),(1593,968383331761438748),(1594,2539555),(1595,1261128856440053970),(1596,2891870),(1597,9334867750697129189524),(1598,1585335794821406800),(1599,208924121587772),(1600,208915598712892),(1601,126035128849273411945013284),(1602,136354743656489),(1603,208915598762076),(1604,25233924197),(1605,208915598639163),(1606,9150431836806961201300),(1607,32644834516286960214335529),(1608,1117010915222388856),(1609,8302007727800557535380),(1610,18790817799),(1611,8818588621107260407944),(1612,3547196),(1613,127008492937429),(1614,25390246427773483916345350),(1615,1108007568553975958),(1616,1603340298196131876),(1617,20804149295),(1618,1711543788650594349),(1619,126035128849273411609469005),(1620,940942028866989159240029577293),(1621,13208337187768912715823),(1622,153937332477957),(1623,4612231011163683176516),(1624,4464598511778985189412),(1625,108211847831768195333365839),(1626,18858582120),(1627,8121024520),(1628,13134568226422474448964),(1629,13134550210374026240036),(1630,168797668150216573936684183447023231483908),(1631,77380587498732848476881044),(1632,7969952822025031950483),(1633,107598235323386772811522116),(1634,9076870068535266418903),(1635,2621629),(1636,1720568579890094159),(1637,846776247694688277),(1638,108312969494662),(1639,8634103167071704154212),(1640,10920940921525859852293),(1641,127008023158934),(1642,3514388),(1643,10367538570177045381128),(1644,3837138962656104972296),(1645,126034354072506568654069837),(1646,25636487227),(1647,21475860533),(1648,7969930297429825036421),(1649,8412683654554367066212),(1650,70730204196258027511496836),(1651,1711471770639106140),(1652,2891784),(1653,21475860539),(1654,14905446625006944854050),(1655,981902380337037398),(1656,8188051516),(1657,28992028766),(1658,1531274456948449348),(1659,491540),(1660,1139540462862303419),(1661,3579091739247865643028),(1662,74961370777932934717407352),(1663,770096),(1664,309521885896220999690805190733),(1665,8560329700476840444040),(1666,2941239),(1667,14942340134597927993410),(1668,14610298741271156064322),(1669,227069955653670),(1670,1121517267924459668),(1671,71637415128356456358346950),(1672,114907086069852),(1673,1585335794821480533),(1674,1585320401323008017),(1675,103366442524835),(1676,13209309965838315200559),(1677,436900846270316552),(1678,126035128849273411945013316),(1679,959366236432547868),(1680,74357498236005667501834374),(1681,15385071003414905503812),(1682,8389402653),(1683,4624854909797813294788254985568404),(1684,1062977070778040533),(1685,2629682),(1686,1007676),(1687,64382642513860942950875268),(1688,1661881595122647120),(1689,118211795656837),(1690,1044953874564259973),(1691,1711436585126035547),(1692,1108004270019068111),(1693,18791178293),(1694,8560262142083242008711),(1695,8560262141533486194824),(1696,70126110225840184721735812),(1697,770089),(1698,9076770979996205891625),(1699,1468220762757849127),(1700,8560081976655523119113),(1701,170431214927919),(1702,8560118005450527875111),(1703,828761849185075237),(1704,8412683654553561759844),(1705,1540401503171960870),(1706,1531279404817883141),(1707,28253823080),(1708,38884482953724090928020864300525830295),(1709,68010194880076613185478804),(1710,9445746397715736682656),(1711,1153045214162182304),(1712,1724945734069534770),(1713,4612172464368661545008),(1714,9335174032859279851704),(1715,633901773896644844117984641221),(1716,28723593326),(1717,23019339886),(1718,1026913082138239016),(1719,13577290084191100600337),(1720,486445940870971409),(1721,25636429918),(1722,118761685311583),(1723,553996086789505111),(1724,70126147029240945290018964),(1725,1153058409375654072),(1726,27649843304),(1727,1121526065091354820),(1728,1121523316177797229),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1732,14130701413602044952614),(1733,1121527164602982497),(1734,210014908956751),(1735,8560329700476840444100),(1736,9187523510828929777860),(1737,4501491999926404235344),(1738,981901280825409620),(1739,1121531562716487864),(1740,1121531562515161272),(1741,1031445275444158674),(1742,1031448024491663570),(1743,9445872506202488479932),(1744,24093081710),(1745,267426484283635822124312592404),(1746,176477455401030),(1747,1603340847884836900),(1748,68725987041367),(1749,8389599342),(1750,66526292648006),(1751,16040706225),(1752,23958855784),(1753,8449455565305607004329),(1754,9445854497302006997205),(1755,2031651),(1756,1007737),(1757,991285),(1758,9224480049372071608498),(1759,169328817643540),(1760,2531348),(1761,32988906012701),(1762,9445746397716005191837),(1763,990910679573217413),(1764,1153060607593439420),(1765,68725181480989),(1766,8389304349),(1767,7268863942938726662278),(1768,9445746396616224645215),(1769,1531277205324726301),(1770,23019135063),(1771,118761685901447),(1772,887308094182588581),(1773,563010433071169628),(1774,1121523316177100897),(1775,22951944259),(1776,18791178269),(1777,29058834461),(1778,186922681524277),(1779,626468995135826796303411855517),(1780,125908511531156),(1781,9445746396616225063119),(1782,1139534415481462938),(1783,990910679572783237),(1784,1053966022494265479),(1785,27716730967),(1786,8302034753247350751377),(1787,1697904893777821703),(1788,8302034753247350358161),(1789,1121498024188354595),(1790,8449455563656138137748),(1791,4564057206446336809721012212007047),(1792,1130525566757953671),(1793,1071984270166999255),(1794,210029672931415),(1795,1031443076219551892),(1796,11363577188362316300317),(1797,8523368657784919343254),(1798,19931742246),(1799,1044961021927252132),(1800,29058547750),(1801,24092491814),(1802,71637304411861567680061588),(1803,8560329700476840345736),(1804,9335178530960543547549),(1805,8121024532),(1806,1121517267790217364),(1807,1044962122512638116),(1808,1062977070777933988),(1809,1121520014622244899),(1810,1878068121400131637),(1811,6980165667),(1812,991252),(1813,15101255815),(1814,1031445275444158612),(1815,1013430876733325460),(1816,188031454339154),(1817,990910679572709523),(1818,153934379515921),(1819,138554371571853),(1820,25234964515),(1821,1031443076219043987),(1822,1044962122512498852),(1823,950360688592978068),(1824,3547171),(1825,3088419),(1826,76473745609606683796815907),(1827,2547760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692197,get4 s2692197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39260c0817f138d 0x180c6c58c710c3a 0x31c640d886d1c8a 0x31c66388e410f79) (w 0x31c443f8e430cbd 0x30a66148e2710ea 0x5fc4a686051b11 0x19646cb41838306)) (q (w 0xb34289886918e3 0x16d430288550d6e 0x36262d5881b10da 0xb345bfc65716fd) (w 0x389c70288689c4f 0x1d1454a881b10da 0x1d1c40b8d8910ea 0x30a40bf8181058a))) (q (q (w 0x215413d8e489037 0x24ec3f58e391036 0x206e0c0817f058a 0x30a60c0817f0e79) (w 0x21c25e3cbc70b29 0xb3443c8dfb027e 0x19f42da818290e3 0xb3442a881b1106)) (q (w 0x21520c1c87110ea 0x16ac6cb48719852 0x31c243ac1830cb2 0x21520c1c5d10306) (w 0x6040bf81830e7a 0x33456a418390ea 0x1acc3028e228e7b 0x31d43a388170cfa)))) (q (q (q (w 0x215243ac81b1106 0x5fc43a82cd14a6 0x209438e48558302 0x19f428986b0904b) (w 0x6040bf8a7290eb 0x144c40d88830cfa 0x2154436818310d2 0x206e39f8c748307)) (q (w 0x19d20c1c1831b6d 0x21560c1885913ee 0x19d60c1867510b1 0x169243cc35508c1) (w 0x206a529c1d106ea 0x16f4330481b90aa 0x30a61ea83aa95ab 0x31d26c4c3d50af9))) (q (q (w 0x5f44e7899b9336 0x2c326cbc18310b2 0xbc450a49e793ce 0x198c4f282aa942b) (w 0xf8c12285fe93cb 0x31962628c649bf7 0x21640be818113c9 0x2c3442c49e58306)) (q (w 0x24ec5484b0d8306 0xbc406682ad0e62 0x190432286ab08ba 0x1ae424984ef1b6a) (w 0x60c42c817d02fe 0x206c4418d9710ca 0x375440b8e049037 0x206c4368c750e8e))))) (q (q (q (q (w 0xb144d6873e9037 0x21640be818102fe 0x174440d417d8306 0x206e40d85ab10e2) (w 0x14c2436c3f90aa5 0x206c6db48718a26 0x31d624885529037 0x5f26dbc9f9088d)) (q (w 0x20dc27e8d0d019a 0x21544418a5905fe 0x6040bf8a910e7e 0x206c434818310b2) (w 0x5fe33a888282fb 0x266c0be8b0d10c9 0x6064f3886482fb 0x198233ac435188d))) (q (q (w 0x121c0c048558b66 0x5f443f881b10d2 0x2d920c0c18310b2 0x365c4324883901a) (w 0x206e40d8869086a 0x1b7441b89f102fd 0x27943fb80cd01ae 0x21fc40d81810cc6)) (q (w 0x21940c1885902fa 0xcec2ac417d9b2e 0x6061f18e3682ff 0x2c4a0c1c4350dc1) (w 0x195c027433b890e 0x9061e98240809f 0x36f22acc6590ab9 0x12443f8455d8cae)))) (q (q (q (w 0x1fc62da8c168dc3 0x32c240dc5ad18dd 0x3445b48378b5e 0x17de2eb85f690b3) (w 0x32ba432c3c51a01 0x19045f448698b6e 0x22de1138a8490ff 0x27aa4cdc27515f1)) (q (w 0x3c07d49e59616 0x190c2d340f981f2 0x16c461040fb8b46 0x169e03b88588b47) (w 0x336a42cc4d1194d 0xf1465449e7878a 0x226c03f883293d7 0x226c03b88d0950b))) (q (q (w 0x2c2e05c8b7095f3 0xeba586c19513d1 0x2a4a589c4b9098a 0x3546224a938aae) (w 0x192c70a40d582fa 0x2dc635586af197e 0x2fa6078831b09fa 0x192c11f88bb08c1)) (q (w 0xc6c4f78cbf0d5e 0x54a60bc4fd01e2 0xa2c7084c219bf6 0xa2c7064c458382) (w 0x15a2637c1c1188f 0x311662287bd0c3a 0x7042d88c6f03d2 0x31be2d181950aae)))))) (q (q (q (q (q (w 0x16c40f48c450b45 0xaaa622c5570382 0x1ac0f54ca98336 0x5f43ae41c38386) (w 0x111c4fc82ac8ebb 0x1a9c35484b705e2 0x2f5c0b9815293f3 0x32c61ed86ae995f)) (q (w 0x336e49d89391aa5 0x3406155803d0ad9 0x354e083894f1249 0x1ac4366860d145d) (w 0xaac31b828f051a 0x365e0be85ed0aca 0x2972547ca8f0b29 0x24146674dbd84ae))) (q (q (w 0x3836218846a999f 0x142429b4e158a1a 0x17ac2b345098cbe 0x34be0798d2e9c47) (w 0x34bc230838308b9 0xebc25f84449c4f 0x38de0be86d10eba 0x26742688ae10889)) (q (w 0x180c1314ae1928a 0x21b6436854c9c73 0x18ba720c4f70d59 0x3632721c24b049e) (w 0x24b43f04d8d8c6a 0x19943fb87ed0dba 0x2e565ca86629c8b 0xca2724c3050d29)))) (q (q (q (w 0x11ea695c28b1a56 0xeda725c05300ae 0x6c007852301fa 0xf342f689d6801f) (w 0x39360be856d0ad2 0x2dbe32d837116dd 0x1ac2670c35719c1 0x1aca727c6830a2e)) (q (w 0x1db41b44e519b72 0x145c28c89d69ca7 0x301c4044e5582fa 0x24d61468934980f) (w 0x395e44585fb0d4d 0x14c272cc64f08c1 0x2dea72dc535078a 0x5f44004b7b82fa))) (q (q (w 0x302e0be8c0a9003 0x1b12360c17d0d81 0x5f453a46c582fa 0x1b460be86d094eb) (w 0x1b3256bc17d15ad 0x5f451746cd82fa 0x1cbe0be872e945f 0x1b2a575c17d15d5)) (q (w 0x5f436c46cb82fa 0x83e0be820e8db3 0x33b24ebc17d13ad 0x5f43a44ced82fa) (w 0x32f60be8cbc8e93 0x3272005c17d0015 0x5f453b4c9d82fa 0x5f60be82b094ef))))) (q (q (q (q (w 0xac636687190395 0x23aa72ec7270f35 0x331270fc8e91c3e 0x1b345174cc58b82) (w 0x326664c88169cbf 0x155c30285ad178d 0x1cc36086e29cc3 0x1b8e28c86b68d83)) (q (w 0x354a731c48d1ac9 0x643e64e6581b2 0x399e47d801d0026 0x2a3a734c6d1075d) (w 0x1fdc3f58747144a 0x32c61ec8cb09cd7 0xe8a736c1950555 0x4cc6e3803307a6))) (q (q (w 0x17242d04e6f869e 0x54a738c6510c8e 0x2b9a122c2450486 0x1e6426d4ae7830e) (w 0xfac3144e738dde 0x1fac4b3860b0d62 0x169273ac7f30faa 0x39de32d81d106fa)) (q (w 0x39e6288850d0ee5 0x39ee1ef83d50a95 0x1182704c2ff1c11 0x1c7c4084e7d81e6) (w 0x16d40e086b303d2 0x1aa273fc67d0c0a 0xaea740c5df0bca 0x17845364e8397da)))) (q (q (q (w 0x1d941b44a6d8bc6 0x7045484e858ee6 0x3a265bd86b29d0f 0x34a2745c67d1299) (w 0x28c2694c5e30bbe 0x172c2bf4e8d8c0a 0x366632c8d989d1f 0x2e42748c5f113ad)) (q (w 0x28946374b918b96 0x213a749c1e90e36 0x13456b4e9581ae 0x3a661b080fa9d2f) (w 0x213a729c6d11ca5 0x256a74dc9191c32 0x1fdc3f587471272 0x167c0dc83610cc6))) (q (q (w 0x178c70188ef0b42 0x37642be4e9d8bc2 0x178c2ef82170afe 0x3a7e25b85089bb3) (w 0xa12750c05f03a9 0x3a8e10e82170b92 0xb9a752c2f10581 0xcfa02ec06100ba)) (q (w 0x33fa020c0410176 0x375423740bb8a26 0xbc450c4cff8a26 0x87410b82849d4f) (w 0x24144dc857e9d53 0x178c2ef8221043a 0x3ab65e989149d57 0x178c2f08ea3009e))))))) (q (q (q (q (q (q (w 0x342a757c8fb04ca 0x342e3fb87eb0e8e 0xbc4758c2890575 0x7d40f88329058a) (w 0x1d6475482650372 0x11b20f8c7f70e8e 0x1fdc3a38eb398ba 0x23bc75ac7eb1272)) (q (w 0x168407d865b06c2 0x7c62f185e103e2 0xbfc48c8e41109d 0x179419482f10602) (w 0x22bc3ac82650bbe 0x3abc33181f10fee 0x125c33b41f19d46 0x171c2d081f51d47))) (q (q (w 0x17840f889150cae 0x7c67578ea90bc6 0xb020fac2650661 0x41c06682bd03f2) (w 0x2e8423041f985e2 0xbfc1808e9a9743 0x3a6e2ef85e505e2 0x41c74d80df11c1)) (q (w 0x3aa633187f70e02 0xcc2757c07f0755 0x1fdc3ac82651d52 0x1d640fa4ea98cc6) (w 0x24342d7865f0fee 0x1c040fc41f583e2 0x3aac2d7865f0fee 0x6720fcc1f1121a)))) (q (q (q (w 0x218c3fb4eb78052 0x16bc32f81f90512 0x3aac0fa81f1121a 0x15a20facea9115e) (w 0x24520fcc22d0462 0x23ba2d7c1f5092e 0x23ec13280bb091e 0xbcc17e872e9d53)) (q (w 0x24542d78ea89d73 0x71c72a45af83ea 0xb2c464846b05ee 0x1d1c4a2878f0652) (w 0x203c4088ae10eb2 0x2464745867d102e 0x10ac05d88fb0d72 0x19e433b865911de))) (q (q (w 0x243413288cb0baa 0x16b47464ea983e2 0x23ec35c89191d1b 0x3af64a188ae9d77) (w 0x34aa754cea9059a 0x3afe13288af1d36 0x2d7c47780bb1d75 0x3afc1668eab0cf2)) (q (w 0x24341328ea911c2 0x7d448a85af03e2 0x7040ca8e9283e3 0xc0415641f58b62) (w 0x2df61b28b7c8b5f 0x87410b81f10509 0x9942e88eac83e3 0x87410b81f1050a))))) (q (q (q (q (w 0x19fc25f869083e3 0x1d1c0e082ca842f 0x9945e942858fee 0x3aa632382ba9d27) (w 0x11e209cc0630271 0x6341534ead8a46 0x3afe24a88e09d77 0x3b062f185df0afd)) (q (w 0x1efe54d87bf1779 0x195c2d08a6d03a9 0x144c10a88ee94db 0x13c48686050d6e) (w 0x213a54dc5e10bc6 0x13bc27b88e11bc2 0x259c3638a9b11f6 0xbc4195874f0ea6))) (q (q (w 0x17942ef86a71d02 0x289c6374a9b9232 0x29b2513c1951b4e 0x29b62f1821d0bc2) (w 0xc044e1c9c312c1 0x2a6c16688af18df 0x70413d8b4c9537 0x2264536890d1bc3)) (q (w 0x19f43494a9b9536 0x1e3c4928ebe9d87 0x181428988751022 0x23ba75fc65911de) (w 0x12dc32c8aa90a26 0x3a04353867305e2 0x3b1654d85df0bca 0x3b1448c8ebf0ce5)))) (q (q (q (w 0x17842f1804f121a 0x23ea75fca9b0cf2 0x19e475f8ec5892e 0x21f435b4a9b9536) (w 0x3afe2898dd512b2 0x3b264868ec78c0a 0x23ec2f185e1009e 0x23ba765ca9b0d72)) (q (w 0x1f2a638cecb18e2 0xb3415788991d82 0x10d432a86b911f6 0x178c2f28ecb11de) (w 0xabe54d8c710cd6 0xa6c4f88e951489 0x19bc74d82890442 0x3b2c47784350caa))) (q (q (w 0x31c433585e30bca 0xa6e54d82af115e 0x24341668de11131 0x178435c88fb009e) (w 0x3af454d8c710bc6 0x1af414dc29b11c2 0x80a157ca9b0a5a 0x1d1c4b04c71831a)) (q (w 0x3a2c74dc8171d2b 0x16840dc8a909d7b 0x3b12765c5e30bc2 0x29ca157c677055e) (w 0x375467f89590b22 0x15a2539cebf0a26 0x3a3413d889918e2 0x7c42ab85e90b5a)))))) (q (q (q (q (q (w 0x19f44a6880f125a 0x22640d48ec098e3 0x3af40e08905115e 0x1d1c16581b918e2) (w 0x195c486894d102e 0xa6c48c867d055e 0x22640ef890c855f 0xa6c48c82cd14da)) (q (w 0x3af44864c71855e 0x20243a38ecb1d8b 0x31c445783011672 0x246433e82af0cd6) (w 0x39fa638ca9b0536 0x29b444c890d04f6 0xabc14d8919059a 0x31c44828ec1031a))) (q (q (w 0x7cc2d08ec494db 0x3b0453688af1bb2 0xabc3358c71120a 0x178454d829b1232) (w 0x634156429b8bc6 0x1f14409894c855f 0x174444c45e18cfa 0x17147644a6d8536)) (q (w 0x22ba54dc8ef0536 0x119448287cb03ea 0x172c536827b1536 0x7d614d85c5121a) (w 0x2a6e2f685eb13ad 0xcc43a78a250fe1 0x9ec35c8e8105e2 0x7d653681f511f6)))) (q (q (q (w 0x24340fa81df1231 0x241414d85c514da 0xf261e4833083eb 0x7d614d85cb03e9) (w 0x248c4aa895910f9 0x29ae5358b648537 0x2ce2536c195054d 0x26fc1944c71980e)) (q (w 0x6342c14dd99d16 0x3b0601f81b09cff 0xa9a762c51308dd 0x183c3584ec9851a) (w 0x12fc67a4ecb8a2a 0x64413881ee9d9b 0x17ac4f386309d9f 0x2d462458b5093cf))) (q (q (w 0x36361f48d8d08d1 0x177c2f2831b1c81 0x331632d8cc49da3 0x2264607c5bd181d) (w 0x105a44cc1f5122a 0x3b444574ed380e2 0x6fc56b484f909e 0x9ec3184ed195d6)) (q (w 0x19fc24d86909dab 0x14d425d8c189daf 0xbe43494ed98a62 0x10344eb4edb8d02) (w 0x259c6dc86b49dbb 0x7d448a86630fd6 0x3b8633e8b649dbf 0x7d448a85c91d39))))) (q (q (q (q (w 0x26e42c14e9d9132 0x9d419449b9920a 0x37c4f44ee3860a 0x15fc45788e1031a) (w 0x16dc4828eab1a52 0x1b9c57549058b56 0x36442746e780e6 0x12442a5484f81be)) (q (w 0x2464427810693d3 0x199c3fb870111f6 0x1ab2427c1f5122a 0x213c47084ef198e) (w 0x179433387f70eb2 0x24640fa89150bbe 0x9b44eb45e591f6 0x12c024895a909f))) (q (q (w 0xbc435f8e8091c3 0x1d640fa852d0656 0x7d448a86670fee 0x177c48285e51232) (w 0x22640fa89150bc6 0x23ee212854e8bcb 0x33d42f483451371 0x88410e849b1dae)) (q (w 0x3b7c44c85e30bbe 0x36e4570421d8bca 0xfbc4708ad70ee6 0x34c06e846d0216) (w 0x1d1c76f88cb0baa 0x1fac49c87f70e02 0x2514457821d0856 0x179433387ed133a)))) (q (q (q (w 0x1c0408381f5122a 0x245447786670fee 0xf14318421d83ea 0x3124183800a8443) (w 0x42c01188e10656 0x1d1c3ac88cb020e 0x1fac49c87f70e02 0x7d448a85e50cce)) (q (w 0x18a210ec8ef043a 0x25142f78691078a 0x17563f987d50fda 0xb441808ebb0401) (w 0xb2408581b900ce 0x1b7410e829d0516 0x199c3fb87470e02 0x24542f2889903e2))) (q (q (w 0x18146d541f183ea 0x87632d8e9c8403 0x259c10e8e8b1219 0x24542f286610fd6) (w 0x15320f8c1f103ea 0x24140f8421d8916 0x245444c85e30bbe 0x2e244a641f183ea)) (q (w 0x177e4a98d7c83eb 0x20022f1c42b15c1 0x2cd22f2c2ad031e 0x18cc2ca480181de) (w 0x22be3028b651133 0x2df2465c4cb1a29 0x31944eb48ef8392 0x24360db8204920b)))))))) (q (q (q (q (q (q (q (w 0x24563958191145d 0xda4025804d03d9 0xfcc1f5862e9233 0x26e602586c092b7) (w 0x1fda59ac3071769 0xd942364b7d986a 0x330c2224bb58da2 0xfc45324cc3868e)) (q (w 0x137267ac51908d2 0x2e5268ac7270f36 0x42a694c4bf0cfe 0x23840854d7d8096) (w 0x3a7603881ee9d03 0x1ac236804d03d5 0x3aae0dc85a483d7 0x1a4a75dc67b0d61))) (q (q (w 0xcd43ae4ed78d02 0xb2c0df8e529dbf 0x11b41f78747050a 0x3740698c3d1736) (w 0x1fdc3f589391c36 0x1d72142c42b0cca 0x9c3ae4c3d8796 0xfbc0138a828ebb)) (q (w 0x2494250846d0212 0x10ac22384490796 0x39442c882ca9dcb 0x3ba602682ca9dcf) (w 0x3bae2eb85dd15b5 0xeba776c2ff0559 0x145c28c867d0bc6 0xbf40cc82ac9ddf)))) (q (q (q (w 0x76e0ed8bbc9de3 0x309a779c2f71dad 0x6f44eb4ef584f6 0xa40f74ef786c6) (w 0x176c3ee40298046 0xfc43144ef98bba 0x183435b43f187d2 0x3bf604980649df7)) (q (w 0x13743cd87610699 0x9a4575434d8796 0x12fc3b9427384e6 0xbe4764476189a2) (w 0x111c61e84488f37 0x3b2631b8690987b 0x18c2157c2f1055d 0xf3c1104eff879a))) (q (q (w 0xec63142219a2a 0x126c110403b8b06 0x3bfc1d7422192b6 0xa7c3ee4c639832) (w 0x88e0f88222853f 0xc52369c1f10da5 0x7c457b431583e2 0x29e60f88a7895ef)) (q (w 0x4a189c1f10625 0x7c400c401383e2 0x760f8801c8033 0x33926acc1f11ab1) (w 0x7c44054ce583e2 0x4fe0f8813e9017 0x379a6f8c1f11be1 0x7c45734de783e2))))) (q (q (q (q (w 0x1a0414887dc83e3 0x3bfe00987d695cf 0x1e82780c2450bfd 0x37c40098f03803a) (w 0x1ec2782c41f0832 0x3c1e009801d0032 0xe82784c3d51115 0x8b40ce4f0b8b92)) (q (w 0x25142f48c830d2e 0x3c3e15286969e1b 0x3c326fbc28b1bed 0x25142f48c831e1e) (w 0x7400c8efe9907 0x6240c282be9dff 0x1f9e1a287e69e1b 0x19442f38ce70581))) (q (q (w 0x18aa673c5810b0a 0x743bc4f0f8faa 0x155c2b44f118026 0x3c561e68a829e27) (w 0x35e278bc04b08d9 0xa9a6bcc1a90b9e 0x170c71e4f198c6e 0x4c00c8f029e37)) (q (w 0xbcc17e8a2e9e07 0x3c7e06f88b29e3b 0x229a790c3071075 0x3c6434a4f2381be) (w 0x3c9606f88a89e33 0x1ab404380890bfd 0x173c2c24f2782a6 0x3cae2f4856e9e53)))) (q (q (q (w 0x2b42796c1a91e35 0x6a47934f2f82e6 0xc6c15e82c30c9a 0x3cc649c891c9e4f) (w 0x4c00e8019003d 0x3cd61ea83a49e67 0x15fa252c67f0949 0xd2456b4f378ca2)) (q (w 0x3cee54a84689e73 0x39a2788c0191e21 0x18243174f3d8692 0x2f4e1368bd29e7f) (w 0x684047864d1399 0xb0c0a982bd1e4e 0x1da41b4408f9242 0x93c02681cb0e32))) (q (q (w 0x11b472882cb0b22 0x1fac4b389390856 0x197c3fb87470a32 0x3743684285850a) (w 0x1834359471981a6 0x26742ab8cc2939b 0x13dc0474cc3925a 0x38f2793c1730636)) (q (w 0x1a0c5b24e3d8352 0xa161428b9a8d07 0x18aa5cdcbf90651 0xc643f54f418c1a) (w 0x17447514f438cbe 0x3d165bc85a09d47 0x211a7a3c0d910a1 0x125c4c44f4981b2)))))) (q (q (q (q (q (w 0x2bf657e862e9e97 0x2bb27a6c3cb1a29 0x80a576c67d060e 0x171c6bd4f4f8ba2) (w 0x1ac46ee88aa9af7 0x69458e4ddd96ca 0x3d4e4ba8b389ea3 0x21643b782911ca9)) (q (w 0x203c5de824b04ea 0x178474586051d1a 0x10ac2e4890f0aae 0x5b27aac67d050a) (w 0x2bb27abc25b04b2 0x3d6e4288f599e8e 0x31e28980c71249 0x99413f8a850411))) (q (q (w 0x3345774f5d83b2 0x395473884d1057a 0xc14301860d121e 0x28c474682f105ee) (w 0x10ac2f48f5d18e2 0xa1414d867d000a 0xaf47ab8af69ce3 0x40414b80b90182)) (q (w 0x142c7aa8e7100be 0x119444081730536 0x10ac7ad8005050a 0xa1406388fd050a) (w 0x3d5e272881c8203 0x3d761788f5d18e1 0x3d7412d825902dd 0x11227aec88115ee)))) (q (q (q (w 0x1dbc38c82931e72 0x2674215855706ca 0x7444ed88d09e73 0x1dcc2368f39121e) (w 0x1d1442c8eef152a 0x39c40dc82cb0e7e 0x14647aa8f5d1242 0x5cc14d850b0a2e)) (q (w 0xa1433e80050856 0x39c406388fc9ce3 0x10ac7ad8101050a 0x20345de4101850a) (w 0x10ac59784489ce3 0x21442158f589e73 0x3d66292881c9eab 0x14647adc3471a29))) (q (q (w 0x3346a98f390a2e 0x49c18d8173011e 0x3d7625b88fd1236 0x24ec6248e970595) (w 0xfbc1a486f70ee6 0x290c7328f39020e 0x214426984c11e8e 0x130600282851eba)) (q (w 0x2cc2732cf471661 0x5cc0478e97819a 0x130473284f70636 0xa1448d842b11fa) (w 0x144c6ea8924811f 0x33da047c08f0983 0x3d76178831b1e8e 0x1612047c101011d))))) (q (q (q (q (w 0x107c1cd83930c02 0x142c0b9854d0a9e 0x40634686bb0536 0xe4e47e81a9062e) (w 0x267437f8a951dc9 0xb1c7afc73f0e8a 0xb0c15d80cd0512 0x135442883931ec3)) (q (w 0x241c0d48005096e 0x280c15f4393850a 0x4045e181471012 0x6a47aa831705e2) (w 0x280c74b82c29407 0x241c0d4842b0726 0x23c063828511fa 0xe4e18d8f60818f))) (q (q (w 0x3a0a501c6051711 0xe4c7a38f5f1eba 0x246c48381a9000a 0x17ec1114393850a) (w 0x3d8626088fc9d07 0xe4a7b1cb1d0445 0x2952047c08f018e 0x2eac7b140c78b92)) (q (w 0x82c12883131b66 0xa041044393840e 0xebc47786d094ab 0x2b5c73c4db3923a) (w 0x3d963ac87da9ec7 0x16823ddc7bb0ad9 0xe4a7b3c6b30c06 0x3d021c9c1a91426)))) (q (q (q (w 0x18ec4314a1397f2 0xc643d948638f12 0x394a7b4c6051b4e 0xb2c2368f6b809a) (w 0x1ef43d987471272 0x2fec39f82c69edb 0x3cac2b484430c76 0x10ac06980dd1eda)) (q (w 0x1d841a387ba9edf 0x37438c8ad7075e 0x4143ca47bb81a6 0x3dc606c8f38820b) (w 0x1b4231fc6570c7d 0xd941d7893b1892 0x2cc424d85190dee 0x10ac6a981071652))) (q (q (w 0x89c3154f738692 0x9940c68978844f 0x3346a78f6e92f3 0x9fc36b4d4f8bd2) (w 0x5cc2a58425105e 0x2bb4577884b096e 0xa6c28585191a9e 0x2444480867d0bd2)) (q (w 0x1e4a6a7c0050856 0x3da27bac3650392 0x33727b4c67d0bd2 0x1a1634282911ac2) (w 0xb1c6b0c6370d65 0x1d1c7bcc9671eef 0x39343de87b31ef7 0x1a145ef85190a2e))))))) (q (q (q (q (q (q (w 0x2bdc1248f7d8856 0x6343028f6910a6 0x36478682bf057a 0x33da7b4c557019a) (w 0x3e067548f7f85e2 0x71c1658d051779 0x155c7c0818d1efa 0x3a8c3238f690c0a)) (q (w 0x2ed27b4cf4b0d72 0x1e3c6248ee501ba 0x1d1c380899d1dde 0x205c40788110536) (w 0x353c7b489091d16 0x3d2c24b86470d72 0x142158ea31702 0x1dc0634d4f811e))) (q (q (w 0xec41af892a818f 0x3ec12b8daf14ba 0x1dc0e88a3306ea 0xa540d082229ed3) (w 0x2bdc7bec2bd0586 0xafc39f8bec9f03 0x1eec38c818d1dde 0x146421585571eea)) (q (w 0x1eee0668bdf0a2e 0x1eec47b86bd1af5 0x1d1462447bb91fe 0x28ba5f6c6d119aa) (w 0x1cac3428cab04ea 0x155c2f086051d1a 0x35ec57788f709a2 0x19f43dd86bd0bd2)))) (q (q (q (w 0x23fc47a85190a2e 0x1421584c117be 0x283a3ddcd4f011e 0xd8c3994cab8d7a) (w 0x2cc2399c511081a 0x330c1d74d7b898e 0xb1c38c88f70e7e 0x145c14480471ed2)) (q (w 0x2f7c15e87cd0a32 0x3d2418d892113b6 0x14215844111ea 0x3e0e26080cd0ba2) (w 0x24844ed8f690f99 0x13449e4f698636 0x290c2698e850096 0x110447b8f69108e))) (q (q (w 0xf3c6d14f858ba2 0x3dcc7b84da3868e 0x3e142ab8da31a2a 0x2cc447a868d0856) (w 0x10ac5ef85190a2e 0x144c6a94f73800a 0x1eec7c18f731f0b 0x112a3ddc08f1a9e)) (q (w 0x16046a7c57f06a2 0x174475186431d52 0xe5c3694f738352 0x6a46bc8bad0da7) (w 0x38f27c1c5d10cee 0x1b4e2e8855b0da6 0x38f630481c70b29 0x3e0a748c5ef1d21))))) (q (q (q (q (w 0x3e0e0d482bf0c8e 0x7341648af71d61 0x1f3403b82070372 0x2bb442380e701da) (w 0x10ac47f886f1ebe 0x174426080cd000a 0x3e0c7b981a90abe 0x3d2a576c7bb011e)) (q (w 0x3347bf4eb18d72 0x1f3414b88c70576 0x3ac42608f4b8352 0x2bb41c9807700fa) (w 0x23e04785d10f76 0x2bb627284f50039 0x2d0a4ffc9ff0889 0x11144ff8a0b0c66))) (q (q (w 0x3d941974b438bd2 0x20847bfc27f0c62 0x23527c1c40b084a 0x3dc45a1883d096e) (w 0x19c3c548d58856 0x23541a283ab0742 0x174421585e91f06 0x1e2e14288b1092e)) (q (w 0x3bbc3c787191dc9 0x203c4088701133a 0x22ac7ba8e8b102e 0x142c3c588a91726) (w 0x1421584970536 0x23c45982851162 0x22cc2638b4291ab 0x23c21588d5114e)))) (q (q (q (w 0x1be43c68e809ddf 0x1c4456b8c830e7e 0x37477783471cf2 0x10ac4c88d7b01a6) (w 0x229c263800503b2 0x1c4604788b311aa 0x31944708db31d09 0x28943d2810b08da)) (q (w 0x26743a387011272 0x320e21587890efe 0x1d1c4558f7514ed 0x319453c87af0ab6) (w 0x11141a28a830782 0x374288899b1906 0x36a44c888a901a6 0x229c26387111af6))) (q (q (w 0x10ac45985d111aa 0x23c14288b1000a 0xa1404788b11d62 0x235626088a68e23) (w 0x12ca047c08f0e22 0xd245008449004a 0x13441d7871917da 0x12ce2158f750aae)) (q (w 0x17cc4b38ae71d11 0x11144ff877f0bea 0x2fb2388c67d0aae 0xd1c1a483af0e32) (w 0x145c28c84b30e22 0x1c462158f7517be 0x392412785f31ca9 0xb2c35986911916)))))) (q (q (q (q (q (w 0x282c3a38967100e 0x93e33e87890efe 0x102c2128f7f1065 0x17a435d81730a9e) (w 0x17ce142868d1eaa 0xb043268f011c81 0x3db40c68cba93ff 0x33406980dd13fe)) (q (w 0x2b9e1e084b70856 0x2b9c22488631b45 0x3dc44288d1502e6 0x246c47e89070856) (w 0x1345554863850a 0x34545218cd517da 0xd1c1a48443075e 0xf3c1e28bb09557))) (q (q (w 0x218c68a86051986 0x246c7ae8aab1ee2 0x1421584b70be6 0x2f7c28b85190a16) (w 0xb34142890711fa 0x3b8c0ce45f3811e 0x3dbc1d787590e2a 0x111c6aa83471012)) (q (w 0x93c2f48b43159e 0x1464215867d0e22 0x3a12127cbdf0a2e 0x11b431d804d1c46) (w 0x24e43dc82cb058e 0x1e243bf87850e8e 0x27fa388c42b088a 0x45c46881a7011a)))) (q (q (q (w 0x1c640a9814f008e 0x23627b8173019a 0x1c0449c88e10211 0x2fb43c4877f0e8a) (w 0xebc046844719aa 0x241c21583470692 0x1dfc3028f7a8e2b 0x1c5422287110f12)) (q (w 0x3994127891b1eba 0x2f7c28c85170be6 0x241c0ec80050856 0xa1404782cd11fa) (w 0x3742fa8a76849f 0x267449684490ace 0x11b43ca878d0e8e 0x10ac7ba84b306c6))) (q (q (w 0x2b3a259c557097e 0x1ff43a385f392a2 0x17d64928df30f2a 0x3cda127c4c1049d) (w 0xc5c0b982c1048a 0x173c122cf550202 0xb3447e81a9019a 0x3a12388c4b7050a)) (q (w 0x12fc26885191d16 0x297407d890e8e2b 0x23442a781c700ba 0x84411281730e5e) (w 0x4041d780e701da 0x1428c82450d76 0x134425b8f550d1a 0x173c0dc850b097e))))) (q (q (q (q (w 0x3d7c16582c70522 0x6a42af80050e22 0x40614282cd11fa 0xbc416080cd1aa5) (w 0x1d6416382890656 0x91649287950e8e 0x1a42080c1010535 0x20242a7c4451e2a)) (q (w 0x3a9419547118f12 0x1d643a382c70512 0x11141a28ce690c7 0x218c3c4880914ef) (w 0x3a5c431c5cf0352 0x218a080c1010856 0x131c2158d7b019a 0xa0449941018202))) (q (q (w 0x5cc0e6820502a6 0x88c1ac88d115f2 0xa5414b8b1d0b02 0xc6c27b82c10ca2) (w 0x22040ec80cd1e8e 0x3ce20e6c5cf0352 0x49c28c8d150796 0x9b419748638936)) (q (w 0xc0c3ab872f1267 0xfbc1d786ff05ea 0x290c269810719ee 0x73424d886310a2) (w 0x134e142891b11fa 0x11b43018e99121d 0x24e44b386b3129a 0xb1c3bf81b90c6e)))) (q (q (q (w 0x10ac7af84470596 0x73412284d30abe 0x173c47e891b0352 0x93c08084c1050a) (w 0x23e0478005059a 0x23c453850b0f15 0x328c02482b08203 0x1d1c197810b0596)) (q (w 0x37cc3ca874f0dee 0x110c2598101124a 0x76400280d301ba 0x1d5c49989d6848b) (w 0x1bfc1f782f7060a 0x41c5948d5319ee 0x1426884bf048a 0x17d2122c08f1152))) (q (q (w 0x23c45482450202 0x190420f888a8203 0x174424b86710a92 0x22cc35c8bdf0a16) (w 0x23c45888a70202 0x2f7a122c4b7050a 0x2b4427b84971ba2 0x2cc414288b10d72)) (q (w 0x10ac08088b3048a 0x2ae2080c08f114e 0x1094410827f00d2 0x1d840b98ad70a96) (w 0x135441e84b70a32 0x142c06e80d3092e 0x1344b3871480d3 0x41c59482cb0dee))))))))) (q (q (q (q (q (q (q (q (w 0x229c14d80691ebe 0x1a614288b10abe 0x142c2f38f830a91 0x19c43208bdf0d4e) (w 0x22cc35c84b7092e 0x1408085cd00d2 0xa1404788b1114e 0x1342c88e5280d3)) (q (w 0x24e44b3846d0d66 0x1ff43bf854e848b 0x1c443a382cb048a 0x146421580d301ba) (w 0x2cc433e8bdf0a2e 0x13dc6e242458856 0x93c5688b30849f 0x142c12288b30d72))) (q (q (w 0x14215849717be 0x22c4080855f114e 0x13040348285011e 0x23e27a8f5680d3) (w 0x40627184f31dfd 0x3bc40cd8b9b02f9 0x203c3c486dd055a 0x9162248a2d0ea2)) (q (w 0xdfa158c26d1e81 0x110e1d383ab07ee 0x3ea259ce711299 0xa7c3bf44d38c06) (w 0x266214fc4491402 0x1a22a7c51906c6 0x187456d45f59286 0x1d4440486b30652)))) (q (q (q (w 0x1cc44fb86dd12ce 0x258238ac2a90e23 0xd642c2478b9ebe 0x2072431c5cf0356) (w 0x25641544999883e 0x2b9e37c81089557 0x3daa58ec6430b01 0x11b449282c907de)) (q (w 0x251409a4b438856 0x24dc5f787309763 0x182c4eb4bed8602 0x134425f89d69907) (w 0x35562e6867699cf 0x14da6c0c3451b01 0x9fc1e44db3882a 0x6140c382028793))) (q (q (w 0xd941b18e689b8b 0x20364068d729c93 0x18ba732c36109a5 0xb42244e71882a) (w 0x27dc4ce82ab187a 0x3a2613f832e987b 0x243a74bc0990161 0x3d6c22344d389a6)) (q (w 0x27dc4ce8e090892 0x3c061a38f3c9ddf 0x1124223802d0699 0x27dc4ce8e090556) (w 0xa2c21582c70e7e 0x10544d48e88869b 0x3c5637c81069353 0xa7c1224eef9dde))))) (q (q (q (q (w 0xa3c780863b0c6e 0x1e3478b8108848b 0x3d34223429f8df2 0x2cbe5978f018892) (w 0x2eea78bc0df1aa5 0x145c7774f378c1a 0x3bbe145842b0a32 0x3ce60e483651659)) (q (w 0xd326b7c27f1add 0x37c7c2434d8a2e 0x1c0e56b87029e7b 0x2c167048b051a75) (w 0x3bbc1a64e098516 0x9fc57e8acc869b 0x191c0654acd882a 0x3860708b1c95fb))) (q (q (w 0x111a54bca9708d5 0xdb42d249fb93f6 0x6e41b08b2c9ddf 0xb9a7a6c5a10b3e) (w 0x101e3098403080e 0x97c1308a6316d1 0x3d56203861904ba 0x12dc40a8ebb0d55)) (q (w 0x262e492898b152a 0x273a75dc63b1401 0x1cfc7af89f7032a 0x24924e7c0df12c2) (w 0x6e45b44105820a 0x17145a74f5786c2 0x1b743dc87e09eb7 0x1f827aec7890f0a)))) (q (q (q (w 0x24b440a84491b2e 0x1bc03586dd133a 0x4143ca878d152a 0x41606f842b08d6) (w 0x302a6cbc603009d 0x1f742f68bbd051a 0x155c3bf8f5d144a 0xab450a87e08fbb)) (q (w 0x2d3e2e58b4e942b 0x2c027b5c41b0749 0x8ec0d84b0197ae 0x38c6db8ca897af) (w 0xfc61f88e849b6f 0x38c1a48ebb1b6d 0xd640d785809b6f 0x3db602f85a49d77))) (q (q (w 0x23d26b6c5bd1ad9 0x16f44434f6f8b6e 0x3e0e2de88949eff 0x3e1e1ac81ab1e35) (w 0x1d0c39087c51889 0x259c4574c45832a 0x31543f048af944a 0x27dc4ce892d088e)) (q (w 0x315601f81b48fc3 0x22440e841b1765 0x53c0a9811b022e 0x198c5cb89249767) (w 0x389671288ac972f 0x2a2a7c4c5b31201 0x37c67d4a8b86a2 0x31166228e869f17)))))) (q (q (q (q (q (w 0x3c4a339c2cf0ce5 0x1cdc2f387b90b62 0x27e60ca82ad13f2 0x6c2588c9bf1621) (w 0x13ac3564f13801a 0x6e47324f8d8d0e 0x179636e85e49ccb 0x1e027c7c5b91eb9)) (q (w 0x111a3c0c77f1272 0x33ea7c8c42b1f1e 0x3aaa7c9c42b0a26 0x1aa43248a9d0b8a) (w 0x1c8c32b8f910bce 0xd8421584470f12 0x23d42898f8a9d57 0x111c3c08eab1f17))) (q (q (w 0xbc461c47818856 0x37c22387810f12 0xa3c3ee47818856 0x36dc4fd86050c6e) (w 0x23e447b85b5032a 0x111c7c988f5117a 0x12dc3c080df0856 0x1f762158f8a8f03)) (q (w 0x19ca755c2f11481 0xfc2339c6570b8a 0x7ac5438c2716ca 0x1e343e8880f1bca) (w 0x16e43f08f5d0e3a 0x144c26284b904f6 0x18aa1f8c1950856 0x18143f08de58fa2)))) (q (q (q (w 0xfc447b827b0b72 0x1aac2f3867b1f22 0xfc6755842b0d5e 0x1aac2f3867b168d) (w 0x1b7c5414b478d5e 0x28b449c81ef005a 0x1f443e780670e46 0xf5431580ab0fb6)) (q (w 0x1a9c44585e707c6 0x20b413d88c11206 0x144c2da8605159a 0x205c1b285e487c7) (w 0xf8c33d86b114d6 0x25c7c984c50972 0x2d1c17883150492 0x1814566882d02e2))) (q (q (w 0x240413d85130b6a 0x240c43988c111ea 0x1e04215867307e2 0x1b7477643e381be) (w 0x111c7c98789108e 0xbfc52045e58856 0x212426487dc8d63 0x12dc1f846df91ea)) (q (w 0x19cc36f81950bca 0x3d6a1f1c0df07c6 0x5cc2a943f18cae 0x242c46289ce8bcb) (w 0x1f842f38de48ce7 0x392236fc5b90d5e 0xa3c40d8e4f1942 0x1c2c51289670f72))))) (q (q (q (q (w 0xab433d87310e6e 0xd1c36f82f113f2 0x181450083350692 0x9ec0ca842b0aae) (w 0x13dc33986df8b72 0x2e2c28f8cce8ce7 0x125c0b9824f1abe 0x19ce1f183f10ce6)) (q (w 0x2ffc17f8c0b1095 0x175c2f68a9d055a 0xa3439186dd0f72 0x1e243c28f5d051e) (w 0x65422389fb1b6e 0x1ac442547818b72 0x10ac3c084b70dbe 0x9ec17f8b548dbf))) (q (q (w 0x19cc1f886df1092 0x2e1c6d343e387c6 0xf8e06f83e28ce7 0x21b436fc51f1e21) (w 0x13dc0b9824f1716 0x10646f54781892e 0x1e04704883a8fbb 0xf8e1f18f3d1122)) (q (w 0x27ec4ce829f0489 0x145c28c842b088e 0x1f444968cba848b 0x145c12282211a2a) (w 0x22f4082868d0a32 0x16e40ca827b11f2 0x6ec3668f1c820b 0x3cf408288f48443)))) (q (q (q (w 0x211a082c6b9024e 0x41479e88f50d62 0x2a72082c3e30d72 0x320a122c1bb188e) (w 0x37c082429f8c1a 0x4142608890820b 0x3a0a082c3e30d72 0x181478743e38d12)) (q (w 0xb3c5c846b18b6a 0x10ac17f8b2e8f03 0x23e445e87e18d1a 0x3c5c5aa85170a32) (w 0x4147c2827b0f02 0x27e43c0889093f3 0x35ca082c1051f0a 0x37c08249f994de))) (q (q (w 0x27ee1e385f6820b 0x23e445e87e116a9 0x2f7c28c851704f6 0x37c35c8f851122) (w 0x9ec05d4105820a 0x262e178898a8fc3 0x255e2a68b8b12ad 0x221c13d898b16a9)) (q (w 0x205c31d8e109317 0x3d02500c6b7178e 0x1abc72a87d50bce 0x41c25b8da30dfa) (w 0xbc418182f51662 0x155c2da827b0856 0x22b43c088a916aa 0xfc4455827b113e))))))) (q (q (q (q (q (q (w 0x125c127883d110e 0x1e06453898b0a16 0x255e6af810112ad 0x262e443827b1775) (w 0x262c285824f15a1 0x125c1f88a1b0f02 0x1e0608284c1114e 0x4143c086b911a9)) (q (w 0x1aac1f186ae820b 0x3c2435343e3862a 0x23561368f1c8f03 0x13fc210808907c9) (w 0x273a4c5c5f906a2 0x22c444d88cf1226 0x2c4452249cf820a 0xa2c4d582a89483))) (q (q (w 0x2b362458b6e953b 0x2a4a588c6591cc5 0x16f477a4a938b62 0xce619c8a74965f) (w 0x394a53ac5b30fdd 0xcdc3ae4b47866e 0x2dbe7588f728ebb 0x3df25c3cf0d1f01)) (q (w 0xcd45414b919a2e 0x2f1e19b8e849507 0x3a42070c5cf01c1 0x175c54d4bff8bae) (w 0x302e19b8e489537 0x19ca3dfc5b10f7d 0xcdc77b46738b5a 0x320e1f58d8c988f)))) (q (q (q (w 0x318a5d9c1711765 0x32847264335866a 0x328619c8e3698c7 0x276a5a1cddf1685) (w 0x8fc45d4d158636 0x1ab432984610af6 0xb0c27e82bd0c9a 0x19e26afc31b01e2)) (q (w 0x191422d83db1ace 0x190427786a70926 0x305a5b3c6b916ce 0x12c3ae4be997d2) (w 0x2dbe1668b6e8ebb 0xfc219acc270669 0x9ec36b4c178d72 0x359e1788b54984f))) (q (q (w 0x2f1a6c6c3610741 0x1bdc28b893b1dd2 0x41c6a983ef068e 0x3d52521ca431ee2) (w 0x2f145b48d2100be 0x156c2e2865706da 0x2da402f81689aa7 0x4741de83750126)) (q (w 0x399c34384eb0236 0x21bc4c581711aa6 0x18145004d53982e 0x368e49d8f789403) (w 0x225430281070dee 0x309c2608891182e 0x27ee4fd862e9b6f 0x1dd26efc5ad0be9))))) (q (q (q (q (w 0xd343a385dd0bb6 0x10ac1458f1712c2 0x2aba1a6c4c1000a 0x41c59486f70b1a) (w 0x22b460b80691156 0x1a34260834d114e 0x3da4423434d9b6e 0x23d42d688f71486)) (q (w 0xa7447c80690882 0x1f47a547758982 0x3ac43ba839300ee 0xd3426082cd0ba2) (w 0x147c7ac434d9b6e 0x290e32486ac8eeb 0x2d1a34dc0670d35 0x226a557c60b0c0a))) (q (q (w 0x368a594c34d184e 0x41c36b86f70c3e 0xd344898b290bea 0x279c0df8bc6869b) (w 0x1f54165846d0fe2 0x1d5449d8939144a 0x16e4215874f0ea2 0x279e5ef85170a32)) (q (w 0x2ca620f84190025 0x309e23681bf168d 0x1bda682cd050b2d 0x29041954da39476) (w 0x302c28b846a9483 0x1cfc3a28cc3152a 0x7042d887930596 0xdd40e98b689987)))) (q (q (q (w 0x23d44f3832e9b6f 0x279e448827b11f2 0x7a4194822d033d 0x24ec38987210e9e) (w 0x3dd416586cd0e86 0x67e47b81c10b6a 0x354a389ce47058d 0x67c2e5855b1d76)) (q (w 0x279c2af8c1b1056 0x34c5ef827b0a16 0x13047a4889101ba 0x1194082829d000a) (w 0xe9a0cfc34d0856 0x226a4f3c3590b96 0x67c47e8d538fc2 0x20e606c8838833f))) (q (q (w 0x2cde20a8b371d11 0x13dc18d8caf197d 0x36441d4caf8d72 0x2124661884a9bcb) (w 0x37406c80d3109a 0x32bc6f28c170856 0x4140cf834d019a 0xbb43208b4e995f)) (q (w 0x29bc16542ed8d72 0x305c6f0884a9987 0xd341768de501b2 0x4166578105033e) (w 0x30840a98b011c81 0x3340b9831b09ee 0x3d1c4e7819f069a 0x2072176c34d020a)))))) (q (q (q (q (q (w 0x20cc4c58bb304aa 0x23441118df11836 0x53c08d81170232 0x13dc13d888102e6) (w 0x32340d681af0636 0xd340668f470636 0x4140cf889b05da 0x22644a64105939e)) (q (w 0x3a0212ac1c1033f 0xbb649d89390d8e 0x2d1a4e7c74f0ea6 0x37423682cb009a) (w 0x352a580cc490856 0x3c8a1c2c611070a 0x255a5d9c34d0982 0x37c568849702e6))) (q (q (w 0x255e5d986b9069a 0x23dc18d8dfd1ed1 0x33422084c11e92 0x17444ab82cd069a) (w 0x130447a4bb3820a 0xd6403b833c9837 0x231e6bc88c70726 0x1eec2ee8a7311f1)) (q (w 0x2ecc4638c1b0b5a 0xd3406682cd1e1a 0x1eee08289570ba2 0x1eea463c0d91095) (w 0x4144ab82cd1d62 0xd3406f88b08f77 0x9b439749578f76 0xc4c5c84a7384ea)))) (q (q (q (w 0x32be3dd8f609767 0x27fc1b681f30b49 0xf043208649103a 0x16b41d78e41121e) (w 0x734483808d1842 0x14642fa85ab119e 0x53c08d8bdf0a2e 0x244c06684f702e6)) (q (w 0x255c7a38caf0636 0x2363dd834d020a 0x4141a680cd1e4d 0x3d1c0468957195e) (w 0x2242046c7bb069a 0x197416941058b7a 0x342c73286b6839b 0x259c49c8513150e))) (q (q (w 0x16f444b434d8fd6 0x138c28f854c8f77 0x27fe20c8a2092af 0x2c02510ce950fed) (w 0x2e5c7728c218a32 0x26743fb87010e8e 0x198c3f589390fda 0x16cc3dd855f000a)) (q (w 0x2343ddc2851ada 0x1d1c6108b96995f 0x198c3f589390fee 0xc4c5bb82229843) (w 0x342e2db8f8896ef 0x2326a5c519168d 0xfbc5804d799c52 0x1d1c49c8b9708da))))) (q (q (q (q (w 0x35e433187f70fd6 0xa1468585870856 0x16dc4394b01811a 0x37ae2db8284972f) (w 0x38a26fec5b31155 0x234610c5871842 0x1d1c6248c3c9c13 0xa2c6fb87ed0fee)) (q (w 0x37f406f842b0cc6 0x2c042af82851c12 0x2d0a61ec08d000a 0x34c06e831b1632) (w 0x1d1c0d485b3118e 0x198c3f589390fee 0x2c0461e8d79019a 0x2347048285195e))) (q (q (w 0x27dc4968a14918f 0x37041554a15832a 0x3cdc517428f851e 0x2c6617982fd1603) (w 0x5f2498c931020d 0x5f677882ad0336 0x236258cc8d51631 0x1ae46da4c3d982e)) (q (w 0x35e6343888a995f 0x3c426fbc41d0a95 0x27c2704c4e709f2 0x41a708c0e90872) (w 0xfc2314e37923e 0x32d665a810c9c83 0x235619588d5065d 0x391e2ad85c114cd)))) (q (q (q (w 0x2640b783f90161 0x6de11f81b69c93 0x393627384f91039 0x2432729c2530445) (w 0x12dc608490d8422 0x4341328d489cc7 0x6ac4ef4d498662 0x13dc4214e818ab6)) (q (w 0x3d1443f4e8389de 0x3c740be487f8c92 0xbd41818a2e82fb 0x3a46013856c9d0b) (w 0x3ad2755c6cd11a9 0x394433186031d32 0x2b0e49d8ac312ce 0x3b1466d8e651369))) (q (q (w 0x2b960748ae4936b 0x144c49c89671369 0x33ce3a38cf2936b 0x3a6608389b50ded) (w 0x195c2e38caf114e 0x38a44a088b11146 0x17142ce4ec5918e 0x2ad2776c6571dcb)) (q (w 0x229a778c6570b8a 0xb3c5b3827b0176 0x231c4518e291162 0x3b167628941110e) (w 0x1fac4b389270699 0x19ec7b3434d8a26 0x38b2493c6410c92 0x9fc50c4e2d8922)))))))) (q (q (q (q (q (q (q (w 0x6400e833c9deb 0x3bde1ae835b077e 0x34406d806b1d55 0x38b42d386e09d57) (w 0x3c26214846a8b4f 0x1bb605086ed0f5d 0x13f434384371605 0x22042d388fc9e1b)) (q (w 0x231c471885109fa 0x1d1c54a88171c0a 0x22066dd89610e8a 0x3aac0f381bf0441) (w 0x34ac390874f054a 0x258413d87431276 0x22046dd89131136 0x36c06b8005019a))) (q (q (w 0x187c33341e781a2 0x8861a68ebf0176 0x88445384ef0b4d 0x231c45180cd0b92) (w 0x303c443422190b6 0x79c4588221069b 0x2a7a0f3cec505a2 0x26cc45042218a26)) (q (w 0xcfa168c6b90926 0xd3c21c8437077e 0x11741b6837506ae 0x171424a83a90756) (w 0x2e9c0c383408b4f 0xe1c32784390b4a 0x169c22e8463006e 0xde32b85c5092a)))) (q (q (q (w 0x195c2d3c2cf1dc9 0x3d341fd8e669103 0x118c214864f069e 0x3c3424a803713e2) (w 0x2a5440b8a390a16 0x171c4b087450e8e 0x13f41458657019a 0x195c2d380d7108e)) (q (w 0x3b1406681e705a2 0x3afc56080ba8b4f 0x29bc51c49b38a26 0x144c4b08dd51473) (w 0x79a2d3c5a714df 0x29bc2d388c7187a 0x26d43d189b28b4f 0x228c16888a70b8a))) (q (q (w 0x3b140f380cd118e 0x47400e41e78b4e 0x139c27c8efe85a3 0x26ce28b8e0c8b4f) (w 0x207a54fc43308d5 0x2aa695c27b04fe 0xfec00c4e0d8126 0x26ac53643d187a2)) (q (w 0x29b621b845a9357 0x24e45554eab89ce 0x41c37c86f713ee 0x3b9603f82089557) (w 0x39240b3852b02dd 0x33470d452b812e 0x39ae73586649c93 0x62c1df84370ca9))))) (q (q (q (q (w 0x1cc47364f0f8312 0x2aae06b8aaa9e2f 0x2cb416486391a09 0x262624a8988965b) (w 0x1e4e3c9863d1659 0xab2596c64b08b5 0x3b04230403d807a 0x7043c94d058b06)) (q (w 0x74c1bd85a89d83 0x3c24230437b8c26 0x124420c85489e13 0x3cde05c80f49e4f) (w 0x3cf6248841f0a91 0x32ba7a5c64b18c1 0x257c3964f4d8c82 0x3d2a396c49309de))) (q (q (w 0x13bc6cf86ab0aea 0x257e1df83408aeb 0x13bc35585751e99 0x31a444545758926) (w 0x13bc32086451e9b 0xe547a54f558926 0x13bc5c585531116 0x3d2e2668536872b)) (q (w 0x2702133c267065d 0x1ad27acc2f11ada 0x14c425b86ab0cf6 0xb027adc7f5134a) (w 0x144c7ad4f5d8df6 0x3d6e33387eb12ce 0x22527accf591ada 0x21e45b280cd1d8a)))) (q (q (q (w 0x12dc355864b0cf6 0x1fd44b389a50a62 0x144c14e86630fd6 0x2cb659686aa9d8b) (w 0x22ba7b0c37b0031 0x345c42d48af8382 0x3d9e0e08e6a9a2f 0x3c42466c2f11199)) (q (w 0x19043438d8706f6 0x215c3558b7116ee 0x3b144438e630ab6 0x391c11f8a8b0a26) (w 0x3e0c1aa855b0afa 0x303c7ad85ab0b66 0xe9a466cf59119a 0x18147b34b7186de))) (q (q (w 0x9ec0828a1c96ef 0x3d2a466c8cd1122 0x197435f4e63881e 0x3d662968ec5919a) (w 0x307a26fce5d09bd 0x1bc56f4c1f80de 0x181c1b1897e9eb7 0x1ac5da8b469ecf)) (q (w 0x11b4083810b019e 0x1c0460f87eb1272 0x106c7884f698fee 0x12f42984f718842) (w 0x3a141954f738a1a 0x14c425e8c189eeb 0x18147274f798a6a 0xcac4998e849efb)))))) (q (q (q (q (q (w 0x12456b49338e56 0x217620d885c9f03 0x24ca7c4c64f1515 0x3443684f8b9cc6) (w 0x12f465e4f9181b6 0x14c472d846f07d2 0x10447a544bd8a6a 0x1b9403984bd1cf2)) (q (w 0x8c0678ad70d8a 0x104620d8e9680e7 0x2fa225ecf731f15 0x259c70246e58d7e) (w 0x396e33387eb1272 0x164a74bc5cf0725 0x2a233c63908ce 0x8c02580730866))) (q (q (w 0x42c083846b08de 0x66c74840739802 0xd145044adf95be 0x179c41b8567031a) (w 0x299a41bc5570d5a 0x9c2b74a098b9e 0x36ec4554027804a 0x300672d81e70b66)) (q (w 0x255437b85d900e5 0x144c4da8ebf18f2 0x764463868d1a16 0xa7472d85ab1eb2) (w 0x41c540853080e7 0x144c6f986f70f46 0x6a41aa8a090c9e 0x1ce6008f5900e6)))) (q (q (q (w 0x28224aac0130681 0x79a540c1850316 0x2e82600ce470352 0x323441b818d0c96) (w 0x224a41bc5570cba 0x33746234ba19036 0x8c61188330988f 0xf5c1e38c830bee)) (q (w 0x259c3ea8e4f14ea 0x1fac3f987591272 0x181413d86670fee 0x396e06a8e8487af) (w 0x1c943be8a1f082d 0x3a46315862f0bd6 0x152c4ff834f0dbd 0x34ac21281750742))) (q (q (w 0x18141b08e4f1d22 0x174c4498f671742 0x13bc44b88890cba 0x289403988910922) (w 0x1fcc3ea87eb12ce 0x221a36fc5b30cce 0xae42c186ad055e 0xabe066864f0c96)) (q (w 0x3c44695817513fd 0xabc2f385f914ea 0xd546ce8e2d1d56 0x1fcc36e87d50dbe) (w 0x13bc24886670fee 0xabe2d980731122 0x7ba15cc6fb106d 0x1c94117877d1da6))))) (q (q (q (q (w 0x18bc1e38c830bee 0x24e43fb872314ea 0x181472787f30faa 0x1b7e33387eb12ce) (w 0xe9c20c8df106fd 0xd140338eab0756 0x12440ca8a9303de 0x17b42f58c4686ff)) (q (w 0x29d440d8bbd1c9e 0x20de597827b1436 0x2e861d580570741 0x1c043ac8bf10571) (w 0x199c3f6892d0fee 0x13bc232837f106e 0x1fb449687f70e46 0x1f543f58967144a))) (q (q (w 0x19742e986670fe6 0xabc13d8ec50b66 0xae446083d68573 0xae615785b30d1a) (w 0x2cbc13d8c5f0dbd 0x1fac3f98a250faa 0xabc15c855f0cce 0xabe039868d0b66)) (q (w 0x2f2432982d313c9 0x22ac37d849109de 0x1fdc3a3870112c2 0x23dc7c1865d0cc2) (w 0x3942157c073055e 0x35c70d42b992ce 0xf5e13a8a7486ff 0x1fdc3a38ee71d69)))) (q (q (q (w 0x11ba2e9c7eb12ce 0x3547ba46df86ca 0x5dc6fc40d5820e 0x27961b28b62906f) (w 0x174e68585d30ccd 0x2822597c0cd1c59 0x199a5b1cd9d0c9e 0x3c472c4a219442)) (q (w 0x38f406a884709fa 0x23bc1aa8a090aaa 0x1c043ac88f9117a 0x1fac51289390fee) (w 0x288445381a90cce 0x386a510c5b300e6 0x174c51084ef165e 0x27ec15845d3855e))) (q (q (w 0xeaa4fdc20d04da 0x16cc2e94a219be2 0x10dc1a780188ba7 0x124437089f11422) (w 0x12444ff86fb13e3 0x21dc1bf884b02e6 0x1c0403988f709de 0xdfe2e9865f0fee)) (q (w 0x10a42368d4b08d5 0x33c3708bc9008e 0x41c08580cd0046 0x27fc4f84b2f8922) (w 0x2cbc42580f102e6 0x24e41bf88ab0922 0x197c3fb87eb0e02 0x174c47b84ef10ee))))))) (q (q (q (q (q (w 0x147c783437f80e6 0x2cbe685837e93e3 0x6ac3d880771441 0x36745b18eab0872) (w 0x16ac597849106aa 0x174c47b84ef06fe 0x3a72157c073055e 0x7e43a4437f84fa)) (q (w 0x28860f382ae8ba7 0x42c5e988e101a9 0x1d1c3ac88f9117a 0x1fac49c87f70e02) (w 0x211a597c0730cc2 0x19745108b2f0dca 0x1b960398f6f00e6 0x13bc50a80cd1141))) (q (q (w 0x19142e48a52942b 0x30141604a538c9e 0x3d841894b2f8d5a 0x10dc1a78b2f0dc2) (w 0x191432586530c9e 0x12442778bc91422 0x215c6128b2e96c7 0x2d8c3258653069e)) (q (w 0x12442778bc91422 0x1fdc3ac87010df6 0x1b9451082af0cce 0x61c7778f0e96c7) (w 0x193c529834f0dc2 0x2f2450886450c96 0x1bec529c4910b92 0x2d8c33387f70e02)))) (q (q (q (w 0x294a5b1c6e5055e 0x1b945b18d6d13fa 0xdd47b546e5855e 0x10dc1a08ba71cce) (w 0x21e2529c6450872 0xdfc4158a530df6 0x199c3fb87010e46 0x233444881050d3e)) (q (w 0x30040c6818500e6 0x17041aa857d1516 0x391c51081af0ab6 0xe82039c6e5055e) (w 0x3ac1a08df106ea 0x12446ad8d9d1d56 0x28840d7807309de 0x6142be8c010bf6))) (q (q (w 0x156c72383550b82 0x2cba039c2af0dca 0x192c3298e1907b6 0x19bc082cc6708c6) (w 0x13f40788d5f0636 0x233665885fe855f 0x28861b885c90b49 0x2ee24f9c9f30cc1)) (q (w 0x26844014a5381e6 0x2cbe2e2859e9343 0x29f6267830b14f9 0x2d8e1488bff0d25) (w 0x2b6a5dcc1bb1da1 0xa2c38a4bc98bce 0x13842a547158cfa 0x14946fb4bf18a3e))))) (q (q (q (q (w 0x6342aa857e9803 0x1c843e281e90b2a 0x17a42dc862a980b 0x12ce0e384b2984b) (w 0x16842cf806303a9 0x317e2dc856e988f 0xe2c3c08ebb11a1 0x36743c04c679c56)) (q (w 0xc7a641c4e30d0e 0x190c3558e5718ce 0x4840918b1f08f6 0x1a1c1da8ded02aa) (w 0x138c2a4854d02e6 0x238c21b8c8298cf 0x231c63388f09a97 0x319e27185491a96))) (q (q (w 0xcbc316cf650c59 0x20a4475860504fe 0xfc43c08b4f0cb2 0x138c35385e70816) (w 0x18b41964d4b8d0e 0x237413f8605065b 0x2d3c3228c83104e 0x352c04683f10f02)) (q (w 0x1aac35382f10bce 0x1524205868718ce 0x236271854d02ea 0x209c13f8ea70d55) (w 0x138c34388c700e6 0x6140d783bc8c5b 0xe041c58b1f163a 0x20a21c5ce2b08f6)))) (q (w 0x1e041c58c679dea 0x15240ba808d0c5a 0xc7c0aa812105e2 0x90c2a681730246) (w 0x1a1c27186ab0d4e 0x243 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,60479649857616),(5,207993875794555023565875363844),(7,1040455223477985427),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,13134568226422339477509),(20,10920940892388331790341),(23,8560320693277451485382),(24,7674638256168252850309),(27,9187519001181854236820),(29,71335072983970160288530573),(30,1607818055877165076),(32,7342691439533838475398),(39,9187550532977523703905),(46,999908530361467015),(52,6235476935654773530676),(57,139102516093015),(60,8560068465856640852101),(70,77380587521269540861968504),(71,9150598491985956544632),(91,15384953880132746117139),(93,6510272560),(99,1040432680335081607),(100,491570),(106,96724396223269458797633542),(112,74659618942875494830776489),(124,116560313417877),(125,1071984270166769830),(128,9335065932723052249140),(130,5132014196880676782278542582063252),(142,9224371956933029240979),(144,77380587521269540861968539),(146,8302034753247350726816),(152,85837127758382136922685460),(153,972894631594926228),(154,1711436585126035509),(156,9076770979996205637767),(159,1121523316177952936),(160,62870636581021727692275848),(189,9076798002144061571207),(190,8194856082979735404881305390972934),(191,218259904036963),(192,16913375373),(193,1121518367436087446),(206,10773132750418941878276),(207,14094924821460815765542),(209,1013428677710069965),(216,810742502202318980),(217,1026915284316102788),(218,1026919682362613892),(219,1067478468093321348),(225,10920940922624901677063),(229,10847144907794660253702),(230,12416516217),(234,95668787273862),(235,126455515504774),(237,886398317425758372751909134373),(239,68726389776425),(240,9076798003793396162695),(241,1261034836450385940),(242,140754200223928),(243,139103724535895),(245,846840451219166216171825692679),(248,1040433780048076967),(250,14094924821460815765574),(252,13134550210374361653293),(256,8389599335),(263,1806001728584532012),(266,140754200363223),(267,1711436585126027349),(270,9445746397716005183648),(272,226505905635415),(273,102266259734690),(275,13577299093589848334373),(280,175929175703597),(288,9445872495206566863053),(290,55528894357545),(295,9445872500154973225117),(298,14094924821460815765545),(307,21475221545),(313,1783483730447704105),(316,335889),(322,66527433515093),(327,29139474219027),(333,8389378135),(335,33551602609415338357899308),(343,77682819084262887344480413),(344,202317388120111),(348,27716952174),(360,75566055071188231870718099),(365,671102870770851908),(371,999894785526513806),(373,9076770979996205965462),(374,231474914320391),(375,9224227824150620029085),(393,1139514621721690274),(394,1139514621251829917),(396,27716960366),(406,495455338007855152),(409,80273342496835),(410,1010270297069634516180458315824),(412,32039670540121858879045636),(413,125908847091925),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1459212463857246212),(422,98967321780276),(425,972890232742617221),(431,1026937276964839556),(435,1468220762757849094),(436,1468229558850871302),(445,9076838540037728886919),(447,1333122667058069521),(450,56631157473327),(457,76473118411300978417803400),(458,633901773269415008816898678944),(471,15053020595190753755202),(473,923326993851793540),(475,69823657410009289765077124),(476,932334193106534532),(478,986377388634980484),(479,119860593524899),(484,32986691149832),(488,1076480171736342663),(491,1657391190574424109),(496,66800826099900788803485832),(497,77380587539282836839481501),(504,140754200355041),(506,47834460635189),(515,1076487318427402390),(520,932341890627543176),(545,70126184012817578937352326),(549,138554371571901),(553,1914090322020401200),(563,108202919607636519708975187),(573,999917878962077846),(576,123709488226454),(578,1013430876867567764),(592,1531276106215890964),(594,126035128804232467466305562),(600,1153058410315161816),(601,4501501007125659033647),(606,871606505633623524487230668829),(608,6510272597),(617,74961960997161203802169446),(623,2515281262251981731506388558430236),(641,1153058409375654104),(642,1135030266232471708),(644,544992736026787920),(661,4543789646985258791548578461524104),(669,9335178524913900683425),(679,4058752127208774099023),(684,1121520016703504534),(686,9224493560170953719986),(688,68725987065948),(698,77380587629359780612186300),(717,1878034033519509524),(718,1121531562716471480),(721,1612349146651205673),(723,9335047913926496256052),(727,1387177408263913492),(745,484582695679543978212116655887160262901788),(746,13909408048608015351885),(751,8121024606),(752,24093106279),(753,15385147574503235821645),(754,9445746396616225063069),(761,1711538291092529244),(762,761166618121920597),(763,307042076661112988414421516332),(767,130307430383788),(768,138554371571884),(778,16040902862),(779,16040902830),(780,16040706222),(786,1585326998728441905),(790,77380587521267886560583767),(799,1121523315305283753),(825,4058770141607484588068),(826,120960709206164),(833,210013633888347),(834,60479716868155),(845,1044953874764980233),(846,8389451824),(856,1914089222172966953),(864,19948751844240868136501252),(865,101716705206406),(866,1769950938648330244),(867,3449113),(868,23690330206),(869,1751958533056086060),(870,1823994134176776196),(871,2629652),(872,1842008532686258180),(873,76171514154727767931265193),(874,15385147558008749203476),(875,393236),(876,1769972931565568044),(877,47834460635174),(878,3547445),(879,1540287703718486023),(880,9335065928322052685958),(881,210014103593039),(882,1139536064345481303),(883,2150079032935904588249800676261892),(884,12416516149),(885,3481873),(886,13023761630398553096200),(887,14352044320389790793794),(888,3252501),(890,3350805),(893,2293909),(895,3514649),(896,3547417),(897,1274554979637575684),(899,3318043),(900,3416349),(901,36875853429412795251048468),(902,136903627808903),(904,1391681012521992245),(905,409648),(906,68723503702036),(907,3252519),(908,1842018981268070406),(911,3449129),(912,3481897),(913,3547433),(914,14499618272979467206722),(915,14794766178158820032578),(916,2293897),(917,14942340130748496445506),(918,77380587629359780612186260),(919,1842030525603495980),(921,56631359103055),(922,68725651447861),(925,115154169283443240294711316),(926,4706086072895540253909463344054357),(928,3449143),(931,3547447),(932,307041168527758110209454997532),(933,3350845),(934,80273342496875),(940,3547457),(941,3187015),(942,3689691127350883926025),(943,3252549),(944,119688268305299409180672066),(945,1837514832556367876),(946,3252551),(948,3318087),(949,3318109),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1117016417612955768),(955,1121518367436087431),(956,756685010740740136),(961,6641584539998488272936),(963,68725986992181),(965,32040223960462316295069716),(967,3449175),(969,468430991934406694),(971,1026900988382969956),(973,1387177408666705956),(974,954843394345042004),(975,12950091770787864870978),(976,1134987379439861884),(979,544992736026804316),(981,2891897),(982,963850593599782998),(984,1035908187637710950),(986,126034501659974905484714052),(987,3449189),(988,3481957),(989,92367097618517),(991,33249260523574189116170278),(993,3449191),(994,3481959),(997,1026920227353051177),(998,1008886589873487968),(1001,1022435323047624836),(1002,3481969),(1003,810728206269186100),(1006,1153045214430691535),(1007,657604719426961424),(1008,6510272553),(1009,140754200355032),(1010,1031448572636463213),(1011,940903649198728926824843747388),(1012,66527433293872),(1015,1657384043480408112),(1016,196819494412329),(1020,138548934582325),(1021,15385147558008279416877),(1023,53332153073734),(1024,8449599696438547423365),(1029,1121523315976626344),(1030,24092926046),(1037,196819494412358),(1038,1117012568181407864),(1041,25234841721),(1042,10957852425724613115940),(1048,15436906723),(1051,8302034753247350333585),(1052,89620667342869),(1056,68726255165481),(1063,262470492037476332793191866412),(1066,25233924199),(1068,15385147564608570695757),(1070,8560329700476303057032),(1071,11843372695856515293204),(1073,129757741392005),(1074,37783433336941040001228877),(1076,563016480653590596),(1078,9445746396616225054880),(1080,193520556802135),(1082,1720443784515035223),(1084,1031445275242807444),(1086,3137586),(1087,115461677146735155564888230),(1088,1121523315103924392),(1089,197370525311070),(1093,9445872513899271258316),(1100,13208422760010325221414),(1104,77380587534781988810170516),(1111,1860043827621642281),(1115,114861087508177387602190381),(1117,130307430326444),(1119,4464580473187864035348),(1121,828761848245551251),(1123,16979255381),(1124,208915598884909),(1125,1585335794821341201),(1126,77380587575316033448673452),(1128,1116972980930379896),(1130,222122824515637),(1136,1540401502701559815),(1143,13209409045030117236743),(1149,9445746397716004733073),(1154,58488181990141857073435361137167548460),(1158,4706083583113257596556229586518148),(1162,17614319690372888063741565640026431525),(1164,807226369962101599172454383657),(1166,12618036870511105556559),(1167,2892057),(1168,6936804533563372576901),(1169,25636610142),(1170,188022797295701),(1171,1720513061935964326),(1172,37783433363963737478234150),(1173,8523332619641111781512),(1174,3416421),(1175,33249445004552116728627268),(1176,51682885550100),(1177,96717976684280812919078941),(1178,1387155418501308469),(1179,169330495422517),(1180,3383639),(1181,3383607),(1182,311304),(1183,409620),(1184,434196),(1185,696373),(1186,3416445),(1187,4612172460519632535612),(1188,4612235516962065334364),(1189,50583374045204),(1190,25636585575),(1191,2810137),(1192,2539643),(1193,3383390),(1194,65894242622850079749456006),(1195,9445872500154771898528),(1196,188022797295667),(1197,1657381843852976176),(1198,1130524467246309524),(1199,65894242622850078675615876),(1200,2539573),(1201,105015374364819),(1202,1531292598621872157),(1203,3383679),(1204,3137917),(1205,6936791021115222950025),(1206,6936791011218812985484),(1207,153937332379656),(1208,972894631594459269),(1209,972894631594729605),(1210,3121521),(1211,37783433363966486458892368),(1212,8560118005444689322021),(1213,9187586561773535666345),(1214,1153060609405583580),(1215,13208364209916567396422),(1216,977380083239649332),(1217,29319845686868234897358860),(1218,25703686248),(1219,8389599326),(1220,1153058408100200617),(1221,1139536613564719249),(1222,616564265379197312453949431965),(1223,175925887311889),(1224,436900847076171858),(1225,549499634189058140),(1226,3547285),(1227,3121461),(1228,9150598490336890830968),(1229,8389361709),(1230,3416405),(1231,1544801748974714930),(1232,3121273),(1233,9076843046387410722982),(1234,3514721),(1235,2892097),(1236,6510329873),(1237,3726512548007385628713),(1238,1878030185027371028),(1239,1040450275608510614),(1240,3449173),(1241,22951977047),(1242,1860114204955779159),(1243,990910679573217485),(1244,21460868448531279285133316),(1245,122060287959175),(1246,1153058408301502633),(1247,3137857),(1248,8121024572),(1249,491573),(1250,21542354982),(1251,3355836454),(1252,1112492474403037332),(1253,990910679573176468),(1254,25636585519),(1255,21542658055),(1256,1724939137671037008),(1257,3023207),(1258,1044953874766020741),(1259,262470492037476332793191841836),(1260,3088533),(1261,846777897163399315),(1262,959370087072440467),(1263,8560320698775009263749),(1264,1121531561642492073),(1265,968383332164452484),(1266,15237506058024617959431),(1267,9187509991782569017477),(1268,8302034753247149424800),(1269,114861087508177387602452557),(1270,139102651064525),(1271,9445872513898734067869),(1272,8486515706431924699238),(1273,25569468520),(1274,1044953874564694152),(1275,3416373),(1276,20871700574),(1277,7464233776522854902899843342549039),(1278,1220729),(1279,1013430876934627488),(1280,57181517627430),(1281,1612356293543911494),(1282,1108004270019068039),(1283,3137584),(1284,1031448573777354916),(1285,3514709),(1286,8228220748206714683528),(1287,9445854497302006636713),(1288,9335065929974743072916),(1289,14094969864054427680815),(1290,567633528452004672756675823772762540253225),(1291,3449209),(1292,8120664112),(1293,126455917699124),(1294,8121024560),(1295,8121024529),(1296,9076838540038265708710),(1297,544983389372448788),(1298,3383655),(1299,486445391383273513),(1300,25636380763),(1301,9335052421375286984858),(1302,15384967400829514850324),(1303,1819512527466643500),(1304,563010433540988976),(1305,1040432680804884615),(1306,9445872513899069612189),(1307,21542944871),(1308,188037359976535),(1309,27716370470),(1310,4612235510911798231069),(1311,270245117452124180),(1312,51681073471508),(1313,1139540463332327612),(1314,32988906012692),(1315,4026966036),(1316,3557007380),(1317,434205),(1318,972894631258988692),(1319,21475328041),(1320,9076816019291618558130),(1321,8449568153646822473861),(1322,70124486727690471911596168),(1323,3121463),(1324,4026941478),(1325,3121473),(1326,16040730798),(1327,468400752277372936),(1328,2629670),(1329,67707742001203571661652110),(1330,210015110414430),(1331,1044961022799683748),(1332,3137879),(1333,4501469476429635403846),(1334,990912329042010308),(1335,6510272565),(1336,25703104550),(1337,224857241894961),(1338,1657391190574424112),(1339,517285694615733382684052593837633083973714),(1340,9298203974172413624516),(1341,76171071437359852419358856),(1342,4612235510914549719069),(1343,3984965147611575386129),(1344,125908376952995),(1345,32040223973969267557703684),(1346,1116968032187777040),(1347,1540284404713799750),(1348,139102919516317),(1349,1139538264443338957),(1350,9335160511064610136211),(1351,13209264933140643504166),(1352,20804182054),(1353,13134545706772720951337),(1354,3514711),(1355,423386199231971366),(1356,188022327394355),(1357,32946955232168386186657838),(1358,32988905996308),(1359,188022797295635),(1360,188572754493532),(1361,208915598770268),(1362,5132058759699407531524040141357188),(1363,1387199404939059250),(1364,53332622934076),(1365,423386197755600925),(1366,8389042196),(1367,499938592508919812),(1368,4612235510914550038581),(1369,1153058409375523029),(1370,1153058410315186389),(1371,2621481),(1372,393224),(1373,68727664902204),(1374,563017030878797872),(1375,4026925064),(1376,1585328098240086065),(1377,1860114204955975767),(1378,1711436586065240109),(1379,14095024016102748274748),(1380,1108005919353659542),(1381,7859141737249454235781),(1382,127008694296791),(1383,1711436586065633372),(1384,98966516178965),(1385,1715922041267961924),(1386,25233924137),(1387,1787965337157812228),(1388,8389361724),(1389,1711436586065690677),(1390,20804755494),(1391,107604728590813167058591749),(1392,15385147574503101579341),(1393,1531305793096949828),(1394,8117526762517664342163),(1395,27917451272),(1396,1711498158918287452),(1397,1783483730447679532),(1398,1013431426018943123),(1399,37783433354950489835978772),(1400,15200680126069894455316),(1401,4612172457770383466516),(1402,940942028867007175288410374204),(1403,851279847053607069),(1404,9150242661430939549736),(1405,15385147558010427047996),(1406,9113637413006729183379),(1407,3984965147614998298672),(1408,14905446644798758191148),(1409,9224371956933029675165),(1410,46732801359901),(1411,102770058244436240212721684),(1412,7674638254518985392264),(1413,9076770979995400183955),(1414,544991083806138388),(1415,1026919679208005684),(1416,1139547610023649464),(1417,123314344747336099095494722),(1418,27716730918),(1419,70126110225840185393381574),(1420,1819512529882685493),(1421,2302000),(1422,1112516666678870180),(1423,9076798003793396162710),(1424,2302073),(1425,11438089342065709998306),(1426,2433032),(1427,47834259308564),(1428,123709689569413),(1429,1585320401457291293),(1430,77380587498748243787415740),(1431,9187586565073077551302),(1432,50583239802900),(1433,3375152),(1434,1711436586065502237),(1435,6510313489),(1436,1711436586065633340),(1437,8117553784115428565140),(1438,999887088206897294),(1439,9076798001593970114695),(1440,175929175973948),(1441,846844682385747892728970231812),(1442,1724939137671036976),(1443,3763487110841554223108),(1444,4501491999925799870505),(1445,210015110307927),(1446,393254),(1447,1153058410315161825),(1448,1013430876867526816),(1449,1044961022799618212),(1450,4026925076),(1451,972895731307806868),(1452,175930249445405),(1453,13134568226422339821604),(1454,1135032458745421929),(1455,1121523864994226360),(1456,13208364209916567248966),(1457,7707625171273014369665196663136302),(1458,210014909030494),(1459,1139547610023633080),(1460,1121523316177813670),(1461,3121509),(1462,74357239914028594649227462),(1463,1121522216397611177),(1464,8560262141533351903367),(1465,1121531562515169464),(1466,1121531562515243192),(1467,66527433646121),(1468,16040648878),(1469,33551491928950896100589612),(1470,3088404),(1471,136904701567160),(1472,136904701649080),(1473,33249445004553216239992870),(1474,563006585048530982),(1475,6789217066326523355284),(1476,13208422760010325221446),(1477,9445872500154570481824),(1478,9445746394417134698656),(1479,77379554476576516559077533),(1480,6936804533563708219540),(1481,1121523316177961144),(1482,563017031751532604),(1483,125355265302633),(1484,544992735825420370),(1485,1720550987703746607),(1486,972891882009985093),(1487,68727597760606),(1488,1044953874766004359),(1489,126458065182804),(1490,1035945576267300947),(1491,9076843046387410083975),(1492,4612172464367923232816),(1493,1022420481855627428),(1494,1022418282630906004),(1495,8781690634858913120422),(1496,1878069771338743861),(1497,76471347307691621823561876),(1498,1012738319093439253098075930628),(1499,1135011021691650204),(1500,262463237744544753136515039236),(1501,7382745136),(1502,13208364209916567396390),(1503,8560329700476370092167),(1504,66497856797758229383905413),(1505,208915598639164),(1506,1071978770998018193),(1507,32040297760945562395926534),(1508,1711498158918287413),(1509,8560262141533553721480),(1510,1117019159479001129),(1511,25636610158),(1512,3088432),(1513,991279),(1514,1135033560404377661),(1515,851279296895164548),(1516,1026937271394050132),(1517,98966516506685),(1518,13134969048988400787554),(1519,6308946005),(1520,15680218908594258329636),(1521,11400574283493642354724),(1522,11400641839687277518884),(1523,7563957791726800871560),(1524,1153060607123431581),(1525,25636356155),(1526,8389304373),(1527,3383349),(1528,8302021240249244057760),(1529,1062977070777917636),(1530,37782843027617681242554409),(1531,70126147096801536703266948),(1532,210014908588079),(1533,126035128867289459990429732),(1534,50583239688212),(1535,37782953658532082238308398),(1536,8302025743848468381841),(1537,53332622516241),(1538,70620024499213510832576313907560652838),(1539,25568968752),(1540,77380587620352029118365877),(1541,262474421489161483201370275844),(1542,3547177),(1543,991273),(1544,66526963810396),(1545,10921224649951651635236),(1546,76472122102460217629556876),(1547,139104932913377),(1548,15053020599039849799746),(1549,1026943867054383189),(1550,13577299091390624038989),(1551,153934379589637),(1552,127001713893461),(1553,16644513833),(1554,13577366648683569217577),(1555,6936836650514047696515625818144772),(1556,8744801644812892143752),(1557,3023129),(1558,968371786755506323),(1559,175930249388061),(1560,118209647976595),(1561,3547144),(1562,3547156),(1563,67076719624284),(1564,29058629673),(1565,815249400095285269),(1566,9335174024612069245012),(1567,6913040425),(1568,6510305365),(1569,7674638256169058181253),(1570,56631627259945),(1571,74357719601440902301991080),(1572,2539539),(1573,1531305792627163204),(1574,136354743525417),(1575,1531277205727518788),(1576,990910129817165981),(1577,193520556793941),(1578,1026919682362613909),(1579,8117540287063797440669),(1580,130307430523052),(1581,53332622876701),(1582,2539603),(1583,13134568224770857705508),(1584,9335065929974743187652),(1585,59152755433121046056936128967443071012),(1586,193520556744781),(1587,963849493215363132),(1588,1139529467276443853),(1589,8117540287063797440645),(1590,1117015317564457080),(1591,1024053),(1592,563017030409093168),(1593,968383331761438748),(1594,9445746396616023736480),(1595,1261128856440053970),(1596,2891870),(1597,9334867750697129189524),(1598,1585335794821406800),(1599,208924121587772),(1600,208915598712892),(1602,136354743656489),(1603,208915598762076),(1604,25233924197),(1605,208915598639163),(1606,9150431836806961201300),(1607,32644834516286960214335529),(1608,1117010915222388856),(1609,8302007727800557535380),(1610,18790817799),(1611,8818588621107260407944),(1612,3137596),(1613,127008492937429),(1614,3099395315889445421062),(1615,1108007568553975958),(1616,462804790350093481308189430282135533568004),(1617,20804149295),(1618,1711543788650594349),(1619,126035128849273411609469005),(1620,11363649242107861958661),(1621,76171514222283412079026345),(1622,153937332477957),(1623,9335174032859749687509),(1624,1153060606586691772),(1625,108211847831768195333365839),(1626,66527432966152),(1627,8121024520),(1628,13134568226422474448964),(1629,13134550210374026240036),(1630,20605184100368234123130393486312914948),(1631,77380587498732848476881044),(1632,7969952822025031950483),(1633,3137574),(1634,130857387729111),(1635,2621629),(1636,1720568579890094159),(1637,846776247694688277),(1638,108312969494662),(1639,1026940575633997924),(1640,10920940921525859852293),(1641,127008023158934),(1642,3514388),(1643,10367538570177045381128),(1644,3837138962656104972296),(1645,227055460081702),(1646,25636487227),(1647,21475860533),(1648,7969952820925654245509),(1649,8412683654554367066212),(1650,8043748802220791185540),(1651,2535563671855448907461402672087084),(1652,2891784),(1653,21475860539),(1654,1819512527466668073),(1655,981902380337037398),(1656,8188051516),(1657,20871856222),(1658,14094852772111974023247),(1659,491540),(1660,1139540462862303419),(1661,3579091739247865643028),(1662,74961370777932934717407352),(1663,6510272582),(1664,257522057164172478927826354196),(1665,8560329700476840444040),(1666,39216871107069651019518920144064970920),(1667,14942340134597927993410),(1668,14610298741271156064322),(1669,126459139006569),(1670,1121517267924459668),(1671,71637415128356456358346950),(1672,114907086069852),(1673,1585335794821480533),(1674,1139511872942481555),(1675,103366442377268),(1676,13209309965838315200559),(1677,436900846270316552),(1678,126035128849273411945013316),(1679,959366236432547868),(1680,74357498236005667501834374),(1681,15385071003414905503812),(1682,8389402653),(1683,4624854909797813294788254985568404),(1684,563016479982395452),(1685,11275468849),(1686,1007676),(1687,7859209291242790887558),(1688,1661881595122647120),(1689,118211795656837),(1690,1044953874564259973),(1691,1711436585126035547),(1692,1108004270019068111),(1693,18791178293),(1694,8560262142083242008711),(1695,8560262141533486194824),(1696,70126110225840184721735812),(1697,770089),(1698,9076770979996205891625),(1699,1468220762757849127),(1700,792366258510066849786397949972),(1702,8560118005450527875111),(1703,76170886956420411942215844),(1704,8412683654553561759844),(1705,1116985074618474583),(1706,9187586560124268249257),(1707,28253823080),(1708,4564077015301645584507787325751447),(1710,9445746397715736682656),(1712,25636487219),(1713,4612172464368661545008),(1714,9335174032859279851704),(1715,12683968532),(1716,28723593326),(1717,23019339886),(1718,125355600846953),(1719,1657384043480358929),(1720,486445940870971409),(1721,25636429918),(1722,118761685311583),(1723,553996086789505111),(1724,9445872501804106473676),(1725,563003285440184340),(1726,18791063559),(1727,1121526065091354820),(1728,1121523316177084485),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1732,8560320698774741164228),(1733,1121527164602982497),(1734,1044953874766004295),(1735,8560329700476840444100),(1736,9187523510828929777860),(1737,4501491999926404235344),(1738,981901280825409620),(1739,9187523510829667180641),(1740,136904567349432),(1741,1031445275444158674),(1742,1031448024491663570),(1743,9445872506202488479932),(1744,24093081710),(1745,18858000422),(1746,176477455401030),(1747,1603340847884836900),(1748,68725987041367),(1749,8389599342),(1750,66526292648006),(1751,16040706225),(1752,23958855784),(1753,193520556802065),(1754,9445854497302006997205),(1755,1121523316177625223),(1756,1007737),(1757,991285),(1758,16040730801),(1759,169328817643540),(1760,2531348),(1761,32988906012701),(1762,1044936280432255139),(1763,990910679573217413),(1764,1153060607593439420),(1765,68725181480989),(1766,8389304349),(1767,7268863942938726662278),(1768,9445746396616224645215),(1769,1531277205324726301),(1770,23019135063),(1771,118761685901447),(1772,68726389440560),(1773,563010433071169628),(1774,945861454095721041457677320244),(1775,6235476935105957257301),(1776,843817),(1777,29058834461),(1778,756690505009790997),(1779,76473265944715673285705885),(1780,125908511531156),(1781,66527232188501),(1782,1139534415481462938),(1783,990910679572783237),(1784,123709689569415),(1785,27716730967),(1786,8302034753247350751377),(1789,15906668685),(1790,1035926878462746676),(1791,4564057206446336809721012212007047),(1792,1130525566757953671),(1793,1071984270166999255),(1794,210029672931415),(1795,1031443076219551892),(1796,9335047913926496157736),(1797,8523368657784919343254),(1798,7674566190327542120583),(1799,1044961021927252132),(1800,1139529467276009619),(1801,24092491814),(1802,188022998655063),(1803,8560329700476840345736),(1805,8121024532),(1806,1121517267790217364),(1807,70125593703468927250366550),(1808,1062977070777933988),(1809,13134550210374361784388),(1810,15385395272484083482706),(1811,66498779337645340180627590),(1812,991252),(1813,15101255815),(1814,1031448024491663508),(1815,1013430876733325460),(1816,188031454339154),(1817,990910679572709523),(1818,153934379515921),(1819,2891796),(1820,7010555477762455486575),(1821,1031443076219043987),(1822,1612345848116297775),(1823,950360688592978068),(1824,8117540287062857785477),(1825,1657381842846081063),(1826,36573991008492343938850836),(1827,127008962683044),(1828,10000212072),(1829,999917878961578119),(1830,9335169515514951745656),(1831,210014103625815),(1832,25636577390),(1833,860289795288826018),(1834,262472003526792244406432153644),(1836,1022438075987951764),(1837,32038969464750270773895174),(1838,12876304794493026664514),(1839,262463237744553761983627837444),(1840,56631627595814),(1841,193520556679197),(1842,1044962114592628775),(1843,1008926177124515936),(1844,262470492037476332790507159556),(1845,544996035031523366),(1846,11363649242107862130708),(1847,7969952822025636069509),(1848,13577299091390355341329),(1849,2150173130585465956269840052797468),(1850,1697924136976580687),(1851,8560329705974398263431),(1852,119687567288493311217205314),(1853,8744770122914773704864),(1854,8117526774614708363397),(1855,1062975421309026341),(1856,8560329707623531487365),(1857,1139534415614607388),(1858,1819512527667970077),(1859,170431214952489),(1860,2621457),(1861,25636610151),(1862,68726389776432),(1863,1121526064957112484),(1865,1450105),(1866,3547189),(1867,9335083926778918805640),(1868,1044962113653235732),(1869,3137589),(1871,995362045082476624),(1872,95668787273879),(1873,1121531562246471849),(1874,815249400095998013),(1876,1112492474403037348),(1877,1139531116745236676),(1878,9076811512942943682758),(1879,8560262142083107987601),(1880,1139547610023395497),(1881,188037292810310),(1882,25300754502),(1883,10773132750418941878293),(1884,1842030525804879918),(1885,1044961022799421573),(1886,8389451829),(1887,7382769751),(1888,468430991934406697),(1889,208915598770236),(1891,6913007703),(1892,1711436585126035507),(1893,1720442134777831503),(1894,1531292598890307652),(1895,10920940921525658525704),(1898,1657384043480219689),(1899,1711436585125773371),(1900,123323420671528301392281666),(1901,1711436585125765173),(1902,2150175605558518084890695901233196),(1903,3689691126247949647876),(1904,210015110357086),(1905,21475860525),(1906,8560118009301034123409),(1908,20804329479),(1909,208915598762037),(1910,136904701550776),(1912,140754200355029),(1913,208915598770235),(1915,1031444175731146949),(1916,227056332455986),(1917,25636356143),(1918,7305658333200229924999),(1919,981897982156111924),(1920,462804624196584106184806590227570263031828),(1921,1135026966690889852),(1922,1135030815786934396),(1923,1035947774888738918),(1924,103371275103817709342408791),(1925,8523368653935823323305),(1926,1139532766214004893),(1927,9224480039474923405475),(1928,981897982156013608),(1929,810742502202318983),(1930,3407892),(1931,15200572009439448866836),(1932,114859316620739711664037924),(1933,1040457421158686884),(1934,1819512527668027438),(1935,1135006070466060309),(1936,756690507694317608),(1937,1008905279020638229),(1938,1026919677798555669),(1939,9445746397716005167311),(1940,1062975419295539364),(1941,13134644787616005259300),(1942,1040457421158785193),(1943,1013408883010084885),(1944,15237474528977861886031),(1945,981897982155915292),(1946,8744801638765108428936),(1947,810733704968315012),(1948,463918595878305799),(1949,1932095923027591238),(1950,9445746397716005167309),(1951,13577272069241694453807),(1952,1657384043479957551),(1953,67078330368104),(1954,74357498236005667568992422),(1955,1116978477548609557),(1956,1008892084881104917),(1958,633901773896604304574244364498),(1959,9187307307807158878372),(1960,9335097462319832473769),(1961,1661896990164557884),(1962,77380587629369676418261205),(1963,1121523316176773159),(1965,153935184994309),(1966,1261111261904912548),(1967,93997893635188841955999764),(1969,2150175607069896720337864199553028),(1970,3023169),(1971,13208337187768913027151),(1972,1012748896604042550547489038365),(1974,74357498236005667501695111),(1975,1026943868463816800),(1976,981899629007347752),(1979,25638125678),(1980,123323420585954960468361245),(1981,29061521518),(1982,210013633863767),(1983,810740300024455220),(1984,14647012053542475210756),(1985,1035920281392980070),(1986,53332153114644),(1987,127008962322565),(1988,1139538264443216077),(1989,871606505633623526136498110493),(1990,1139540462795194525),(1991,12581165902558564524052),(1992,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc40908ded18cd 0x23431686870d56 0x236271854d02ea 0xc92090c17511f5) (w 0x62c32a412384be 0x231c45241558312 0x231c3ce431f9146 0xdac23c438b80e6)) (q (w 0x1a9e5f18e6c8c5b 0x18b6290848b0c59 0x35723c0c9d50681 0x219a5f1c48b0a42) (w 0x3652633c86b118e 0x11e2641ccef118e 0x352e2c08b1d0c9e 0x1ada6adc51d0119))) (q (q (w 0x3ca26aec5150c16 0x8c0834d5f86aa 0xd943c940238216 0xbdc72a47938392) (w 0x8c3684d95860a 0x1d4c49d86c71892 0x27c29a4ded8e9e 0x37cc37b87a30216)) (q (w 0x8c7c0810a813f 0x1d1c3808c490596 0x14441d788cb0f5e 0x9ac575872f013e) (w 0xcac197830505ee 0x124734409f9b52 0x1444011810b1196 0x1b1c4d28c490596)))) (q (q (q (w 0x1d4c3ab893b1be6 0x27e6d4809f0e9e 0x167a135c6bf0d5d 0x37de32b855b0b7e) (w 0x24b43e181db0ad1 0x18146b1880f1022 0x76e2f485571dc2 0x37e677b84ed08b5)) (q (w 0x7a41e2822d13ad 0x165a116c27b0c62 0x165e08580490096 0x397a242c0f10909) (w 0x42c1488e198092 0x2f4c16382cb0046 0x1fdc3a38c490e02 0xd0423c4e578cc6))) (q (q (w 0x19f46384e6d867e 0x12dc2978f0898e3 0x3a446dc86909d23 0x1fac49c87ed128a) (w 0x1b943d08ed50cca 0x16ec33287f30faa 0x2bd22ddc7cb0f2e 0x1b966ab88031b62)) (q (w 0x160260ec40f1839 0xc041944d578b7e 0x36e613d8dd89b63 0x63431b8bc90b09) (w 0x2f2618082ad0552 0x23624a5c4d51295 0x223a748c8c700e6 0x62c2d24e9d8f96))))) (q (q (q (q (w 0x196c1b88ea7830e 0x1cc18f4ec590d6 0x2c446334ed1914a 0x1d945754c6796ce) (w 0x62c0c38bae9da7 0x3b9e21a8154975f 0x2f0a777c67d1e85 0x1e7c28d4ef597b6)) (q (w 0x1e7e18389c08a37 0x1a5a5d7c371175d 0xa12784c463096e 0x15947844f298b66) (w 0x14a41df4565868a 0xd442fc85829e13 0xefa7a1c18b030a 0x13d40924f4b8876))) (q (q (w 0x3c262938f08824b 0x3d6617883011a2d 0x3d8642d8d1f0581 0x18040c5818516a5) (w 0x3d2c5524b538afe 0x4400d85a906ee 0x2a960c58187002e 0x62c0c2821316a5)) (q (w 0x275c76d8f6096a7 0x1a4417884cf0996 0x61400b81890d26 0x326a7a5c87b10c2) (w 0x32f25d7cbaf0806 0x18a43cb850f0bd6 0x41c01185350a6e 0x1c044d287d51502)))) (q (q (q (w 0x1fcc0e48857082a 0x2ddc3ef87f70fea 0x3c245e286671cd6 0x1ec430b85b30c0a) (w 0x8641f3836b175e 0x27b4346887b10c2 0x6c008838b0f5a 0x1afc4454baf802e)) (q (w 0xefc27386870676 0x1eb429689ed175e 0x6c00888d10716 0x31ec42d4baf802e) (w 0x62406680df1072 0x351c2c94839830a 0x20e45be4c7b8b2a 0x1f5a65ec5b30cbe))) (q (q (w 0x1de441c87cb161a 0x3b142e087970b92 0x6c65e88770716 0x2ebc43380170022) (w 0x5c00d801111a2 0x132c3978762961b 0x23442db89c08ec7 0x3a9400b801b0022)) (q (w 0x3340c2818910b6 0x21ac73c8b98975f 0xd2e1a584870ebe 0x132c1a2863908c6) (w 0x2fec2b78569096e 0x443ce887b10c2 0x15be49680170036 0x159431a84cb0695)))))) (q (q (q (q (q (w 0xa943728b390d2e 0x199c3f689450ade 0x2ebc06f80db0f3a 0x21ec43085b70bd2) (w 0x444688b0d110a 0xd2e06680170036 0x2ed41d784bb1a6d 0x24e443c8429123a)) (q (w 0x1fac1e083df128a 0x198c2f386010fda 0xd5443587b10b06 0x3443ce8de91c8e) (w 0x6c10980df01b6 0x62c0c280170022 0x334442887b10c2 0x160c2f38ec28acb))) (q (q (w 0xbc4442818b06aa 0x15be0c281890582 0x219c26387e715f5 0x199c3f689450ade) (w 0x2d4c16085ab05e2 0xd2c439856510b6 0x62c0c28189019a 0x444688b0d110a)) (q (w 0x1a421a5c0170036 0x113431a83450fca 0x62c0c284c7088e 0x30647b4886a8acb) (w 0x18d433f833b081a 0x133c34883df0a6e 0x160c68f85e70c02 0x15943ce83550ade)))) (q (q (q (w 0x1fd44ce8945134a 0x173c3bc865f0fda 0x6141098b530b56 0x221443d88610316) (w 0x6c00888d1161a 0x1fb22b2c34b002e 0x22fa2b7c6671762 0x3d2a347c6370d1e)) (q (w 0x18a4315840d04d2 0x12ec3478ac516f6 0x25143ea8edb0ade 0x18043f687f30782) (w 0x16ac2c186670bce 0x299c1aa87b10ef2 0x6141098e471412 0x2c3444288610316))) (q (q (w 0x23442b287d70696 0x1a3e00b801b0022 0x1f5c347878710cd 0x4458688850aca) (w 0x159643980170036 0xd2c2b285b71c35 0x5c00d801111a2 0x15962e58b528697)) (q (w 0x9ec5fa8c3b19b1 0x6140c4806f032e 0x15943cb887b10c2 0x5c008801b0d1a) (w 0x1fc143468f8696 0xb34372c2071b8a 0x1a3c3afc8570ba2 0x8640c381850426))))) (q (q (q (q (w 0x18cc5f0468f8696 0xab45f286928fcb 0x36c180819b0e76 0x15943cb868f0fae) (w 0x5c008801b0d1a 0x9c086468f8696 0x1cdc39c87b90dfe 0x1cde06d819b055a)) (q (w 0x1be46568d4910ad 0x219c1a28a2d0ea2 0x21cc2e58a670b02 0x62c0c381850e6e) (w 0x27ec482473781b6 0x26741f387d50f4a 0x10ec22483bf0f0a 0x18140aa8c410852))) (q (q (w 0x19643d886710d32 0x231c3d68ec5091e 0x15fc2c08867068a 0x21cc2e58f4314ce) (w 0x61400b80110036 0x221443d88610316 0xa2c65443bf8696 0x36c01387bd0dba)) (q (w 0x24b45ad8ca8804f 0x43234cc19b13ee 0xefc34c86f9004e 0x1a3c39b82f305fa) (w 0x1eb2013c0db0696 0x299c43388c7042a 0x1bc13d8a5e842b 0x1ec416687790382)))) (q (q (q (w 0x231c3d68ec51b32 0x6c2e58a6710ce 0x62c0c280170022 0x216c1a5868f110a) (w 0x17444bd43bf804e 0x1f2c247865910ae 0x5c008801b0f5a 0xb343f087788d33)) (q (w 0x231c3ce84950cee 0xd2c00b801b0022 0xac496856a8e6f 0x9ec6688cd90e3a) (w 0x1de42ab806f032e 0xd2c2e285d10f62 0x4400d83bf0f2e 0x3b1c3d8456b802e))) (q (q (w 0x1a642b587370cae 0x2214013885b077e 0x5c00d80110d1e 0x61474740278696) (w 0x9ec55c43bf8316 0x614109875f00de 0x15ae1a58219030e 0x22142b285e90f2d)) (q (w 0xd2c00b80110036 0x61410986e48d1f 0x32a2372c219030e 0x1e5c06d828b1b82) (w 0x179c2b587d7077e 0x5c008801b004e 0x79c76240278696 0x6c10a43bf8b8a))))))) (q (q (q (q (q (q (w 0x62c0c280170022 0x1ca410242158b96 0x2af440482650e02 0x15ae0c381850d26) (w 0x9fc102807f0fbd 0x5c008801b04ca 0x15aa394c187030a 0x1b9416687d70cfa)) (q (w 0x21845fa88570ba2 0x1e5c347888510f6 0x5c008834b0aca 0x10ac6bd456b8036) (w 0x1a640668d1f10ce 0xc04183885b0582 0x22142b2856b05e2 0x5c1a581850312))) (q (q (w 0x215c2e887288ad7 0x3de2347c34b04f6 0x2b5c0058e631a12 0x1c4c6f68c490516) (w 0x41c08580491072 0x24ec36389a50596 0xcbc3a787530eae 0x1a3e347887b10c2)) (q (w 0x195c1df87371d89 0x1a3a34cc34b0b8a 0x3c3a013c56b004e 0x1af4281456b8c96) (w 0x1e5c2d68877077e 0xb3429684951502 0xd2c01385ab0dca 0xefe00d8011002e)))) (q (q (q (w 0x1f5c1df894310cd 0x4400d86e5059a 0xd2c01385ab002e 0x21cc34c8b528697) (w 0x1de42da85b910ee 0x5c008801b0696 0x3d2013c0270b56 0x3d145b4434b89e2)) (q (w 0x30921dfc6570b7e 0x3d6413d8b3912ea 0x3a9c2e3866d0ef2 0x1ae45bc88850cfa) (w 0x6c013886f0432 0x180c32b80170022 0x21bc1df879707e2 0x61c0c58219004e))) (q (q (w 0xfc600b80110036 0x195c1f885c50b41 0x1de21f8c18b030e 0xfc43d882cd03be) (w 0x19b600b80110036 0x181433e8f530c55 0x215a347c5e90b5a 0x1a3c132827b1e9e)) (q (w 0x61c0c2866d1eb2 0x4400d83f10f62 0x1ec2336c885002e 0x4400d83f11d7a) (w 0x221433687d7002e 0x19b600b80110036 0x1596336856510e5 0x5dc38e837f0fbd))))) (q (q (q (q (w 0x1f5c07a8a15032a 0x1ec43cb85ad1142 0x5c008877907e2 0x3d5465783950036) (w 0x124c2b286b9042a 0x2cb21cac02710de 0x19b62778d9f119a 0xe542e887291539)) (q (w 0x19b417882b50fae 0x124c10a88a1019a 0x5c008801b0426 0x21bc2b286b918ce) (w 0x2c1400f4215804e 0x12341458523049e 0x85443388c70f5a 0x1594013886f0d72))) (q (q (w 0x6c00880170fae 0x179c3028b44803f 0x13dc33d86af129a 0x16ac3d88a350636) (w 0x123435c86590ce2 0x85443388c70f5a 0xb343bc827b07e2 0x21bc2b28c67003e)) (q (w 0x5c008801b004e 0xbc45308326872b 0x9ec1ca80f70582 0x7c16687790382) (w 0x1ec42b28c67042a 0x440c4801b07e2 0x9c4378185002e 0x62c0c38a20803f)))) (q (q (q (w 0x23441c587ad0cb6 0x5c00d8011003e 0x62407b82bf039a 0x5c00f88d1030a) (w 0x249a07bc0110036 0x1d4c4b38a171046 0x3dc773832b0e9e 0xe2c3d6865b030e)) (q (w 0x6c008801f11a2 0x27f416040f7802e 0x7c46881850312 0x736008801b002e) (w 0x3dc3d885b31381 0x7c46881cd05e2 0x3de008801b002e 0x7362d58b53172d))) (q (q (w 0x84c10f80f70645 0x6140c48f5c8427 0x84c33087f70e02 0x7c46880f7039a) (w 0x3de00b801b0022 0x12dc29181730439 0x84e34686bb1786 0x84a10ac27f0661)) (q (w 0x21bc33387ed128a 0x7c46880f7004e 0x84e00b801b0022 0x234210ec5cf05a5) (w 0x6c008801f1c36 0x6140c48ccb002e 0x2ca109c21305e2 0x7fc0fe80890846)))))) (q (q (q (q (q (w 0x21dc301887f154a 0x61c33d894d0d66 0x9c43781770432 0x152c23a8b9c83fb) (w 0x122c212807f0892 0x219c0fe81550852 0x21bc0bb888509ee 0xfac7804155804e)) (q (w 0x35cc31486350946 0x1ec42f38605129a 0x554320865b0d5a 0x21841698a1f0fbe) (w 0x20e427b812710f6 0x1fac4b387ed133a 0x221433187f30faa 0x2344433802710de))) (q (q (w 0x5c008801b003e 0x84c442831b1a2e 0x28820aac0f7053a 0x16f443b88570cb6) (w 0x23440c581870b66 0x5c00d8011003e 0x5542788484830f 0x3dc013886f030e)) (q (w 0x27fc1a7856a82ab 0x13c4248846308ba 0x1d6410a87df02ee 0xb04178865f0fee) (w 0x734142879d01e2 0x21ac1c581850312 0x6c00f88d102aa 0x9c43780170022)))) (q (q (q (w 0x19f4563418581ee 0x6143228e2e830f 0xa143ce80f109e2 0x554435838b039a) (w 0x2344013886f01ee 0x5c00d8011003e 0x9c6dd87d6804f 0x6c008801f11a2)) (q (w 0x1240844011802e 0x7e2128b50802f 0x9e32c848d08f1 0x3de0dc85a90f61) (w 0x23420aac07f074d 0x123c73641858cc6 0x62e2f786908313 0x2c546b9860301ed))) (q (q (w 0x4419f83431776 0x3de197874f12ce 0x3dc0c4c50b0311 0x73632c801104f6) (w 0x6220feccd50e89 0x5520c4c6590022 0x9fc3ef848f0ba2 0x7343bc818901ee)) (q (w 0x4419f833d0cb2 0x395a0aac18501ef 0x1d640c2c32f04ea 0xccc3a681550fee) (w 0x35ca07bc0f711a2 0x3743664155930a 0x97430c418981a6 0x117a0e6c5a50b3e))))) (q (q (q (q (w 0x1d9463d41ff8912 0x22ba10cc7730427 0x123c4f0421f8b6a 0x16dc53c8cce857f) (w 0x171469043238b56 0xe562e58a78864f 0x13c424880f51c0d 0x16f4142879d1b3a)) (q (w 0xcf41a1839511a2 0xee407b8cef0682 0xfc600883bd0766 0x1e5a23ac4250fbd) (w 0x1a341f884859082 0x124c40e43f1853a 0x1e841c58c8318c2 0x33bc1a0833d07e2))) (q (q (w 0xef41d983b901ee 0x17a47c743f18022 0xe542638797088e 0x320c21580df0f42) (w 0xcf41a184950f3a 0xfc473380f719de 0x441de83b30772 0x2bbc3f287848acb)) (q (w 0xe54242456b888e 0xcf41a18c830f42 0xef41d983b901ee 0x18cc35344858022) (w 0x65439d8acf1d92 0xe543cb85e90b72 0x3341d983430d1a 0xd0422d84b708be)))) (q (q (q (w 0x15942428011067a 0x1e8427e80f48b53 0x121422f845b0b52 0xa741a0833d0aca) (w 0x17a472244858022 0xd0419e845a8acb 0x33bc2de82850f3a 0xef41d983b901ee)) (q (w 0x16f42b245a98022 0x1e842de856e8acb 0xee407b8cef0716 0x15be00883bd0766) (w 0x179c2c1818d0b5d 0x3342b28ccf0ade 0x1fdc36e87a10686 0x16a425b833d0716))) (q (q (w 0x121446885bd0cc2 0xecc1dc80f719de 0x2fea2b7c011077a 0x381c3cb85e9032a) (w 0xd042d484b70ade 0xa143ce838b0f42 0x3dc67786610fda 0x441de83b30772)) (q (w 0x15be24288d10b7a 0x2bac1398c8f0f61 0x7ac53c8ad70b82 0x18d466780db01a2) (w 0x2fec3fd82ab0c66 0xd0c25b8ec90d22 0x1c8c19e83330e9a 0x1fac49c87f70dba)))))))) (q (q (q (q (q (q (q (w 0x19843f689451db6 0x33bc1c587a10b7a 0xef41d983b901ee 0x9ce24288d10022) (w 0x34431c81eb1939 0x15945fd85690796 0x9cc43c87971e56 0x1e741c587a10682)) (q (w 0x24b43fb8723050a 0x19843f589390fda 0x23442de80f719de 0xecc1dc83bd090a) (w 0x2c243ef41eb8022 0x18040c082391b66 0x12dc283839b073e 0x333c43c8a670b06))) (q (q (w 0xcf41a1818d032a 0xfc4733838b0682 0x1fd44d282850f3a 0xee407b8cef0cc2) (w 0x16f400883bd0766 0x9ce2b7848511a2 0x8cc1cd839f1611 0x29e428381b1047a)) (q (w 0x17a466788790b06 0xdfc0f587df0bce 0xd0419e834304e6 0x1e841f881d9053a) (w 0x1c8c142879d0716 0x3dc67786610fee 0x15bc24288d10b7a 0x441d983b9077a)))) (q (q (q (w 0x21c1198b0883d7 0x2c22119cd050b06 0x8cc30081810472 0x333c53c839b073e) (w 0x3d471a85650fbe 0x15bc0f580cd08aa 0x1e843ce87f70e02 0xe2c2de82850cc2)) (q (w 0xd0c0ec848511a2 0x3dc6778341067a 0x441d983b9077a 0xe2c4684181853a) (w 0x173c22d8a79092a 0x14444eb41eb8686 0x12ec13782770467 0x36cc46586310a6a))) (q (q (w 0x12ec119426f882a 0x142429a824d0996 0x41a119c6290c62 0x2b7c08586c101a2) (w 0x24ac3d885570b2e 0x1c0419f833d0816 0x1fac512892d0fee 0x3b6c13787df00fe)) (q (w 0x1fcc3ea87ed128a 0x17a433287f5134a 0x33bc2db838b0f42 0xef43a6833301ee) (w 0x1de400883b30772 0x22dc119426f8302 0xccc3a6826f0c62 0x1f543fa89a5125a))))) (q (q (q (q (w 0x1fb44a28edb0fe6 0x1e842f485b70cca 0xee407b8cef0716 0x399c00883bd0766) (w 0x125424888d10467 0x441d983b9077a 0x7ac3cb845b04df 0x3dc6778341067a)) (q (w 0x441d983b9077a 0x8ca0f5c1810ef2 0x441de83b30772 0xe9c03f84268467) (w 0x8cc3cb42738742 0x9cc2e888d10b9e 0xecc1dc833f067a 0xd2c0c087790022))) (q (q (w 0xa741a0833d08be 0x29e20f5c01103d6 0x2344667838b0b9e 0xd0c0f5849504de) (w 0xef407b8cef067a 0x1de400883b30772 0xc8c2fa41eb8302 0xcf43a6834311a2)) (q (w 0x3dc641879d19de 0x441dc83b3077a 0x125c3c38e668467 0x1e740c087790466) (w 0x3dc0f58c830f42 0x441dc83b3077a 0x37c18083c88467 0xe9c033807f0fbe)))) (q (q (q (w 0x8cc6dd881d0ba2 0x7ac3ce8c830f42 0xcfc19e81810ef2 0xecc1dc83bd01ee) (w 0x377c3ce41818022 0x1ec45b7845b0f2e 0x18fc1d082730a86 0xcfc19e874d137a)) (q (w 0xb3407b8cef0682 0xecc1dc83bd0ba2 0x7ae0c087d70022 0x33406c8b871e65) (w 0x195c2d281cf1662 0x131c3cb85ad0f62 0x10ac03487a1072a 0x125c3ce8c831cce))) (q (q (w 0xb342e881eb092a 0xcfc19e874d0686 0xee41de80f719de 0x6043eb80110766) (w 0x133c68f846083d7 0x17cc3cb4233896e 0x25143fb874714f2 0x399c1a082330fda)) (q (w 0x1d34034879d0922 0x6043eb83230cbe 0xe2c3d08343067a 0x7ac46880f719de) (w 0x441d983b9077a 0x1c3c71e86ca84df 0x1a0401681f9033a 0x2b3c65c85570d2e)))))) (q (q (q (q (q (w 0x1e5c3d885e917f6 0x8cc13785cf0b92 0x1fac4968945144a 0x124432f8e670fda) (w 0x1e743d081d90682 0x23441c5832300d2 0x33bc1a1833d03d6 0xef41d983b901ee)) (q (w 0x6043eb874d0022 0x9bc724845e84df 0xe2c19180690f3a 0x1d341a181eb11a2) (w 0x3dc6778341067a 0x441d983b9077a 0x11d41d141eb8302 0x424283806700e2))) (q (q (w 0x116c22f80cd01e2 0x3b243048bfe84df 0xb24735850d0522 0x399c7608cdb06c6) (w 0x1ec40e0826f0922 0xccc1a18a790b82 0x1d1c3f5868d067e 0x1fb44a287f70e02)) (q (w 0x1e740f587790cca 0x33bc0c087d7050a 0xee41d9834101ee 0x9de00883bd067a) (w 0x1fdc38086fb0b75 0x399c13b87970bd2 0x7ac3bc86650922 0x6043eb82850f3a)))) (q (q (q (w 0xee41d980f719de 0x9bc00883bd067a 0x1e7433287f70e02 0xd0419f833d050a) (w 0xee41de80f719de 0x6043eb80110766 0x9be34681eb0ef2 0x7043d885c50b49)) (q (w 0xc9a13bc3430372 0x1fc43d883238cae 0x19f456787fd144a 0x1e5c0f58779067e) (w 0x1a34137881d072a 0xcf41d983b9077a 0x116a137c3430022 0x2e143cb4333892a))) (q (q (w 0xcf41d9868d072a 0x1ec413d83430022 0xcfc1a1832704ee 0x9de00881eb0ef2) (w 0x9dc32b81df0f61 0xe543cb81eb0ef2 0xcf41d983430d1a 0x124473341df8022)) (q (w 0xa143ce845b0466 0x9bc25b81df11a2 0x3dc6778341067a 0x441d983b9077a) (w 0x21c20c0c1810fae 0x399c08387010f5e 0xccc63080cd096e 0x320c40e849508be))))) (q (q (q (q (w 0xcf40c087a10716 0xef407b8cef0682 0x60600883b30772 0x20743d886571a41) (w 0x6042d585bd0b6a 0xef41a181eb0ef2 0x441d983b9067e 0xc3450989d68303)) (q (w 0x77e26b84c305f6 0x3520f5c63508d9 0x29e2119c7590e02 0x9de1d0826f9b12) (w 0xf540d880350749 0xbee53c857d047e 0xc9e4ad860b14c9 0x1cbc5ff830d0d25))) (q (q (w 0x39d40ef8b38861b 0x25142f4867d1546 0x1f543f589670fda 0x34436241df8fe6) (w 0x31244b0800a8697 0x4c0c0438b800a 0x107c6f8801d0737 0xfc603a8e0c8793)) (q (w 0x11d634b8a5b149d 0xdb458b4485860e 0x251478c45658b8a 0x1cb4450456f93ee) (w 0x1ebc25e45978926 0x41c37f87010eae 0x2c940f744bd8e66 0x16be26585368b53)))) (q (q (q (w 0x15e602185790369 0x15ba2ddc3550369 0x371c2dd45f38602 0x315423145bb88b6) (w 0x39022bcc5790b96 0xd545fb40438086 0x6d42dd85790ccb 0x199470341b58086)) (q (w 0x16ee2e88ab48af3 0x201415386371671 0x369c3de87b90dba 0x10d40ff46658bd2) (w 0x129c1fe8ef683ff 0x196c21a83b708fe 0x167c2018478876f 0x100c23d43fd8cb6))) (q (q (w 0x3db4690466d87fe 0x196c1bb8b6c8d03 0x2e4060814a8d33 0x1b9621c8cc08d4f) (w 0x246237dc3ef178d 0x1c4e235846d12b6 0x355a394c4f11c59 0x25145e447378ab6)) (q (w 0x1cee2938ef68e73 0x16023a6c4e908b9 0xd542e58e070c9e 0x94477e475f892a) (w 0x14ae0498a630a56 0x11723c2c4f113d1 0x370a3cec43901d6 0x1ec618387ad8516))))))) (q (q (q (q (q (q (w 0x99c3f2cd07145d 0xec41dd85068fcf 0xbe2e5802e8a0f 0x2023f8c07f1041) (w 0x229423f805f03ee 0x3bb432b80fb0c9e 0x180c50d804f03ce 0x10e407e89ae809f)) (q (w 0x1dc0f387d7114a 0x16e42d688871156 0x3224458804f0c5e 0x1d4c3aa8a170faa) (w 0x3a2413f8415013a 0x27541d4802f1152 0x1ffc452404f8b56 0x3aac21c8c6919ca))) (q (q (w 0x216c02b83870fae 0x79c45247fb86c2 0x1f43fd47ff86e2 0x221c45483550756) (w 0x1ffc45585b50b5a 0x13e20a85ab009e 0x31a41ea8bf31151 0xe0445584270b5a)) (q (w 0xe062d587ff07ee 0x22942898d771325 0x12dc13983f90306 0x38ec1998c690172) (w 0x1f403b87d70872 0x22a41aa83a71436 0x16d42d688b1110e 0x16ac29688ab1bfa)))) (q (q (q (w 0x326c1fc842684e7 0x9cc0f388a513da 0x27604e852d0702 0x2c3c6fe83551b1d) (w 0x27402788b11da2 0x3b444c0404f8b56 0x1104027809d890e 0x33941b58012809f)) (q (w 0xd5423c8eab04e7 0x16b445888a90cb2 0x27b464d88ab1bfa 0xeaa1c0c85b086a) (w 0x22a41aa804f0fe2 0x22ac2da85ad110e 0x1fc62d5836d07ee 0xbc027841b1041))) (q (q (w 0x22c445585ad1152 0x31a2027c7f11da2 0xd547558eff1f12 0x22ac02785ad1152) (w 0x16ac1c088a503ce 0x7c2027c441013a 0x3d4451087d7151a 0x156c7c38e770cb6)) (q (w 0x16ac5878f7f1bfa 0x17c0628780813b 0x73433683fd07f6 0x19646c5855b16d2) (w 0x1592062c371091e 0x2cbc0e683b107f6 0x14d4313832e83e3 0x142c4a98c790e9e))))) (q (q (q (q (w 0x3140f8864f08f2 0x19642d5885b06e2 0x2eea1c0c8b1091e 0x260a336c0090c4e) (w 0x43c26480450106 0x28ac41e80f915a2 0x1a7c20582731512 0x218c0d583ab0bf2)) (q (w 0x3f407b835900fa 0x216c23c847d02f6 0x352a041c8a3063e 0x2a2c1ac81ab04e6) (w 0x193c21d843d0682 0x19b428580831376 0x16d42d688871152 0x229c1c088ab1436))) (q (q (w 0x196424786710d72 0x216c18f809d1162 0x391c45540838b56 0x3e62dc85b51152) (w 0x180410881d700f1 0x16ac296804f084e 0x3564453404f801a 0x16b44548863009e)) (q (w 0x11e464d8d391156 0xf4c32c885b0306 0xd5c2d5807d0756 0x13e21a84891b8e) (w 0x13c1d384a704e5 0xd5c03e83ab07a6 0x10d42d5885b1b8e 0xf4c77f404f8912)))) (q (q (q (w 0x22a203cc4a707f2 0x22ac1ef85ad1abe 0xeac1b8827303f6 0xccc25380790742) (w 0x2d7c244843510b6 0x180c5dd410f8b56 0x7dc41080fb04fe 0xe061b88b5f00fe)) (q (w 0x3ec6d7890d14b9 0x117405c80f700be 0xe041d483f900f2 0x16b44558cd306e2) (w 0x142c08783551152 0x43e24484350b56 0x22ac6f485ad1151 0x60c7368c9b0172))) (q (q (w 0x122432c885b0eee 0xd5411f8d7e8703 0x3e445488ab0362 0x43c44385b90b6a) (w 0xd6c64940f98702 0x7042da8a8e821f 0xd541ca43818c0a 0x1e0632286430346)) (q (w 0x2b3c491849b0459 0x251439087d5102e 0xb2c39f87430e8e 0x31c417b85e90cfa) (w 0x9ec518860b0c1a 0x36842d1422d8b72 0x1fee6968aba8fe3 0x339a3ffc5c51155)))))) (q (q (q (q (q (w 0x31c430582f7060a 0x20762dc827b1462 0x206a411c60b19cd 0xb3c5bf48398bc2) (w 0x22ac50d825490c3 0x1d3c512896710c2 0x9ec0ec8083065e 0x1a0a12ac8b3063e)) (q (w 0x1d9c3b287251a12 0x95622082548d07 0x9d413689330e91 0xcac6328cdd1aba) (w 0x1d644d28813065e 0x227c3e487c70f8a 0x1aca430cc41115a 0x18ec319886390fa))) (q (q (w 0x29c435948678b26 0x163e31d86330b1e 0x8666328cb30431 0x9d4109c21315d5) (w 0x259c1978cdd1aba 0x8643d787a30eb2 0x219a438cc411c7a 0x286c43088710b1e)) (q (w 0x231c456889f1156 0x20e45984410106 0x3bfc07b83531041 0x142c29380fd1352) (w 0x11e423f8a051a72 0xdc406281f10c9e 0x95444385d10106 0xc7c247865910b6)))) (q (q (q (w 0x1fc2041c8b30882 0x1f243a381c115ba 0x174416740c58b46 0x229c35c8d650ce2) (w 0xc7c32c848f0106 0x11fa041c8b30882 0x27b464f852704e6 0x7045004255886a)) (q (w 0x3bb445588870b6a 0xb3c5b388a70a26 0xd4e04188a31166 0x22946cc80c51151) (w 0x3bb44558a1b06a6 0x20c4518887059e 0x169c6e387d686a7 0x9545028d3901fa))) (q (q (w 0x22cc21a865910b6 0x197404189811146 0x31a46ce888a84ab 0x36d4320864508ff) (w 0x228c45986b909de 0x174432e80831302 0x286c75f408386a6 0x22940f38083114e)) (q (w 0x17fa041c8b304aa 0x3407a42558762 0x1d1c3e18a8e86a7 0x168e291854c8b1f) (w 0x169e0cb80dd19b1 0x3bfa2ffc4d50909 0x125c21a81a30c5a 0x193c75647f18cb2))))) (q (q (q (q (w 0x196424b855f03e2 0x2b343f883710b8a 0x73c0fb8c9690c3 0x22a46cc8b69198a) (w 0xdc42e2849710c2 0x21841678b8090c3 0x20443e1838090c3 0x205c3a388871156)) (q (w 0x219e45580831d16 0x259c5678ddd1151 0x19f43d287a3128a 0x16b465c48718106) (w 0x206c45548778bd2 0x328243dc36106e2 0xa445dc487d959e 0x65c4128cd090ff))) (q (q (w 0x209621a8a04832f 0x1acc40b858f1021 0x1a0e3418c7a8b1f 0x3bfa450ca2512ce) (w 0x12b432a48af9bf2 0x2f605c80bd08fa 0x12a41db80c30ca9 0x10d405e845d08be)) (q (w 0xe821dbc55b0cb6 0x12a664d837100f2 0x37f2256ce370a6d 0x16ac1aa833b0952) (w 0x1956590810a8953 0x12a624384a9161d 0x2a8a45bc0fd0fad 0x27474f48bf93e6)))) (q (q (q (w 0x3b442058419114e 0x12dc20585089197 0x4064658101114e 0x40404ec09d1da1) (w 0x229c25b8d108203 0x9fc5ed8a188a13 0xf4c20c8eff09ca 0x22cc28484251042)) (q (w 0x2b3477f41018202 0x106477f45098832 0xd542ad8a789197 0x2022466c5ab161e) (w 0x2f6c5688695186a 0x12dc27084e51146 0xf4c46580830cfa 0x1a52465c1011162))) (q (q (w 0x232c453490583d6 0x40424788b09197 0x1acc1268e189233 0xcbc62482cb0216) (w 0x1d643a3870112ce 0x228c63e87af0f46 0x2f6c18282f709d2 0x3f41de8ad90042)) (q (w 0x196448c81e1163e 0x102c42d88ad113e 0x20c33e8079096e 0x78608088cb1162) (w 0x229428988710a65 0x12dc20581e1049b 0x78608088b11196 0x1964244843508f1))))))))) (q (q (q (q (q (q (q (q (w 0x14041fb824d077b 0x12dc20581e11dfe 0x14b434683d300f2 0x40445880831196) (w 0x36cc4d3821480f3 0xd5432783948203 0x7d20f0c4951c0e 0x18140faca2512ce)) (q (w 0xe5620a8532849b 0x14ce29385291dfd 0x1a34041809d1161 0xae0158a82813b) (w 0x21c63018cc51435 0x27b41aa82730741 0x3f40c048cb890e 0x111401584469233))) (q (q (w 0x170412e85a4923b 0x186432d83710ab6 0xae43f546158c2a 0x22c404e89278cbe) (w 0xd32495c68d0106 0xb2c0dc80fb0b92 0x27433087f70e8e 0x24ac50d83710c06)) (q (w 0x1a3404188b11da2 0x8666298218813b 0xd3623d89bb116d 0x24ae2ad85c31ced) (w 0x1e62a880790a99 0x154606e83390889 0x382a4baccdd13ad 0x143448e437d86fa)))) (q (q (q (w 0x3a4230491d8856 0x3d2230c3550872 0xd3c099845b09f6 0x3400a847b0a66) (w 0x3fc21a848706e6 0x260e4e9862892f7 0x25fa4c2c09d1165 0x22ac50d88a90bc2)) (q (w 0x16ac0418ef10b96 0x269e1de83611566 0x16ec45481db110d 0x1ffc2d580830b96) (w 0x196455989a70a16 0x76c43086bc83b7 0x25fa2ddc0830d1a 0x3e23ffc5e10b5a))) (q (q (w 0xb1c31d8593009e 0x205c40887470f86 0x9c43383610d66 0x76c35e867d086a) (w 0x22ac50d80830d1a 0x14743f8404f8b76 0x20c34686bd009e 0x2e419f404f83b6)) (q (w 0x3e61de87770306 0x1e9a0edc0ff06f9 0x13c45884a9096e 0x13b477f437d8a16) (w 0x129c1be88a70a42 0x16ee07f88b686fb 0x14ca08fc11f1859 0x2bf21bec37d1396))))) (q (q (q (q (w 0x16ec139847d0956 0x25ec1ab87d7069a 0x11741be843510b6 0x4cc21a845f086a) (w 0x12a470d434d886a 0xd34066804f1162 0xd362748b02809f 0x12d21a9c01506a5)) (q (w 0x3bfa020c45b0082 0xcba1bec51d0a42 0x1d6472b89c10452 0x13a254c6670fee) (w 0x24c057404f890e 0x14ce1148e568957 0x12246e380f91a19 0x18cc5c147a7886a))) (q (q (w 0x2bd23f8c6050b1e 0x186242dc92d128a 0x170c7a848b784be 0x1d6c3bd497b8ab6) (w 0xfa413f841706ce 0x1ffc6c98d63009a 0x18142d685e10b2a 0xd9e2f4867d0aae)) (q (w 0x7ec2d283870e6d 0x195c2ad85cb03ee 0x19f418c87308e6f 0xd2e06d834a8eb7) (w 0x1dee16e82351ca5 0xf923ffc42107e1 0x10fc528403b8076 0x269e183884292ff)))) (q (q (q (w 0x6b42bf82430581 0x16044ef833c93a7 0x277c0d7818093bf 0x116076804493bf) (w 0x278607380ed0301 0x27a644688c7111d 0x228c45882851149 0x27f61ba818093f7)) (q (w 0x280647188c711e1 0x117c22d84e906a5 0x27346ca4353886e 0x1d642f188150652) (w 0x19f43ca878d152a 0x13842768f10942b 0x28b61ef8a789443 0x24e43fb874711c1))) (q (q (w 0x16ac5614a358fd6 0xaf414b818094a3 0xe2a530c2c3035e 0x41c1658023009a) (w 0x1fdc38087471d6a 0x39400b82ca94c7 0x113200bc6f115ae 0x10f43eb45518aa2)) (q (w 0xca411586928de3 0x296c5e14a71860a 0x5b252dc3070652 0x16cc7c14a818232) (w 0x2a3e2e18e80951b 0x3cf208fc299023d 0x1ae43964a9d89da 0x15d635c85748e5b)))))) (q (q (q (q (q (w 0x2cba0d1c4910345 0x5d400f4aa58cae 0x165e35c8596803f 0xd32017c495005d) (w 0x12540da434d886e 0xff61bb83fc836b 0x153a284c41f0a11 0x156c1df454f8c1e)) (q (w 0x15961d88564877f 0xa3a307c4950f01 0x16d45bb428f81a2 0x252e06c894a8f03) (w 0x169a0efc5b703bd 0x195c0f845a780de 0x2ace2d9891083e3 0x1c04084875d1b59))) (q (q (w 0x267422383cb0fee 0x288c21586630fda 0x17742ed8e248ebb 0xc1f78a828bb7) (w 0x24e46d6875d124a 0x2d0a001c6630fd6 0x37406989d30512 0xd445be8601019a)) (q (w 0x16ac0d48f2d0afe 0x1fac49c87f70e8e 0x2d74559855b0b66 0x2df23aec285118e) (w 0x231c331875d1e3e 0xf2c2b180028ebb 0x34a463f82ad1446 0xa1418080df0e6a)))) (q (q (q (w 0x1fb44a287f70dba 0x1eec3ae88c70cc6 0x34c6be8b468ac7 0x24941f78e2901ba) (w 0xa1468585871b5a 0x1fac49c87f70e02 0x3ba46504ab98cc6 0x29dc1f7833709a2)) (q (w 0x10ac06680dd01a6 0x1fdc3a382850b56 0x157c3f68945133a 0x1fac49c89251b5a) (w 0xa19bc1a90cc6 0x288c22384a10796 0x24946108dfd066e 0x1fb44ce842b050a))) (q (q (w 0x1d7433187eb1272 0x2ae42af85630f76 0xb041a282da8007 0xbc4144890b1e36) (w 0x31fc77c85b30352 0x158c55c8003115a 0x1fb43f589450f76 0x10ac46382850cc6)) (q (w 0x111c643802a8007 0x214022402b888a 0x178c0154045835e 0x46c08b839a85b7) (w 0xc3426d8aa2866f 0x1e641d7867d17fe 0x8445db430d8dde 0x196416682be8423))))) (q (q (q (q (w 0x19fc24d8694857f 0x158e46388da89b7 0x1bbe263842b1321 0x16023aec67d159d) (w 0xb1a3ccc5c106b2 0x17044d142d785ae 0x118a3ddc65b0ab6 0x1ffa4d1c55b145a)) (q (w 0x326435947ff8112 0x28b60748e329447 0x1bee23686fb08d5 0x11b253bc2cd0c7d) (w 0x162e2c6858b1ad6 0x178c03780dd15cd 0x275a2c6cbc7168e 0x1d644a285e314e2))) (q (q (w 0x163423687950f1a 0x145c0dd81c1037e 0x10ac14d82cb0a32 0x624676832e8b1b) (w 0x1d6464a81071573 0x29c45dc4ac58e02 0x2b1e14982910c6e 0x237240ec81d0eb9)) (q (w 0x153256ec8c700e6 0x124c27b886d13e2 0x237456e890f0d72 0x3c1a436c8eb118e) (w 0x14fc04689f18832 0x124c35c824110da 0x231c46e8add121e 0x13dc35c85e511d6)))) (q (q (q (w 0x237456e890f0926 0x168a120c8eb118e 0x123435c84f702e6 0x168e29182408a7f) (w 0x5cc54489f10a95 0x3c1a2f2c24109ee 0x9042f285210a3a 0x168c0b981248bcb)) (q (w 0x122c12045a38bca 0xf2c0c542418b46 0xb1c56382ca8b47 0x39642c045e5800a) (w 0x28621aec1ab06ba 0x1dec0b6486d8602 0x27c659e81170296 0x2b1e44e80731119))) (q (q (w 0x28e256fc1f70751 0x25843a28a950a16 0xe407b4a399166 0x139407e814f02a2) (w 0x49419b8f031592 0x196429181731376 0xe63fc82f1091a 0x242444e8c451221)) (q (w 0xcde2e585d10b8a 0x275421e89bb0771 0xe41b5862d0832 0x196444283371386) (w 0x1e2a01cc523091a 0x24245b788b31e3e 0x2e0448885f50b5a 0x239444e88d3122e))))))) (q (q (q (q (q (q (w 0x204c7bb433791e6 0x17d63e487c50e8e 0x18ac0c682650405 0x24b43ea820398c6) (w 0x18dc163873f0e86 0x1e2e66e86b31536 0x214c04184f118ad 0x245c3a3823312c2)) (q (w 0x1e2a573c49311a6 0x6e457388171c9e 0x153c2fa85951c7a 0x24242ab85ad0f26) (w 0x174475186450c1e 0x124c31f89110c0a 0x23cc44e88d3066e 0x80e54d8202866f))) (q (q (w 0x227419b86591d45 0xb3401c88b2866f 0x31da01cc89d066e 0x108c20e8f03086e) (w 0x13c40bb84930a96 0x32469d87f911ca 0xcdc16688b30516 0x1d3c7448835113a)) (q (w 0x25843a286ff1276 0x23cc1668a391166 0xe644e83370072 0x301219bc4ed1e05) (w 0x70413d87f10bce 0x3c122a7c5b50c0a 0x124c01b845d086e 0xb1c3018d608c7f)))) (q (q (q (w 0x6e449d896701f6 0xdb41978b4d0e9e 0x9ec27084ed1e06 0x318a3c5c5c50072) (w 0x40c2aa829103ba 0x1694163895b0a2e 0x254c49686c70faa 0x1d540dc81bb1276)) (q (w 0x16e43a787510ea6 0xdd4484832f169a 0x3cc15b87a11c8e 0x1e2c3ce863f019a) (w 0x124c46986570b8a 0xe413d81d9059e 0x1d0c2e5854e8c7f 0x70461f82cb1212))) (q (q (w 0xe431f89110f17 0x1e9c27083368c7f 0x244434c89530a16 0x1d3c49d8a250702) (w 0x18fc4798435065e 0xe4249888504f6 0x24243078b74866f 0x3bb44888605018a)) (q (w 0x9a062c3370072 0x202c1b8864f0a46 0x309a013c03903b2 0x1e441658c49195a) (w 0xcde21587430dfa 0x1e840b780c102d9 0x16841ba809704be 0x171432b85a5077e))))) (q (q (q (q (w 0x101a1c0c55b02ea 0xd840e68aa50d02 0x3aec1c081b90db6 0x239401c81d90ab6) (w 0x5d42e28657018a 0x1b6c34d81ec8703 0xe841ec8b16877f 0xb5c31d85d287b3)) (q (w 0x1d1c1198329058e 0xd8423687950eb2 0xefc0df81bb07b2 0x1ee41c089090b72) (w 0x10942a583370e42 0x20d4285851902ea 0xa74215827917be 0x171401382cf11e6))) (q (q (w 0x245c3c589111702 0x31447281d911a6 0x9e01c827b092e 0x1fba01cc07114bd) (w 0x6342d440c58b6a 0xcde2788dee8467 0x12d21c0c12504e5 0x36721dfc11b09ca)) (q (w 0x302a1ecc43709c2 0x129c28045a981a2 0x246a280c15102d2 0x3192307c0270006) (w 0x23fa31fc99d0f4a 0x41a307c60f0982 0x1e2e1d7869b8e32 0x1e86565865312e5)))) (q (q (q (w 0x156c723835505f5 0xd4479a857c85f7 0x1b4473c8f788f73 0x3e2a3f7c00b15ae) (w 0x259c4d28a291aba 0x1fdc3f587f50eb2 0x12a23f8c0050cce 0x124408247f9800a)) (q (w 0x13f418d82af0d7e 0xea2082c0f117d2 0x325455c483586de 0xbdc442c7590e02) (w 0xf0c63e89470f5e 0x18fc2238445079a 0x183c215889f115a 0xf3645188a5063e))) (q (q (w 0x111c44f88ad1109 0x228c3078c8b0856 0x325231fc8a5063e 0x1cac56b8ced1636) (w 0x344c288850d1cf2 0x22b4645863f0f5e 0x37406983cd113e 0x10ac18f860f088e)) (q (w 0x344a31fc8a3114a 0x1c044d28c951ec6 0x37431f8809100e 0x227c456844701a6) (w 0x229418f860f0856 0x1e2a31fc3cd1146 0x325468985110a1a 0x1e244ce87010f4a)))))) (q (q (q (q (q (w 0xc7c30783cd0c7e 0x229444f88ad1146 0xebc60c85ae863f 0xf3676c85110a1a) (w 0x37d22d7c27f16b1 0x16e4518463f884a 0xbdc6038ed68f13 0x171460985a08f17)) (q (w 0x180c33088b10cae 0x22ac2b48c250aaa 0x1c8c50b87b70faa 0x202440188050d1e) (w 0x16e44648191060a 0x31d22d0c67d0bd2 0x12ec45188a702e6 0x102c4f589d719ce))) (q (q (w 0x1d7476a8f41096e 0x24b44a287d5107a 0x1fb43f981df1cea 0x19f42d0878b15aa) (w 0x227c456865d0d76 0x26142f4868d0b72 0x76444041df84f6 0x77c45888ab1146)) (q (w 0x22061ba8d3c8d1f 0x142c5a488230f11 0x16e444f88ad0a96 0x12dc13d89850bd2) (w 0x11247978789892e 0x18e417b8305114e 0x2bd468e87b50c66 0x17a44ce840b0ace)))) (q (q (q (w 0x16e44968985128a 0x159e2e28d908893 0xc7e22084c7063d 0x16843c587890eb9) (w 0xc7c45381730cfa 0x9ec22483450ace 0x26144a285e90816 0x11243a8832e8893)) (q (w 0x1a3c2f485ff107a 0x261445581df1162 0x9ec5d4444984f6 0x16864c285e90b72) (w 0x2294673842b19e9 0xbdc182886104ce 0x9ec44f88ad0662 0x269463e88a70b42))) (q (q (w 0x1f643ac893912ce 0x112431887db0f9e 0x9ec0ef88b10d1e 0x22ac4c285e90b72) (w 0x18240de859483bf 0x261474681de8893 0xc7c45341df84f6 0x197424784971302)) (q (w 0x1656289829a863f 0x16d42d0c1c10b1d 0x22a45c988ab1436 0x764167867d03be) (w 0x22a218fc083063e 0x26e436d45ff83be 0x1246744609927a 0x2bac3978ad7079a))))) (q (q (q (q (w 0xbdc14880c88d1f 0xcbc5a38da48f13 0x1a3c13681c7038a 0x144406980dd0c12) (w 0x10ac3778b311336 0x27e3c4809f098e 0x18264d28ded0799 0xcbc5a68757038a)) (q (w 0x18243ab41c584da 0x8c04f80168c13 0x1ebc3a387011892 0x2bac3978307079a) (w 0x1e2418f8ee30656 0x22b444f8083038a 0x1d4c1768608802f 0x22b400b809f8e9e))) (q (q (w 0x39200bc083113e 0x41c024804b0db6 0x12600080070216 0xb2c163804d1531) (w 0x12437b893b1272 0x9b4183820f0de6 0x273c771832f0656 0x25340e540498f12)) (q (w 0x18dc1368aeb0e2e 0xb2c1638ee3065e 0x1bfc49d89670eae 0x20c3c488ad0dee) (w 0x9fc13686e6838b 0x178c3b0887c8397 0xe2c1f78ad70c6e 0x26744a28c49058e)))) (q (q (q (w 0x1d3c3a8893b1be6 0x1e2444f81cb065e 0x71401181070216 0xc1c18f88ad0092) (w 0x3aca107c083060a 0xcba176c93b1272 0x83c176874f0396 0x714011810b0f12)) (q (w 0xc1418f88ad0092 0x136c1d741c58106 0xbb44a285ef07de 0x1d446f68abb1be6) (w 0x32419586370e9e 0x227c4568049038a 0x285423640498106 0xa6a0e2c42b0536))) (q (q (w 0x339c0c541cb8a16 0x248c17b8d950c16 0x3b8c19489cd0d66 0x19f43a988031022) (w 0x162440b86b28317 0x162c16586db0e8e 0x5cc03c420f8856 0xc7e26a8a5a80f3)) (q (w 0x11f21c5c189145d 0x3dc1be843d0b76 0xdcc454835906a2 0x1fc1d483ab10f6) (w 0x1f0c7448821084a 0x1acc40b88110eb2 0x218450d88670ba2 0x229432c848d0cfa)))))))) (q (q (q (q (q (w 0xeaa1bec0830092 0x16261ac84db80fa 0x20c34686bd0ce1 0x20e2e8865906fa) (w 0x77c45482cf1b31 0x383a041c083110e 0x299a0dac333036a 0x77e3278bf7006a)) (q (w 0x229c04180171149 0x124452401786fa 0x1e8c632891c8093 0x14443c68939133a) (w 0x5c24780488107 0x152c25b8ef4802f 0xcaa024c4910f0a 0x170417d437d860e))) (q (q (w 0x13c5a588a485f7 0x162e33187eb12ce 0x22ca2ddc513130d 0x22c4453809d0b16) (w 0x16ec459458b802e 0x5c45888a7013a 0x1d7443888a88c13 0x2514347c09d1166)) (q (w 0x229433187ed1b56 0x162c45184c70c12 0x5c458809d1166 0x5cc41e409d914e) (w 0x1a3c25b84d50a96 0x1fb44a2848b0a12 0x22c44c2809d0cc2 0x13e02788a3002e)))) (q (q (q (w 0x5c4588871161d 0x162c291804e8b17 0xbec2ff404f813a 0x12441a78f0b110e) (w 0x2614346809d083e 0x22c44c2868d119a 0x1bc431642fb802e 0x122c28481cd0b12)) (q (w 0xc452865b1cee 0x2c3c2ad82fb1146 0x5c45885ab1efe 0x37f477742fb813a) (w 0x261400b88b11436 0x2f6c24880788a13 0x25144b389fb030e 0x1fac027850b0eb2))) (q (q (w 0x3bbc5cf87f70fda 0x1aec28482fb0cc2 0x22c404e89850d1a 0xe242a6404f802e) (w 0x2f6c27881730f0a 0x13c04e81870d76 0x25143fb87590d1a 0x19843f589670fda)) (q (w 0x142c00b89fb1162 0xdc400b88b1173e 0x10e43eb4079809e 0x124454783d9115e) (w 0xdd445280031146 0x3dfc587837106da 0x13c04e80171162 0x1faa03cc98500f2))))) (q (q (q (q (w 0x286c6fe866703ea 0x13c1b080791156 0x33ba00bc0171162 0x1e61ea804f87ee) (w 0x2765c5895719dd 0x7d627184f319dd 0x23c2031c063074d 0x1d4c50b8661182e)) (q (w 0x1d245dc822c85f7 0xe2614882930516 0x174c1c485e9032d 0x23b460687bd03f2) (w 0xa44145863b1172 0x16e450389cd024e 0x23ca0fcc63704f6 0x7e4638832905f6))) (q (q (w 0x9ec2af87cb11ce 0x5c61f88eb0b72 0x1cc2b141f98516 0x10dc16f80ca85f7) (w 0x24c66782230f2e 0x21cc0b38099012e 0xd34171822285bf 0x2640b08097199e)) (q (w 0x586044808710e6 0x241a171cdd51c09 0x11ac2148e1d0cc6 0xb8a1c4ca170f1e) (w 0x142c0a483891022 0x50c16f816102da 0x4ec0b88087010a 0x149466742e38112)))) (q (w 0x3fc6a843898a3e 0xb8c2b1c8e90a13 0x5840b6838911ea 0x224043817105be) (w 0x58609d8143010a 0xb7e2948527199d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,67),(4,60479649857616),(5,207993875794555023565875363844),(7,1040455223477985427),(8,163),(9,119860593524869),(11,1474612),(12,119860593524871),(14,119860593524883),(15,123709823836305),(17,2293765),(19,138555177050236),(20,10920940892388331790341),(21,63145226128563981892316692146670911564),(23,1121522215592526022),(24,7674638256168252850309),(27,9187519001181854236820),(28,468400752277372945),(29,4787215711312213236697871265726632),(30,1607818055877165076),(32,340319257460493890709275695937201821098118),(33,990910679572848773),(34,69218235111852268344901765),(36,940902440125556081623372660861),(39,8043744301370278731862),(46,999908530361467015),(49,8560262135484091793543),(52,6235476935654773530676),(57,139102516093015),(60,8744738593318865789014),(65,849258907173776372392671240277),(70,9445872500154973249752),(71,9150598491985956544632),(78,633901772974213054394031931478),(79,11843372703555579994178),(91,15384953880132746117139),(93,6510272560),(94,609134811717862121814629720211),(98,1657384043412848681),(99,1040432680335081607),(100,491570),(106,96724396223269458797633542),(112,74659618942875494830776489),(123,118207298977924),(124,75263823593770421912248452),(125,1071984270166769830),(128,53332488454161),(130,1139536064345972893),(135,8449622214436684669076),(142,9224371956933029240979),(143,118210050556051),(144,1153045214564941969),(145,16040583354),(146,8302034751047588905117),(152,85837127758382136922685460),(153,972894631594926228),(154,1711436585126035509),(156,9076770979996205637767),(159,1121523316177952936),(160,62870636581021727692275848),(170,66527433646174),(176,564565040224641899018151108708),(189,9076798002144061571207),(190,8194856082979735404881305390972934),(191,218259904036963),(192,9798992004),(193,1121518367436087446),(194,175929981485122),(195,1720583986340667452),(196,1824004582758588422),(197,126941823222983885693927472),(203,32644834507279760959545349),(206,10773132750418941878276),(207,14094924821460815765542),(209,123709354033357),(216,810742502202318980),(217,1026915284316102788),(218,616564265711256720180036141224),(219,1067478468093321348),(225,10920940922624901677063),(226,37782842964560689658085424),(229,14966300759),(230,9076843046387410649286),(234,95668787273862),(235,126455515504774),(237,1040450275608510599),(239,574473397090852727759310225545),(240,9298280535365206507668),(241,1261034836450385940),(242,140754200223928),(243,139103724535895),(245,188024743452742),(248,616564265785079732420061331654),(250,9335065932723589333078),(252,7895913584220294242345),(254,2547732),(255,1121514519011033236),(256,8389599335),(257,2256099848174853617755014528079052105544536974698675126318),(263,549496885812584533),(264,138551150108828),(265,487302628465918862921509093492559708536876),(266,21475328017),(267,1711436585126027349),(268,487342837693925947103844233271058948071490),(270,136355080085689),(271,227056064118825),(272,226505905635415),(273,102266259734690),(275,13577299093589848334373),(278,4612163455517655900198),(280,175929175703597),(281,743151116342337544),(288,1139537164662710374),(290,55528894357545),(294,227056131301446),(295,9445872500154973225117),(298,130307430408364),(307,21475221545),(309,9335169523762027266236),(311,9298203974172413665476),(313,981902929958592674),(315,76170886956420413217358020),(316,335889),(322,66527433515093),(327,3557064723),(333,8389378135),(335,33551602609415338357899308),(343,77682819084262887344480413),(344,202317388120111),(348,27716952174),(351,136903627546793),(360,75566055071188231870718099),(363,20804247611),(365,4650222659586080175621638772194707298239266894),(367,1026943325017047140),(371,999894785526513806),(373,9076770979996205965462),(374,27716673606),(375,9224227824150620029085),(381,1139536058171293783),(390,517249969057433733453393728888890271940654),(393,1139514621721690274),(394,1139514621251829917),(396,27716960366),(399,68725181382685),(401,9187519004479382159494),(403,14094969865703426482224),(406,495455338007855152),(409,1121517267790217412),(410,1010270297069634516180458315824),(411,1013428677709635717),(412,32039670540121858879045636),(413,125908847091925),(414,887298196832829572),(415,896305396087570564),(416,950348591616016516),(417,124804368744580),(421,1769950940997263366),(422,1126021967331893405),(425,8080646798915438805127),(430,70126147137343278460076165),(431,1026937276964839556),(435,37782732347152691108692044),(436,1468229558850871302),(445,9076838540037728886919),(446,21475860509),(447,1333122667058069521),(448,4564091872093495685050651462860957),(450,56631157473327),(452,1026944425065545828),(453,262468980437398880948345544710),(457,76473118411300978417803400),(458,1585320401457348625),(461,981897982155833478),(471,15053020595190753755202),(473,923326993851793540),(475,4685803661178187157829537433280644),(476,932334193106534532),(478,1121518367436087494),(479,9224385468831423414429),(484,123709689569486),(486,123323420671528301392224322),(488,1076480171736342663),(491,1657391190574424109),(492,125909182669013),(496,66800826099900788803485832),(497,77380587539282836839481501),(504,936836693155217543),(506,47834460635189),(510,70126220951342823417462991),(515,1076487318427402390),(520,932341890627543176),(545,70126184012817578937352326),(548,13208337187768711372841),(549,138554371571901),(553,1914090322020401200),(560,1031445275242373267),(563,108202919607636519708975187),(570,563009333223718953),(573,999917878962077846),(575,633901773896590793775362253010),(576,123709488226454),(578,563009333223563293),(592,1531276106215890964),(594,126035128804232467466305562),(596,66527567872066),(597,7674638256168252833927),(598,53332488618004),(600,1153058410315161816),(601,4501501007125659033647),(606,32040334685963854337515540),(608,6510272597),(617,74961960997161203802169446),(621,8560262142083107987589),(623,2515281262251981731506388558430236),(640,343041848540563921151122663058858549821580),(641,1153058409375654104),(642,1135030266232471708),(643,1135030266232430748),(644,1026938922674978916),(653,262472306053458114634320543810),(661,4543789646985221830500938738106503),(665,544993833457786929),(669,9335178524913900683425),(671,1139547610023649437),(679,1914157400350056489),(680,841831266642862133021472489478),(684,1121520016703504534),(686,9224493560170953719986),(688,68725987065948),(689,1026903737027559510),(690,75264155693712196463362255),(691,1121523315238371524),(693,2535568626940742411793932958859284),(695,15385147558008749203492),(698,9335174023513430991036),(700,574473397201542190603923783812),(710,51510120439955355863794402822354968594),(711,549499634658893862),(714,8389402711),(715,1139547610023633044),(717,1878034033519509524),(718,1121531562716471480),(720,549499634658893865),(721,1711436586065436741),(723,3837377677626416898053),(724,2150190460839210870385627648663556),(727,175930249289745),(733,68727597703255),(746,13909408048608015351885),(749,229260254863442),(751,8121024606),(752,24093106279),(753,15385147574503235821645),(754,114859760175781556785586180),(761,1878069770264682532),(762,2941038),(763,307042076661112988414421516332),(768,138554371571884),(775,138546787311701),(778,131407009210574),(779,16040902830),(780,16040706222),(786,1585326998728441905),(790,1108009217821393103),(799,1013431976714764433),(810,991240),(818,4612149944718371233828),(822,60480186753118),(825,4058770141607484588068),(826,120960709206164),(832,74357498236005667501834391),(833,4259929635547814938896243699218873602640805954),(834,60479716868155),(844,8523409190731657134287),(845,1842126184927215622),(846,8389451824),(851,6936696433976968110220),(856,1914089222172966953),(864,19948751844240868136501252),(865,101716705206406),(866,1769950938648330244),(867,3449113),(868,23690330206),(869,1751958533056086060),(870,1823994134176776196),(871,2629652),(872,1842008532686258180),(873,76171514154727767931265193),(874,15385147558008749203476),(875,393236),(876,1769972931565568044),(877,47834460635174),(878,3547445),(879,1540287703718486023),(880,9335065928322052685958),(881,210014103593039),(882,972894630655205523),(884,12416516149),(885,3481873),(886,13023761630398553096200),(887,563003286044205141),(890,3350805),(893,846783027168961058541601914886),(895,3514649),(896,3547417),(897,1274554979637575684),(899,3318043),(900,3416349),(901,36875853429412795251048468),(902,136903627808903),(904,1391681012521992245),(905,61151425197416948986961718853830574121),(906,68723503702036),(908,1842018981268070406),(911,3449129),(912,3481897),(913,3547433),(914,14499618272979467206722),(915,14794766178158820032578),(916,1031448024021442708),(917,14942340130748496445506),(918,9335174023513430990996),(919,1842030525603495980),(921,56631359103055),(922,68725651447861),(923,9187519006127777194121),(924,1032535088612438157988750336020),(925,8449613206687674122437),(926,4706086072895540253909463344054357),(928,3449143),(931,3547447),(932,307041168527758110209454997532),(933,3350845),(934,8080646798916378140820),(940,3547457),(941,20737663086),(942,208915598712924),(943,1121522215592165524),(944,119688268305299409180672066),(945,20771337609745775837220521830676529156),(946,3252551),(948,3318087),(949,3318109),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1117016417612955768),(955,1121518367436087431),(956,756685010740740136),(957,105016045478050),(960,8121016361),(961,6641584539998488272936),(962,8302034749398522790045),(963,68725986992181),(964,1024059),(965,68726724976688),(967,3449175),(969,57181517570055),(971,1026900988382969956),(972,1040457423171911813),(973,1387177408666705956),(974,990910679572979859),(975,68727597760541),(976,7969952807730374058117),(979,9187478468785342161058),(981,2891897),(982,4026966045),(984,8389042205),(987,3449189),(988,8560320698774472671368),(989,127008962699430),(991,33249260523574189116170278),(994,3481959),(997,1026920227353051177),(998,1008886589873487968),(1001,1022435323047624836),(1002,3481969),(1006,1153045214430691535),(1007,657604719426961424),(1008,6510272553),(1009,140754200355032),(1010,262472608284849956900372332588),(1011,6490633545776819385620020783841321),(1012,66527433293872),(1015,3925075450783618377343316166826187305271738372),(1016,544993836008218653),(1020,8121041000),(1021,8389492796),(1023,923325895078453383),(1024,8449599696438547423365),(1029,1121523315976626344),(1030,24092926046),(1037,196819494412358),(1038,940872212699916620007507083305),(1041,2535576055185145854442073225543724),(1042,1108004270019092615),(1048,15436906723),(1050,8560262142083845914759),(1051,8302034753247350333585),(1052,68726389776454),(1056,68726255165481),(1063,262470492037476332793191866412),(1066,25233924199),(1068,15385147564608570695757),(1069,126035128867289459990233148),(1070,8560329700476303057032),(1071,11843372695856515293204),(1073,8188182578),(1074,37783433336941040001228877),(1076,563016480653590596),(1078,68727597342768),(1082,1720443784515035223),(1083,1603350193733673028),(1084,1031445275242807444),(1087,262463237486290336104581316612),(1088,8560329700476370165895),(1089,197370525311070),(1093,9445872513899271258316),(1100,13208422760010325221414),(1104,562164749188525324883451556671544005066818),(1115,16040706239),(1117,130307430326444),(1119,563016481123401820),(1121,828761848245551251),(1123,16979255381),(1124,208915598884909),(1125,626467786025530756280627101858),(1128,1116972980930379896),(1130,222122824515637),(1136,1540401502701559815),(1143,13209409045030117236743),(1149,9445746397716004733073),(1154,114860570999336725725626428),(1158,4706083583113257596556229586518148),(1162,17614319690372888063741565640026431525),(1164,118207634522244),(1167,2892057),(1168,6936804533563372576901),(1169,25636610142),(1170,188022797295701),(1171,8121073768),(1172,37783433363963737478234150),(1173,1040457422433755271),(1174,3416421),(1175,33249445004552116728627268),(1176,51682885550100),(1177,96717976684280812919078941),(1178,1387155418501308469),(1179,169330495422517),(1180,3383639),(1181,3383607),(1183,409620),(1184,434196),(1185,696373),(1186,3416445),(1187,4612172460519632535612),(1188,4612235516962065334364),(1189,68725315903517),(1190,25636585575),(1191,2810137),(1192,2539643),(1193,3383390),(1194,65894242622850079749456006),(1196,188022797295667),(1197,1657381843852976176),(1198,1130524467246309524),(1199,65894242622850078675615876),(1200,2539573),(1201,105015374364819),(1202,1531292598621872157),(1203,3383679),(1204,3137917),(1205,6936791021115222950025),(1206,6936791011218812985484),(1207,153937332379656),(1208,972894631594459269),(1209,972894631594729605),(1210,7748152847443435870651825453908012),(1211,37783433363966486458892368),(1212,8560118005444689322021),(1213,1139537714687090857),(1214,1153060609405583580),(1215,9076816019291618295955),(1217,1616852746614145104),(1220,1153058408100200617),(1221,1139536613564719249),(1222,616564265379197312453949431965),(1223,175925887311889),(1224,436900847076171858),(1225,549499634189058140),(1226,3547285),(1227,3121461),(1228,9150598490336890830968),(1230,3416405),(1231,1544801748974714930),(1232,3121273),(1233,5111754073825063181938631674200212),(1234,3514721),(1235,954848891298807869),(1236,6510329873),(1237,3726512548007385628713),(1238,1878030185027371028),(1239,1040450275608510614),(1240,3449173),(1241,22951977047),(1242,1860114204955779159),(1243,990910679573217485),(1245,122060287959175),(1246,1153058408301502633),(1247,3137857),(1248,8121024572),(1249,491573),(1250,21542354982),(1251,3355836454),(1252,1112492474403037332),(1253,990910679573176468),(1254,25636585519),(1255,21542658055),(1256,1724939137671037008),(1257,70126147164347284642439316),(1258,1044953874766020741),(1259,262470492037476332793191841836),(1260,3088533),(1261,846777897163399315),(1262,959370087072440467),(1263,574473397570477072627467960454),(1264,99516339626118),(1265,968383332164452484),(1266,15237506058024617959431),(1267,9187509991782569017477),(1268,1139528367697362984),(1270,139102651064525),(1271,9445872513898734067869),(1272,549698878387692531539994853516),(1273,25569468520),(1274,1044953874564694152),(1275,3416373),(1276,20871700574),(1278,127006948868228),(1279,1013430876934627488),(1280,1139547059529613432),(1281,1612356293543911494),(1282,1108004270019068039),(1283,3137584),(1284,1031448573777354916),(1285,3514709),(1286,8228220748206714683528),(1287,9445854497302006636713),(1288,9335065929974743072916),(1289,14094969864054427680815),(1291,3449209),(1292,8120664112),(1294,8121024560),(1295,8121024529),(1296,8302030245798761267240),(1297,8188182588),(1298,3383655),(1299,486445391383273513),(1300,25636380763),(1301,9335052421375286984858),(1302,990910679572783251),(1303,1819512527466643500),(1304,563010433540988976),(1305,1040432680804884615),(1306,207263780380679),(1307,21542944871),(1309,27716370470),(1310,4612235510911798231069),(1311,270245117452124180),(1312,51681073471508),(1313,1139540463332327612),(1314,32988906012692),(1315,4026966036),(1316,3557007380),(1317,434205),(1318,972894631258988692),(1319,21475328041),(1320,1860113647818055767),(1321,8449568153646822473861),(1322,70124486727690471911596168),(1323,3121463),(1324,4026941478),(1326,16040730798),(1327,468400752277372936),(1328,8449455563656137965702),(1329,207263780995100),(1330,210015110414430),(1331,1044961022799683748),(1332,3137879),(1333,4501469476429635403846),(1334,990912329042010308),(1335,6510272565),(1336,1711543788650840109),(1337,224857241894961),(1338,1657391190574424112),(1339,1121523315305259177),(1340,9298203974172413624516),(1341,76171071437359852419358856),(1342,4612235510914549719069),(1343,3984965147611575386129),(1344,8191210155471317213326),(1345,32040223973969267557703684),(1346,1116968032187777040),(1347,1540284404713799750),(1348,139102919516317),(1349,1139538264443338957),(1350,126455112474729),(1351,1040457422299537541),(1352,20804182054),(1353,13134545706772720951337),(1354,3514711),(1355,423386199231971366),(1357,32946955232168386186657838),(1358,1153045214564884685),(1359,188022797295635),(1360,188572754493532),(1361,208915598770268),(1363,1387199404939059250),(1364,53332622934076),(1365,423386197755600925),(1366,8389042196),(1367,499938592508919812),(1368,4612235510914550038581),(1369,1135033558257049705),(1370,1153058410315186389),(1371,2621481),(1373,68727664902204),(1374,563017030878797872),(1375,4026925064),(1376,1585328098240086065),(1377,1860114204955975767),(1378,15975357796126646812713),(1379,6198664521646495924264),(1380,1108005919353659542),(1382,127008694296791),(1383,1711436586065633372),(1384,98966516178965),(1385,1715922041267961924),(1387,1787965337157812228),(1388,8389361724),(1389,1711436586065690677),(1390,1139537157682937943),(1391,70125667467945921219993767),(1392,15385147574503101579341),(1393,1531305793096949828),(1394,8117526762517664342163),(1396,1711498158918287452),(1398,1013431426018943123),(1399,37783433354950489835978772),(1400,15200680126069894455316),(1401,4612172457770383466516),(1403,851279847053607069),(1404,9150242661430939549736),(1407,3984965147614998298672),(1408,14905446644798758191148),(1411,102770058244436240212721684),(1413,9076770979995400183955),(1416,1139547610023649464),(1417,123314344747336099095494722),(1419,70126110225840185393381574),(1420,1819512529882685493),(1422,1112516666678870180),(1423,9076798003793396162710),(1425,11438089342065709998306),(1427,47834259308564),(1428,123709689569413),(1429,1585320401457291293),(1430,77380587498748243787415740),(1432,50583239802900),(1433,3375152),(1434,1711436586065502237),(1435,6510313489),(1436,1711436586065633340),(1437,8117553784115428565140),(1438,999887088206897294),(1439,9076798001593970114695),(1440,175929175973948),(1441,846844682385747892728970231812),(1443,3763487110841554223108),(1445,210015110307927),(1446,393254),(1447,1153058410315161825),(1448,1013430876867526816),(1450,4026925076),(1451,972895731307806868),(1452,175930249445405),(1453,13134568226422339821604),(1456,13208364209916567248966),(1457,7707625171273014369665196663136302),(1458,210014909030494),(1459,1139547610023633080),(1460,1121523316177813670),(1461,3121509),(1463,1121522216397611177),(1464,8560262141533351903367),(1465,1121531562515169464),(1468,16040648878),(1469,33551491928950896100589612),(1476,13208422760010325221446),(1478,9445746394417134698656),(1479,77379554476576516559077533),(1480,6936804533563708219540),(1481,1121523316177961144),(1482,563017031751532604),(1485,1720550987703746607),(1487,68727597760606),(1488,1044953874766004359),(1489,126458065182804),(1490,1035945576267300947),(1491,9076843046387410083975),(1493,1022420481855627428),(1494,1022418282630906004),(1497,76471347307691621823561876),(1498,1012738319093439253098075930628),(1500,262463237744544753136515039236),(1501,7382745136),(1502,13208364209916567396390),(1503,8560329700476370092167),(1504,66497856797758229383905413),(1505,208915598639164),(1506,1071978770998018193),(1507,32040297760945562395926534),(1509,8560262141533553721480),(1510,1117019159479001129),(1511,25636610158),(1512,3088432),(1513,991279),(1514,1135033560404377661),(1515,851279296895164548),(1516,1026937271394050132),(1517,98966516506685),(1518,13134969048988400787554),(1519,6308946005),(1521,1153045214095073440),(1523,7563957791726800871560),(1524,1153060607123431581),(1525,25636356155),(1526,8389304373),(1527,3383349),(1528,8302021240249244057760),(1529,1062977070777917636),(1532,210014908588079),(1534,50583239688212),(1536,8302025743848468381841),(1537,53332622516241),(1540,77380587620352029118365877),(1541,262474421489161483201370275844),(1543,991273),(1544,66526963810396),(1546,76472122102460217629556876),(1547,139104932913377),(1548,15053020599039849799746),(1549,1026943867054383189),(1550,13577299091390624178253),(1551,153934379589637),(1553,16644513833),(1554,13577366648683569217577),(1556,8744801644812892143752),(1557,3023129),(1558,968371786755506323),(1559,175930249388061),(1560,118209647976595),(1561,3547144),(1563,67076719624284),(1564,29058629673),(1566,9335174024612069245012),(1567,6913040425),(1568,6510305365),(1569,7674638256169058181253),(1570,56631627259945),(1571,74357719601440902301991080),(1572,2539539),(1573,1531305792627163204),(1574,136354743525417),(1575,1531277205727518788),(1576,990910129817165981),(1577,193520556793941),(1579,8117540287063797440669),(1580,130307430523052),(1581,53332622876701),(1582,2539603),(1583,13134568224770857705508),(1584,9335065929974743187652),(1585,59152755433121046056936128967443071012),(1586,193520556744781),(1588,1139529467276443853),(1589,8117540287063797440645),(1590,1117015317564457080),(1591,1024053),(1592,68726255222832),(1593,968383331761438748),(1596,2891870),(1597,886463599641382996314285588558),(1598,1585335794821406800),(1600,208915598712892),(1601,9335034403677772824780),(1602,136354743656489),(1605,208915598639163),(1606,9150431836806961201300),(1608,1117010915222388856),(1610,18790817799),(1611,8818588621107260407944),(1613,127008492937429),(1615,1108007568553975958),(1616,462804790350093481308189430282135533568004),(1617,20804149295),(1618,1711543788650594349),(1619,126035128849273411609469005),(1621,76171514222283412079026345),(1622,153937332477957),(1624,1153060606586691772),(1626,66527432966152),(1627,8121024520),(1628,13134568226422474448964),(1629,13134550210374026240036),(1631,77380587498732848476881044),(1633,3137574),(1634,130857387729111),(1635,2621629),(1636,1720568579890094159),(1638,108312969494662),(1639,1026940575633997924),(1640,10920940921525859852293),(1641,127008023158934),(1643,10367538570177045381128),(1646,25636487227),(1647,21475860533),(1648,7969952820925654245509),(1649,8412683654554367066212),(1651,2535563671855448907461402672087084),(1653,21475860539),(1655,981902380337037398),(1656,8188051516),(1657,20871856222),(1659,491540),(1660,1139540462862303419),(1661,3579091739247865643028),(1662,74961370777932934717407352),(1663,6510272582),(1664,257522057164172478927826354196),(1665,8560329700476840444040),(1667,14942340134597927993410),(1669,126459139006569),(1670,1121517267924459668),(1671,71637415128356456358346950),(1674,1139511872942481555),(1676,13209309965838315200559),(1677,436900846270316552),(1680,74357498236005667501834374),(1681,15385071003414905503812),(1682,8389402653),(1683,4624854909797813294788254985568404),(1685,11275468849),(1687,7859209291242790887558),(1688,1661881595122647120),(1689,118211795656837),(1690,1044953874564259973),(1692,1108004270019068111),(1695,8560262141533486194824),(1696,70126110225840184721735812),(1697,770089),(1698,9076770979996205891625),(1699,1468220762757849127),(1701,574473397422916649530787659940),(1702,8560118005450527875111),(1703,76170886956420411942215844),(1705,1116985074618474583),(1706,9187586560124268249257),(1709,9445872500154771898583),(1710,25636380751),(1713,4612172464368661545008),(1714,9335174032859279851704),(1715,12683968532),(1716,28723593326),(1718,125355600846953),(1719,1657384043480358929),(1720,486445940870971409),(1721,25636429918),(1722,118761685311583),(1724,9445872501804106473676),(1727,1121526065091354820),(1728,1121523316177084485),(1729,9076770979996407218326),(1730,6678478045741919027240),(1731,7859128219301800099880),(1733,1121527164602982497),(1734,1044953874766004295),(1738,309517049860838085356178350126),(1739,9187523510829667180641),(1740,136904567349432),(1741,1031445275444158674),(1742,1031448024491663570),(1745,18858000422),(1747,1603340847884836900),(1748,68725987041367),(1749,8389599342),(1751,16040706225),(1752,175930249486384),(1753,193520556802065),(1755,1121523316177625223),(1756,68726389440553),(1757,991285),(1758,16040730801),(1759,169328817643540),(1763,990910679573217413),(1764,1153060607593439420),(1765,68725181480989),(1766,8389304349),(1767,7268863942938726662278),(1768,9445746396616224645215),(1769,1531277205324726301),(1770,23019135063),(1771,118761685901447),(1772,68726389440560),(1773,563010433071169628),(1776,843817),(1777,29058834461),(1778,756690505009790997),(1779,76473265944715673285705885),(1780,125908511531156),(1781,66527232188501),(1783,990910679572783237),(1784,123709689569415),(1786,8302034753247350751377),(1787,1121527164602982598),(1789,15906668685),(1791,4564057206446336809721012212007047),(1792,1130525566757953671),(1793,1071984270166999255),(1794,210029672931415),(1795,1031443076219551892),(1796,9335047913926496157736),(1800,1139529467276009619),(1801,24092491814),(1802,188022998655063),(1803,8560329700476840345736),(1806,1121517267790217364),(1807,70125593703468927250366550),(1808,1062977070777933988),(1809,13134550210374361784388),(1811,66498779337645340180627590),(1812,991252),(1813,15101255815),(1814,1031448024491663508),(1816,188031454339154),(1818,153934379515921),(1819,2891796),(1820,7010555477762455486575),(1821,1031443076219043987),(1822,1612345848116297775),(1823,950360688592978068),(1825,1657381842846081063),(1827,127008962683044),(1829,999917878961578119),(1830,9335169515514951745656),(1832,25636577390),(1834,262472003526792244406432153644),(1835,66527567560748),(1836,1022438075987951764),(1837,32038969464750270773895174),(1838,12876304794493026664514),(1839,262463237744553761983627837444),(1840,56631627595814),(1841,193520556679197),(1842,1044962114592628775),(1843,1008926177124515936),(1844,262470492037476332790507159556),(1847,7969952822025636069509),(1848,13577299091390355341329),(1849,2150173130585465956269840052797468),(1850,1697924136976580687),(1852,119687567288493311217205314),(1853,8744770122914773704864),(1854,8117526774614708363397),(1855,1062975421309026341),(1857,1139534415614607388),(1858,1819512527667970077),(1859,170431214952489),(1860,2621457),(1861,25636610151),(1862,68726389776432),(1864,1139533859148005463),(1865,1450105),(1866,3547189),(1867,9335083926778918805640),(1868,1044962113653235732),(1869,3137589),(1870,8412679167448890220630),(1872,95668787273879),(1873,1121531562246471849),(1876,1112492474403037348),(1877,1139531116745236676),(1879,8560262142083107987601),(1880,1139547610023395497),(1882,25300754502),(1883,10773132750418941878293),(1884,1842030525804879918),(1885,1044961022799421573),(1886,8389451829),(1887,7382769751),(1888,468430991934406697),(1889,208915598770236),(1891,6913007703),(1892,1711436585126035507),(1893,1720442134777831503),(1894,1531292598890307652),(1895,10920940921525658525704),(1897,1472735356159115308),(1898,1657384043480219689),(1901,1711436585125765173),(1902,2150175605558518084890695901233196),(1903,3689691126247949647876),(1904,210015110357086),(1906,8560118009301034123409),(1909,208915598762037),(1910,136904701550776),(1911,68727597809768),(1913,208915598770235),(1915,1031444175731146949),(1916,227056332455986),(1917,25636356143),(1923,1035947774888738918),(1926,1139532766214004893),(1928,981897982156013608),(1929,810742502202318983),(1930,3407892),(1931,15200572009439448866836),(1934,1819512527668027438),(1936,756690507694317608),(1937,1008905279020638229),(1938,1026919677798555669),(1939,9445746397716005167311),(1940,66527366406229),(1941,13134644787616005259300),(1942,1040457421158785193),(1944,15237474528977861886031),(1947,810733704968315012),(1948,463918595878305799),(1949,1932095923027591238),(1951,13577272069241694453807),(1955,1116978477548609557),(1956,1008892084881104917),(1958,633901773896604304574244364498),(1963,1121523316176773159),(1965,153935184994309),(1967,93997893635188841955999764),(1970,3023169),(1971,13208337187768913027151),(1975,1026943868463816800),(1976,981899629007347752),(1981,29061521518),(1982,210013633863767),(1986,53332153114644),(1989,871606505633623526136498110493),(1990,1139540462795194525),(1992,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8e17d85bb1211 0x333c1bd8ec71201 0x193c21b84390682 0xb8c4838e1d0c8a) (w 0xe2447a82df11d2 0x256406442e390e6 0x1e1217dcdd50a26 0xbc417d88f5084a)) (q (w 0x25c17181690ac6 0x5240b082dd064a 0x2240b881430276 0x294204413b810a) (w 0x96412f8065014b 0x3fc00c816f06f2 0x2b940a787970236 0x25c09d808502e2))) (q (q (w 0x5a20a1c08905be 0xb7c0a1813d0a12 0x25c042808902e2 0x24242ca88f4827b) (w 0x38e20a1c4fd09e2 0x58605d8ebf04ca 0x23d2171c41d1bfd 0x14c02f82e302c2)) (q (w 0x2b943cb801902ae 0x4ec0b880970286 0x55e08d8089010a 0x2c2052c0570149) (w 0x94c052806507ee 0x55c0b7825904be 0x53c3cb811b0032 0x2240b8814315ca)))) (q (q (q (w 0x23a404b813b010a 0x13a459d4143827a 0x28c02a826282af 0x25c0ae81590a56) (w 0x13f42ca89088147 0x23a4051814f02b3 0x100c1c488f5027a 0x5c409d8157199e)) (q (w 0x2b92051c1430112 0x23d4051879702b2 0x4f447481430712 0x4ec042808902e2) (w 0x23a408f8ce28147 0x47e08c81690b2a 0x47c16f859511d1 0x13f4278890911ea))) (q (q (w 0x28c1118119029e 0x264042808710e6 0x5c409d8157199e 0x29bc47440a38112) (w 0x4661c482df11ea 0x4dc044817102da 0x1e5c04980f1002e 0x47e04280a301d2)) (q (w 0xb7c47a80bb11d1 0x124c483413b8712 0x205c47a854b1ca2 0x10243a380bb0c06) (w 0x3fc667896111d2 0x4ec0b4805d069a 0x29c129822305d2 0x514044817104ca))))) (q (q (q (q (w 0x24c0788017026e 0x21405180e90f2e 0x29e0438873023e 0x205c702842511e9) (w 0x5043a28747152a 0x3fc029896111d2 0x5c09b817102d2 0x3a43cb809301e2)) (q (w 0x46405380850146 0x22405180f1002e 0x231c37789088147 0x23d416f88e90a16) (w 0x28c46d80890712 0xa640a482ee814f 0x88c3cb868b023a 0x26404b8093199e))) (q (q (w 0x214044808710e6 0xb8c60d4119814e 0x1e5c07f805311d2 0x46c08b8223199e) (w 0x4640b68a8102de 0x224043817110e6 0x29c05188db010a 0x3fc26088e88233)) (q (w 0xfdc20e806511ea 0x96412980a50162 0x19643982230246 0x39543b281c706d1) (w 0x29c4165877308da 0x1d1c4a28ae10f1e 0x205c40788110eb2 0x145c20486030d66)))) (q (q (q (w 0x23d433e829b083a 0x231c21584c11212 0x17417380ff11d2 0xf9c032821b05aa) (w 0x17602388c11206 0x241c27284970a95 0x109426088f50006 0x130447a80a702e2)) (q (w 0x22466780a311b6 0x46c0b480ff11d2 0x2240b8805d199e 0x46405380a311b6) (w 0xb34693405d810e 0x125c2a58149057a 0x1e5c0618f25084a 0x23d40018907010a))) (q (q (w 0x3aba032c8e90982 0x109424b88930ba2 0x19f446089030b1a 0xc48388c71212) (w 0xb1c14884c111ea 0x3f447480651ebe 0x2d459e811702d2 0x2304481805d0f2e)) (q (w 0x28c1af88db02e2 0x17605380850112 0xb9406581450969 0x88c3cb843f05d2) (w 0x25c049815b199e 0x46402e815f0132 0x21c0448085014e 0x1e1c484405d90e6)))))) (q (q (q (q (q (w 0xefc275806591ea 0x88c16e82e902a2 0x25c02e817110e6 0x2bb4032408582ca) (w 0x236c073801709d6 0x27344eb409381d2 0x28e49186b307e6 0x23a442785191249)) (q (w 0xca433189070ab2 0x20443ac8a170f1e 0x240c49a80a3102e 0x13443c388f51182) (w 0x19ec17887110e6a 0x28ac16881511212 0x126404282250126 0x45c02e8171199e))) (q (q (w 0x236c05f81650132 0x216073801701d2 0x88c121839707c9 0x152c3bd82dd0166) (w 0x24e576842302a2 0x3052052c787002d 0x23d40528909062a 0x39c46d80850126)) (q (w 0x1740b8887301d2 0x59404b8099022e 0x259c5a588e8810b 0x2f0c4b187fd185a) (w 0x13ec3c388da8127 0x24c47a40a791ea 0xc5425b8aed1212 0x2140a5814d05e2)))) (q (q (q (w 0x5c44398099012e 0x333a042c11700ba 0x129c05783d307f2 0x21cc0a5814d0ef6) (w 0x140446388e88127 0x5a402e838905be 0x2422065c8db02e2 0x13d427f88f5014a)) (q (w 0x5a404981470196 0x29646d817100ba 0x346c47a84230711 0x2a405780670816) (w 0x39c05281510ef6 0x142c04980cd01d2 0x5c4439808502d2 0x2bb2042c11700ba))) (q (q (w 0xbec47a4093883a 0x23a417880af0126 0x3f435389f1029a 0x2140af81630172) (w 0x45c02e817110e6 0x24e17882fa810b 0x2bb404c852502d9 0x534474809311ea)) (q (w 0x1740b880b901fa 0x333a049c085022e 0x5ac2538aed014e 0x242457b80170132) (w 0x45c0b38097062a 0x23a2052c87302e2 0x23d429180a78536 0x53407488db0f0e))))) (q (q (q (q (w 0xc5400b8909014a 0x59c285809715ee 0x5c4439809302d6 0x24e042811700ba) (w 0x236c57684ff00c9 0x5c0748099199e 0x52c0b58167094e 0x24c353815112da)) (q (w 0x1740b88117010a 0x333c20e83f080cb 0x2160b984e509ea 0x27c4055807b0f2d) (w 0x26402e841d015e 0x13d41c484e5199e 0x174042887302e6 0x2165018b6480bb))) (q (q (w 0x2392049c29310fd 0x111a052c8f30c1e 0x3a40c040a9898e 0x3bc4b840cb81de) (w 0x264431a8c368233 0x38ac0c0411d8a26 0x48e28f83be823f 0x45c64f86471859)) (q (w 0x60209bc0fd01d2 0x10d44dd81370232 0x13b44e54137890e 0x4f63a38c5c8277) (w 0x5063318de30fed 0x10220a1c9f31d85 0x4ea0a2c36b0a42 0xcc1dc413b8922)))) (q (q (q (w 0x52606f88dc828f 0x35fa0a5cadd11d5 0x391c1aa82b71346 0x24d20a6cb930b7e) (w 0x123c052415185e6 0x56621f855c82af 0x356a0adc48f1c2d 0x166a0aec6b9091a)) (q (w 0x57e55e87510c6e 0x2b6a0b0c27b149e 0x1ae447341638c6e 0x9c47f416583ce) (w 0x5ae46388e682d3 0x23520b6caa108dd 0x28b40c0416f9a0e 0x193c340421b9bde))) (q (q (w 0xddc290869908f6 0x90e182872e844b 0x21120b1c1630551 0xaf2129c843118e) (w 0x1b441e6425995ee 0x98e27e8d0c84bf 0x26aa14cc7cb002d 0x23ca168c28d05e6)) (q (w 0xa743c142dd9082 0x33412c8de485c7 0xb9632789ae84b3 0xc8c12e8055192d) (w 0x3092174c55b16d2 0x348c3a842ef84f6 0xc9635c8502862b 0x12dc2058d0f0d59))))))) (q (q (q (q (q (q (w 0xa5c07582c0869b 0xa2c0ca8d0086bf 0x118c07982ce8713 0x10d4244845a877f) (w 0xfc602586fa87cb 0x27a1fbc5ef1d91 0x17bc427409f800a 0x100e13a86971916)) (q (w 0x3ec20ec3d10751 0x1dc0e88423874e 0x60221fc21b06ea 0x12661318e1101de) (w 0x3534548450183b6 0x1ebc3ac8747065e 0xbf414f45038a6e 0x1d1c49c8b42853f))) (q (q (w 0x1ada284c8090ffa 0x14ae23c850b1d36 0xdc424780fb0c06 0x5ac46c45598cae) (w 0x293c42d875082d7 0x311c5bc82e88abb 0x158e2df855b0cae 0x14518860d1039)) (q (w 0xb2a2c4c5b904f6 0x162e00282c70126 0x6400e80f71905 0x3de27984ef0026) (w 0x365a279c2f118e1 0x12540a6458d8aaa 0x166e21b874c829b 0x202a2ddcba7177d)))) (q (q (q (w 0x2da2172c48f05ca 0x103c48a45d38706 0x2a6c31986310ad2 0x1f5451486b517d6) (w 0x18343058967125a 0x1d3c3a887550bb2 0x9ec002832f1776 0x182627e88448bff)) (q (w 0x29dc405864f1a89 0x14d2323c65706e2 0x224463c8531069a 0x1f8c35c831b0c8e) (w 0x142c324813f0b8a 0x29dc405864f08f2 0x20ea09fc65706e2 0x350c448888d18b6))) (q (q (w 0x193c23c850b027e 0x195c53b880b06e2 0x2b0209fc7e30d72 0x3afc05d834d98f2) (w 0xa5c0ac46478a26 0x184c64181810d0e 0x3aec2b18a8b1b6e 0x171453b855b1b16)) (q (w 0x1f8c35c813f02d6 0x56432387ca82b3 0x1ae409f89e902d6 0xeca09fc7e314ee) (w 0xe6a0accd350ffe 0xba46fb439b8032 0x33445dc42e98b8a 0x1d1c3918c49058a))))) (q (q (q (q (w 0x7e4404878b060a 0x16242f485b918e2 0xc7c42288ed000a 0x180c59141f984f6) (w 0x1d3c49d89670d66 0x7e4474855b156e 0x29dc46b888f0cfa 0x4fc05286570b8a)) (q (w 0xcbc176874e83f3 0x27521d9c27b06c2 0x72c09245639652 0x158c0c08df1162e) (w 0x45c2e281730236 0x59c45b80fa822f 0x14c02880550aca 0x17142b18d411be2))) (q (q (w 0x349c279806480a3 0x1444f083430102 0x45c09185631a82 0x1924328864f02e6) (w 0x29dc1d982e903e2 0x171435e81f9014a 0x9ec00b813f0fc6 0x1dc40cb809280a3)) (q (w 0x62c2f485b9045a 0x269c42688490856 0x19f40028307060a 0xc7c424406584f6) (w 0x15540328c7111b6 0x171453b82e903e2 0x5c0fc813f014a 0x2d8a032c05104f6)))) (q (q (q (w 0x259c4a282c7139a 0xca43a787511276 0x71208bc67d000a 0x45c18389a7109a) (w 0x145c28c806506c2 0x1413d80510536 0x5c0fc813f014a 0xdb4174856480a3)) (q (w 0x31245a340658832 0x1b1c3a08023139e 0x207c0c581c51d12 0x13942a584251a56) (w 0x5cc09280651e22 0x142c28c894b1076 0x14444b888d17be 0x29dc00285870d7a))) (q (q (w 0x7e409f80a50fc6 0xba458b4051802e 0x32b42f240658b8a 0x1d3c3fe86f70e8e) (w 0x10ac23682ed0f2a 0x59e656858a8237 0x36bc30c8261015d 0x1b0c12d80ae8317)) (q (w 0x2040c580fb1d42 0xea403283dd00a6 0x14f42a085630ace 0x11e435e8acd044a) (w 0x202c1b882e50c9e 0x1f8c53b813f00a2 0x5c32b85c50cee 0x6045f8801880a3)))))) (q (q (q (q (q (w 0x14e429e85410f3a 0x2d32032c9730346 0x151c17340af9a56 0x1540e9805b0752) (w 0x206202dc37500be 0x1d646958e8916b2 0x19f421286b3102e 0x19f418c86f6827f)) (q (w 0xea403381030317 0x16c07d8603027e 0x138422e80cd01e2 0x1940d183750032) (w 0x14460b802714ee 0x16e00b85c50fc6 0x6043ce84e10039 0x1444b981a300b6))) (q (q (w 0x30bc424405b802e 0x1d644a2875d1126 0x752032c817101e 0x26e07d84090136) (w 0x1aca09fc3071445 0x180c032c67d00ca 0x12dc29c84f10136 0x29dc0c080810f3a)) (q (w 0x305c0a680270fc6 0xdb42e284190752 0x12dc27880648137 0x33408140658c06) (w 0x180c0c5806508ba 0x19c04d805501f6 0x16c20c836d0752 0x305c0a6802712e6)))) (q (q (q (w 0x5c53b80510b8a 0xdc079834080b7 0x193c2e286570b76 0x37c44aa40658872) (w 0x4a04dc41f0832 0xd0419184ed06da 0x10e404d85bb00ca 0x4402d864f086e)) (q (w 0x171400b8a770cae 0x13e435e405b80a2 0xd04191836d0026 0x10dc32787e314ee) (w 0xe9a032c0110872 0x257a0c5c375174e 0x62c03240138026 0x195c2e2864f08a2))) (q (q (w 0x117c0088d2e80cb 0x65e008833e8317 0x71653b8cff1d39 0x74e42385e90909) (w 0x7140b4889111ea 0x65c00e84e709d2 0xdd40c5834f06aa 0x29dc1b0836d06e2)) (q (w 0x62e0328973096e 0x139c27481d302d1 0x24b42b64197896e 0x16e40c6832f0ea2) (w 0x141c351835f04f6 0xc8c2aa83450fc6 0x65c00e818b002a 0x29dc448835511ea))))) (q (q (q (q (w 0x1f8a0e2c6e5069e 0x7160e284fd0d7a 0x1f2c44780fd05c9 0x74e372835514ee) (w 0x4720fccf211139 0x26d41104225896e 0x12dc2e281c503a6 0xf4c03a8426838b)) (q (w 0x56a0e9c3a1074e 0x14c25380fb083a 0x1de41728c9b0272 0x29dc17487cb111e) (w 0x8942e2865712e6 0x16c0e2818b00ca 0x2ba09cc01700a2 0x106c1fd80fb0372))) (q (q (w 0x8862e283d30032 0x13f40bcc179080d 0x15400c80fb0d7a 0x22041d4834f00a6) (w 0x8862e282210742 0x139c0cb814d11e9 0x4e444887cd0442 0x1944b9818b038a)) (q (w 0x14400b87e314ee 0x17a42ae406580b6 0x4e644883070b72 0x15542f38315065d) (w 0x734356827b0b72 0x211c09c81690d0e 0xad407888f506ea 0x11741a28355067a)))) (q (q (q (w 0xeec21b8a6d12e6 0x171433b886f0f3a 0x4e653b88910cae 0x17e029805f0845) (w 0x3c400c888102f1 0x116c22e834f07a2 0x195c2d280fb0c9e 0x17e2e2813900be)) (q (w 0x27d400c885d015d 0x171402f81b900aa 0x25ca02fc13914ee 0x17c19187cd0c9e) (w 0xefa02fc79d14ee 0xdd402f40af86ae 0x19dc057879d0f9a 0x17e53b86570b8a))) (q (q (w 0x167a09cc0cd1d31 0x118c327843707a2 0x4e43e5414d88ba 0x3a64412888e8273) (w 0x33415b8e470272 0x195c33b8a77029a 0x3a6444741398b8a 0x53475f87ca829b)) (q (w 0xb9407d860314ee 0xdc0298055019a 0x29dc09c802f0752 0xc8a017c05f0b8a) (w 0x2bc3ce802f0686 0x29dc32b85c50cee 0x1943ce80af13fa 0x171433b805100b6)))))))) (q (q (q (q (q (q (q (w 0xbe00b8a770cae 0xde33e813f1089 0x31ac07980431c7d 0x16e13d811680a3) (w 0x24202fc3071089 0x19605880ab046e 0x24638e89450b11 0x24c5dc85091de5)) (q (w 0x85c37d4093800a 0x1bdc4a288591272 0x24c06981090df2 0x10ac76781ed037e) (w 0x17b45ad40938b4e 0x13941cd40ab83ba 0xe6a057c4f515da 0x182c0044117803a))) (q (q (w 0x4fe6328e688273 0x1f9a0a6ccad192a 0x337435b832f04e2 0x1bdc37f89670eae) (w 0xfcc28d4179800a 0xb2c7ab846c8317 0x205c40887470f1e 0x4f440b41978d66)) (q (w 0x180c33e86b3032e 0x1b4c00b413d8c1e 0xd8408d4197805e 0x65c448813d1bee) (w 0x125c46c860f11f2 0x125c473816b005e 0x46e017848f005e 0x4f631e863510c5)))) (q (q (q (w 0xba0cbc5c7141d 0x1f6c38941c5891e 0x1db43c48ac50f2a 0x9ec21580050e32) (w 0x44c05b41cd80d6 0x2b5c382878d0526 0x12fc3b087270df6 0x2de215800509a2)) (q (w 0x2bc457981dd1475 0x3bcc05b41138ad6 0x1f541778ed507da 0x1bec3c68791128a) (w 0x73408984d1097e 0x2442d3809300d6 0x10ac2f485b904f6 0x23d447c85871122))) (q (q (w 0x1ae473860f1296 0x13441a38ad3159d 0x2d1c06e84a08123 0x3124165804d178e) (w 0x200c3a382ed1362 0x1aa049c8090ffa 0x195c0b585c51956 0x125c0e2811b002e)) (q (w 0x125c46c406b805e 0x65a035c02f00d6 0x125403540b78cae 0x64009406b805e) (w 0x5c2478e9c8027 0x1aa00cc06b005e 0x32ac00b41138b2a 0x1ac29685c70cae))))) (q (q (q (q (w 0x19f46b4411b8d1a 0x73624788ec832f 0xac64a8cad0671 0x1d443a989450d8e) (w 0x114c3d4402b865e 0x776632840f0bde 0x7b60028c950d35 0x362c3018a0b032d)) (q (w 0x44c08d806b0032 0x9ec0ee802a832f 0x157c247888f032e 0x46c00c8d8b0c06) (w 0xbc08981cd00d6 0x65e247888e8057 0x46c0cb81bf0595 0x6fe017873f0226))) (q (q (w 0x77606980dd1941 0x99c51742218152 0x8b63018cdc844b 0x8b41128189020d) (w 0x282c40382170be2 0x1be440781bf0442 0x362c2af80050ea2 0x65c0e6806b0032)) (q (w 0xeb401781130236 0x85a0dfc02b085a 0x26744a28c4f1b02 0x64035802b037e) (w 0x3482015c1130236 0x8920dfc0470706 0x8860028bb9138a 0xb54111825d0ba5)))) (q (q (q (w 0x3740df81890442 0x1114226863d085e 0x35fc2bf8345035a 0x1432b85e70be2) (w 0x16fc2ad8011002e 0x26740cb81cd1b16 0x1ac089811b0032 0x46e4a28aa3005e)) (q (w 0x103408d87a518f9 0x235a015c06b0056 0xaa08dc495091e 0xbc089811b098e) (w 0x18844ba402b80d6 0xcbc6ae827504da 0x146298c650a6e 0x44e40787a50ea2))) (q (q (w 0x6262e385bf0031 0x15420dfc6c90a61 0x32546568c651dbe 0x24ec36389a51892) (w 0x1d3c3a987570a2a 0x9ec301832f1776 0x640cb855f1b16 0x231c0e68113133a)) (q (w 0x1ac015844102ae 0x73c52a4221805e 0x111c31e893e844b 0x8941898b91019a) (w 0x2cdc414822100fe 0x443378113133a 0x231c00b8189039a 0xbc015844102ae)))))) (q (q (q (q (q (w 0x8820c4c06b038a 0x2de00b8189016e 0xbc05b811d0235 0x7b458940b780d6) (w 0x9ec0bc8bbb0a2a 0x65c2628d8b0c06 0x191c0e6811b0032 0x1ac05b802f000a)) (q (w 0xe4c1cb8f2c8033 0x36bc12a86ac823b 0x6842d280fb0c92 0x7440638a3306ea) (w 0xc6c68a89210302 0x12dc32b848f04a6 0x2dc035811b0992 0x171c1668495023a))) (q (q (w 0x191c00c8017005e 0x12540ab401980d6 0xbc015801900d7 0x6406f81fc8033) (w 0x79c08d802b92c2 0x752017c019053a 0x184c5b481f31e26 0x2de00c829d07fe)) (q (w 0x31e27584ff022d 0x6e4285834d138d 0x193c2ac852b08f2 0x195c2e2837103e2) (w 0x79c46b855f0516 0x4760178019053a 0xf946e381db0679 0x55e0178011086a)))) (q (q (q (w 0x74410281b71f19 0x37bc10d807f087e 0x223c41485c709fa 0x9940ab827b04fe) (w 0xa2c52c89c705e2 0x157c00c829d03ce 0x55e27e802f1c22 0x29120bcc02f0fc5)) (q (w 0x95c486418985e6 0xdd41d480fb14ba 0x37bc167818100ee 0x55c0dc85c51dda) (w 0xbc7088019053a 0x47608e855f09fa 0x55e27384f9022d 0x2f720d0ca4b1089))) (q (q (w 0xe9c2aa861d0c3e 0x7dc70187b3138e 0x142c30189530372 0x326c2958559059e) (w 0x292c63985c51dda 0x10d414586570b0e 0x79c017811d0342 0x210a0d0c019053a)) (q (w 0x4740d081b79496 0x68661e811d8032 0x10d45258501108d 0x6840bc86b902ca) (w 0xbc00c829d023a 0x1f341db8ef6823b 0x55c4958a8f07ca 0x16fc5c983fd059e))))) (q (q (q (q (w 0x59447a84350ab6 0x6414e81790d72 0x620b2c02f0022 0x3344a041799496) (w 0x23a40bc884904c6 0x5e600c829d03ce 0x2dc755815b19dd 0x391c1aa8a8b0e6e)) (q (w 0x156c00c829d03ce 0x25ec0178b930b7e 0x5e45c98d8b059e 0xbc00c829d02ca) (w 0x79c30a88d6816f 0x23646c58019053a 0x236c01785bf064a 0x2da20adc11d016e))) (q (q (w 0x56c1bb83fb15be 0xc9446c82cf1b16 0x235c46d85bf1726 0xa740f3811d016e) (w 0x62017c02f0032 0x1af4015c02f0056 0x1e1c46b402f8fc6 0x47674a8794816f)) (q (w 0x56e47383f511b1 0x399a05bc0b711cd 0x31bc00c41658a4e 0xbe015802f004e) (w 0xda43b3834b1559 0x161c236846b07de 0xac017806b000a 0x47600c811d0032)))) (q (q (q (w 0x19f443a858d0edd 0x11b43c68a95102a 0x125c2e2828b02b6 0xbc035848f092a) (w 0x4720adc0190056 0x2da08ec15b009a 0x1ac2478495092e 0x2de00c802b005e)) (q (w 0x176c08484d107e1 0xa7406f84470942 0x144c46c4179933a 0x1d1437f8a9502f2) (w 0x4741648a970e7e 0xa2c2c380b702b6 0x1ac24a84970032 0x236200cc02b005e))) (q (q (w 0x6405b842b0b2a 0xbc0358495092e 0x38dc63e40198056 0x38d448f8db28057) (w 0x1ae4cb8dbe805f 0x27c52740b78d26 0x1ff43ae409f8602 0xb3400b411d896e)) (q (w 0x5e64b48c8082b7 0x1eb442541a19dc2 0x5c00c8ebd17b6 0x1e743ef41c5804e) (w 0x275403f8077104e 0x249423883610752 0x18147448037027a 0x20443c788170eb2))))))) (q (q (q (q (q (q (w 0x240201bc67d0d6a 0x251401b8bd51902 0x14f429c86b5101e 0x7144de8b6f057e) (w 0x174428580190cfa 0x3a3201bc027092e 0x17a47308da712f2 0x716770880f125a)) (q (w 0x73616685d10a16 0x29c0e6829b11d5 0x6400b8b6f057e 0x5e449140a78a16) (w 0x18c41e28b7a839b 0xc040e641d58c56 0x37c39488dc839b 0x3af438a8901019a))) (q (q (w 0x640538301039a 0xde01b80270a16 0x20a40ba85250139 0x1adc40b87591d12) (w 0x27628588eb0c0a 0x2582053c4ef08fd 0x29c46e81cd93f2 0x191432c809d118e)) (q (w 0x26f433880170c82 0xdc35c85d1092e 0x3a2a01bc50b0032 0x1d743fe809d92ce) (w 0x31ec3b28760814f 0x1a1410141db87de 0x155c0e284670a2e 0x3d9c2598bbd0372)))) (q (q (q (w 0x203c49685e10b5a 0x181435988130faa 0x7c616681ed8cfa 0x9ca046c6b90119) (w 0x230a0f9c7a709c2 0x9a0fbc2cd01d6 0x93c12941fd97da 0x1ae433886591496)) (q (w 0x125c2e8803703fa 0x80e00281ec83fb 0x80c481820f00d1 0x12dc4ff40698cfa) (w 0x24c0928f070eba 0x212c28c81730246 0x24044a580910536 0x19f421580691216))) (q (q (w 0x16b42f081da80d3 0x155c05386051072 0x23a447688eb038a 0x9c320864500d2) (w 0xafc7588ea3000a 0x7f400b82cd16de 0x125c2e880370032 0x236c0f6802680d3)) (q (w 0x17441668b6f1d62 0x24e00c88dd116a 0x5a442186b9049d 0x125c2968c6f1496) (w 0x19c2049c093002e 0x3af401341c58d72 0x196415f8017038a 0x1a446e809311ae))))) (q (q (q (q (w 0x125c2e880370032 0x68c00881f280d3 0x2022049c435077a 0x106402481db9d2a) (w 0x5c27684e1022e 0x822024c069006e 0x8ec03281d7050e 0x373c0fb83870422)) (q (w 0x1e8469783b908be 0x174400c8049059a 0x13c4008868d092e 0x45c200836f0832) (w 0x12603484ed09c2 0x5c032c30115b1 0x125c0248545137a 0xbc456c4049896e))) (q (q (w 0x5c16689dd03af 0x275403b83b900ca 0x12dc00885d10752 0x114426d818083db) (w 0x7b41b780490872 0x13b427081170832 0x1262e88069092e 0x5c22e80cd1559)) (q (w 0x1dc0c0879d0872 0x10e404d41ed80fa 0xd541ec8d9d0756 0x19f451b832a83e7) (w 0x7dc59c890083ef 0x19f41958751128a 0x17c0f8884883fb 0x7f45ea830717b6)))) (q (q (q (w 0x1a3400285d10032 0x24c24b81ed03e6 0x2632049c0110ba2 0x5a0f6c5d1059a) (w 0x24c0f681f198de 0xdc03484970092 0x2a7479381168093 0x23635c84ef011a)) (q (w 0x14b4034804902d2 0x20d201bc497006e 0x2282024c1171be2 0x2b3c4bb87fd081e) (w 0x155c30285e90b5a 0x260c34140698cfa 0x3b2c03484cb0a5e 0x19f42d685571dc2))) (q (q (w 0x235a034c6050bd2 0x196475f80939286 0x307434141ed8ce2 0x259c3ea8d5d03fb) (w 0x357463d4203944a 0x83e30287c9102e 0x153420f851d1e21 0x8465f1848b0aa6)) (q (w 0x1172110ca8d1ddd 0x89634384e70082 0xb5c3a481c901a9 0x2584165826d04ea) (w 0x1d1c380832f0656 0x11440f422d8eb2 0x3a2441d82cf00ce 0x35433b83590216)))))) (q (q (q (q (q (w 0x71c2d586ff0e9e 0x164c3a2893b0392 0x18dc31982c70b32 0x224c11688170d66) (w 0x3f43bc85f51036 0x19641b088971112 0x2254302806108e6 0x10d431640458032)) (q (w 0xed46bc42378cb2 0x9562588892849f 0x1a603489690eb9 0x1c0451287af0431) (w 0x340212dc6050dee 0xc2130c3490336 0x10f41a0861704ae 0x14a469c8bc50132))) (q (q (w 0x3dc442b8f1104e6 0x93e273824e8063 0x264a131cd9b1115 0xf6478842678c6a) (w 0x226c6b6841f0832 0x71c0e4838a84e3 0xafe001888c850f 0x1de2166cde5020d)) (q (w 0x34cc4dd847b01fa 0x26ec3bc42cf890e 0xae630282b885ab 0x13b43bc879d0361) (w 0x15f453c80350bfa 0xd54723855b0756 0x16ac6b68a8d04e2 0x11ea172c4911136)))) (q (q (q (w 0x89c2b442e781fa 0xa1444742278bda 0x279444a42e9911a 0x1a4400c86230c36) (w 0x11bc331852f1136 0x251449c87f503d6 0xbbe37c86f70dfe 0x39429783011729)) (q (w 0x24e41be81eb08de 0xa143fb87eb0eb2 0x225400c889b0cc6 0x41c00386f50f26) (w 0x225c60c804b05de 0x28d433142f39112 0x264218ac0191136 0x10ac263846d0106))) (q (q (w 0x1c44b830701ca 0x25140f58692800f 0xcc43a787511272 0x20c18080068107) (w 0x306437a82ef020e 0x16b444b88891b52 0x188c3138315112a 0xbcc08540078096)) (q (w 0x41b28da905de 0x32dc6d482f28097 0x12c44a80191136 0x6444d404b8002) (w 0xd943318083912a 0x42c37f82ef0fea 0x6000804b000e 0x3c4453583511b19))))) (q (q (q (q (w 0x152c4ff851f0cfa 0xafc44d40078b96 0x1de2025c4970922 0x10d40998e6f1616) (w 0x7ae6b685de81cb 0x292c41d42bf9bd2 0xbbe6c380e9002e 0x3940198a0d1e21)) (q (w 0x2d5c5858a050ef2 0x396243843508f2 0x129c0728459057d 0x121c21a84790a16) (w 0x39419d81ea81cb 0x10d424384790a16 0x371c05c82d481cb 0x7ae21a848708ba))) (q (q (w 0x13bc41d87f11121 0x225c23b81eb09fa 0x1814110889d151a 0x7ae072865b112a) (w 0x7ac23d850b02a9 0x39432d8895151a 0x3dec3f540e5890e 0x7e46e541558fee)) (q (w 0x226a0f5c68d1076 0x3c400b42bf8cc6 0x1a340fc830101e3 0x181400c889485ab) (w 0x1a412a42f38d76 0x225444b88890d7a 0x1964232852d0032 0x2274247888d098e)))) (q (q (q (w 0x1b543a88cde84ab 0x3341a783e5096e 0x122421a813305aa 0x1d3c4b38ee0862b) (w 0x3cc07c850b0656 0x4cc16a8315002e 0x215c12a8489086a 0x3e600c8895113a)) (q (w 0x95606682d519ed 0xcaa18ac4951499 0x227412a831503f2 0x33c60589048633) (w 0x225c41d81f9099e 0x6444a8da90782 0xc5407c888f113a 0x251436381070046))) (q (q (w 0x1d3c3a887531272 0xc5644e82550632 0x24e43d1800118f9 0x302c73c8ad708da) (w 0x36a44c880dd01a6 0xf0444b88891662 0x131c2158019112a 0x223c18a888d113a)) (q (w 0x3e14447400181f2 0xbac2938f1081a7 0xc566c281ea81f3 0xde418a431981fe) (w 0x2b24788852908f6 0x22743c380170632 0x60a18ac6590002 0x3e621a865901f2))))))))) (q (q (q (q (q (q (q (q (w 0x3e407f8d8703e1 0x227418a888d0002 0x34c12a888c81f3 0x65c07c40d3819a) (w 0x34e44e80d308ca 0x322c14383f70591 0x1d643a38945194a 0x225c44487af0f4a)) (q (w 0x31942638019112a 0x2ff41e1802a81f3 0x251a015c4c701f2 0x227207cc40f0bde) (w 0x330c359402b8056 0xc143978b7b038e 0x158428a8ad9075e 0x22243c4867d1882))) (q (q (w 0x131c00c8895112e 0xae44e888d0056 0x129c0f8c5291e21 0x9cc061897e84ab) (w 0x60c3bb83bd0ef2 0x20c412a865910ae 0x7fc6868de906ae 0x34c00080190056)) (q (w 0xae14b80168003 0x223c00c8ec71129 0x1a5a069c0010187 0x1c044a287af0c4a) (w 0x7fe5aa81070df2 0x18ba12ac5251e21 0x12a214bc60d17f2 0x82218ac8df116a)))) (q (q (q (w 0x5a191c205056e 0xaec00b4317862e 0xaf615e80168577 0x5a160c2c1002d) (w 0xa7407a42c38586 0x3b6076801681eb 0x5a073c0e7002d 0xad400b40eb81d6)) (q (w 0x3ce0798016856b 0x5a15bc2b7002d 0x25ac00b41a7834e 0xa5614a8016864b) (w 0x5a188c311002d 0x6b400b41a98352 0x6be0d78016835b 0xc820d8c29d0361))) (q (q (w 0xacc00b4321853a 0xc6e18d80168567 0x5a194c9ef002d 0x2bdc00b4331941e) (w 0xc4e18980168673 0x5a19ecbab002d 0x30c400b433f975a 0xd2e60480168693)) (q (w 0x5a1a6cc8d002d 0x32fc00b436992e6 0xdde628801686db 0x5a1bccd33002d) (w 0x2fa400b43839c4e 0xe2e6978016870f 0x5a1c9ce7d002d 0xa74791439b9d52))))) (q (q (q (q (w 0xed614e8ad08767 0x5a1dbc9db002d 0x3aec00b43b99392 0x79e14e81e68777) (w 0x5a1dfcbb3002d 0xa7479b43d19d2e 0xabe157801687bb 0x2f5a1f6c79d002d)) (q (w 0x1b9400b43ef853a 0xfce4ee801687e3 0x5a1fac9df002d 0xa7401d43f793a6) (w 0xd4e14e83528077 0x5a1fec9e1002d 0x294c00b43ff94c2 0x6d614e81b48803))) (q (q (w 0x5a0efc29d03bd 0x41400b44079c7e 0xd7e1af8016820b 0x15e212cc259002d) (w 0x14400b429d853a 0x102662b801680a3 0x5a167c2cf002d 0xc8c00b43198632)) (q (w 0x238c00c88dc802f 0x10762ad87988647 0x108e2ab860518f5 0x19f4359818b1245) (w 0x1fac4b38326884f 0x45a193c7f30faa 0x160a216c4e909f6 0x2a9c703442f9cb2)))) (q (q (q (w 0x19f451e443f94ce 0x11464a1811a889b 0x191463484fd1115 0x114433881ed0c82) (w 0x211401b85d111ce 0x157c5138a4b111e 0x2f2c0ab41ed8c0a 0x282419980e103f6)) (q (w 0x191432185cb06aa 0x71c13689c681c3 0x19e4070809288a7 0x114447485cb0ce2) (w 0x3a1a049cebd11e6 0x24c447854f0e86 0x25f2049c8e90b96 0x114446b867109fa))) (q (q (w 0x179c42285d11286 0x31140f68a4b111e 0x24e75e88f30126 0x38619188c711d5) (w 0x7b603a8ce111a1 0x16ba233ca4f1135 0x217c527446f8ea2 0x11ce18580d708e3)) (q (w 0x275a1e4c4190791 0x251410b8ce7194e 0x122c68144198bd2 0x9fc0af821488ef) (w 0xc44160415f8602 0xd2408f447f852a 0x2e3c4cc85528943 0x23e5f1848b011e)))))) (q (q (q (q (q (w 0x17041d0837507e9 0x381a253c3f10ab6 0x15c1c583f50c9e 0x15e1f883a10756) (w 0x90a1d0c33f0b01 0x664332424385ee 0x132c07c41998612 0x121c0998c6c81f3)) (q (w 0x1132099c8f1086a 0x87c3d144a98516 0x20cc669890f072a 0xe8c57c81ed00a6) (w 0x3ac1bc88d106e6 0x27b41e9891b0952 0x12dc28588f1090e 0x87e4788c6d08b2))) (q (q (w 0x58a099c8510266 0x21420b1c9f7128a 0x68a19bc8d1066e 0x10400e41a3886a) (w 0x3d4240847b0036 0x122c3208dc707ba 0x249a00dc1a3086a 0x6c58f40418c0a)) (q (w 0x2e4240801d0a3a 0x68c245801507da 0x122c6e381808037 0x6e00d8e2b086a) (w 0x3a42458def023d 0x30425a401b8036 0x122c00d845c8183 0x342c45f401b886a)))) (q (q (q (w 0x244448789010bd2 0x7407e8480823f 0x7600d84ed09c2 0x108c66e82271da5) (w 0x28944b387b70faa 0x12cc3fe8803100a 0x18142ab85ad0eba 0x7b404041a38cfa)) (q (w 0xe8c2e78e4b0066 0x241c1aa8e0704ee 0x1194489891b0346 0x51a040c3e7086a) (w 0x381c0a3c3a31c96 0x51a0d1c43506aa 0x342c493414788b2 0x47c00881a30102))) (q (q (w 0x60402c81450c06 0x68c0a3845f06ae 0x148434c862d0c86 0xf2413982370902) (w 0x10d42458011022e 0x13b427084ef096e 0x1faa00dc01d0036 0x294418a401d9586)) (q (w 0x1fac46b82b911ba 0x12dc56c40598cc6 0x180c6d5408185e2 0x16418a8bd9198a) (w 0x16cc777414591ba 0x5160a285871746 0x33120a3c8c70c1d 0x18dc51141a38c2a))))) (q (q (q (q (w 0x4c429b40c98192 0x275c38384cd022a 0x328c62485151d0a 0x1bdc384893b12a6) (w 0x41c18182f50df2 0x33445c88ed19ee 0x265440b8a290f5e 0x45606686d7108a)) (q (w 0xb5c31e80a90e91 0x267449d82c71946 0x1b5c11486f90dee 0x3c446b8cf7020e) (w 0x4c609388ed019a 0x117c01f823f0361 0x190c3228b1d0afa 0xbfc30488f2807f))) (q (q (w 0x63451f42298602 0x11c44794237911e 0xd542e585850d3e 0x8dc46b8229096e) (w 0xfc338888f019a 0xd540da82290236 0x110a01fc8d70b96 0xa743af800d006a)) (q (w 0x172c08d8019007e 0x78201fc8d706aa 0x19c42be869f07be 0x381c23186450c9e) (w 0x46c46b83550b96 0x23cc02f8ad8846f 0x15f422d869f096e 0x167433c86430c8a)))) (q (q (q (w 0x3c41aa85cb0236 0x11d213bc8d7046e 0x12dc34f88f300be 0x193c33885e708b6) (w 0xadc5338b1d0b0a 0x46c11b80f104ee 0x17e46b83550b96 0x23cc114806b0269)) (q (w 0x179c22d84b70d3e 0x2c742c2864f0ce2 0xd542e5811b14ce 0xf4c027406b91ae) (w 0x110c1d583a706a6 0xfc33b801903f6 0x1ac46b8355007f 0x1e42be404f819a))) (q (q (w 0x7ec32783ab074e 0x13c0da8a6d0666 0xd5433b80cd00d6 0xfc231404f91ae) (w 0x235c1aa804f0ebe 0x56c02f888e807f 0x275a01fc677007e 0x6a42c2404f9992)) (q (w 0x5e4745405f8b9e 0x18dc709889880d7 0x1f1444c40798b1e 0x2a4430287430b1e) (w 0x6d6263806882f3 0x246a0fdc37d1075 0x1d420b0c89b02c2 0x3cfa114c98f0ade))))))) (q (q (q (q (q (q (w 0x34c4317423784d2 0x4a13bc6050a26 0x2522009c439086e 0x38ea14ec67d0a26) (w 0x70452f40e981d2 0x5457c827b0b6a 0x244c04f401580ce 0x27c0808a84813f)) (q (w 0x12dc27e891b0602 0x3bc00a88d0813f 0x23f404f84611cb2 0xd54243849111e2) (w 0x11c200ac55b121e 0x13f448d809f8602 0x116c0668af9096e 0x540748e070232))) (q (q (w 0x8a200ac3550c9e 0x11d441985e71cfe 0x173c1c8889b03da 0x246c53c8301073a) (w 0xd5425b84fb09fa 0x40a080c0e9002a 0x243c14581c11b46 0x1dc57c81df0b82)) (q (w 0x118c10d8801019a 0xd54074810108b6 0x13f453c410180ce 0x76457c846109f6) (w 0x15f401a823f0362 0x54080839f14ce 0x112c192401586aa 0xd32080c35500be)))) (q (q (q (w 0x161208cc5730896 0x9ec2da81190466 0x156c48781011136 0x13ec27e8a790233) (w 0x19c1aa84610056 0x77e1cf801501e2 0x13f453c86510231 0x3c4033835509f6)) (q (w 0x29fa08cc39f002a 0x1694419890f0b6a 0x1540c685e715f2 0x15f41dd864500ea) (w 0x396443c83f514ce 0xe3c47e81df0232 0xd540088491073e 0x9da02ac01501e2))) (q (q (w 0x7b413d8833082a 0xe741c8889b121e 0x29e408085ab0b82 0x13f4329864f11fa) (w 0x381c52684b709e2 0x23c402a80e908c6 0xd5400a80f11bd2 0x293c10a8a84802b)) (q (w 0x43437f875705fe 0x54428806701ae 0xd7c1788abe80ab 0x1f40d4827f15f2) (w 0x406033889b150a 0x38d4050812b1b65 0x1d5c36386eb134a 0x105413d87530eaa))))) (q (q (q (q (w 0x4a43768db28233 0x282094c415025a 0xbc37e812f0dd6 0x46410a8129021a) (w 0x1fba017c27b082a 0xb4c1f940a19cc6 0x3254050411983b2 0x1b1c4d28c1f021a)) (q (w 0xbc452787530eae 0x1d446880b50232 0x404017883300f6 0x19c48988cf0882) (w 0xbe02a801510a2 0xdac726844d1235 0x121c145821f08f6 0xd541f880b911e2))) (q (q (w 0x121c19d801510a2 0x15601788f11bd2 0x1540c081331c95 0x37a419d84870066) (w 0xbe00a802f11e2 0x9f40e08cd70205 0x1d448785ab1066 0x2be40c084a700ae)) (q (w 0x44066803301ea 0x124400a806706aa 0xbc47e83d90792 0x35c18586d48067) (w 0x112c06282c10fa2 0x1c6a02ac5830bce 0x1540c6837f013a 0x226c0f6883304fa)))) (q (q (q (w 0x17042e78391121e 0x194c3278a790b56 0x38b4703891b096e 0xd54019810f1422) (w 0xf24248801510a2 0xce01788fd07b2 0x12dc06b86d508dd 0x318448d830b08b6)) (q (w 0xfc400a88510872 0x23f424883550066 0x11c45424055805e 0x116c25b80d700aa) (w 0x10e4630891b0616 0xcc1f8801510a2 0xbc47e849106aa 0x398c06787ee802b))) (q (q (w 0x1bdc3d18107183e 0xde40758180805f 0x378444d40339bd2 0x15c25385cf121e) (w 0x4424883d90792 0x10a4593405586aa 0x1ee231845b019a 0x1e541788c391135)) (q (w 0x101c23682bd0352 0x2863298429089e 0x14343ab87af1f15 0x24c442886ff0e02) (w 0x21e406680f1020e 0x244c46787330142 0x15447e833b11e2 0xd541ba890f00f6)))))) (q (q (q (q (q (w 0x1ee1b0833b11e2 0x396421c838d07e9 0x1ec1c5838308c6 0x2f3203dc3550022) (w 0x179c76a831306f6 0x15f42058a79022e 0xd5400883a50f72 0x293c3aa87d5002a)) (q (w 0x70448740a185e2 0x2842d585c103d2 0x9ec52787530e3e 0x6a446882f11136) (w 0x101c20082bd031a 0x193c21c8437089e 0x28603d86450ca6 0x246c267830703fd))) (q (q (w 0x2d647e857704d6 0xa240e08a3b005d 0x244c46780b50576 0x226c13d8d6711fa) (w 0x17042e7802f921e 0x15419d88f10882 0x11c0788851019a 0xe4c43c80eb11a2)) (q (w 0xf5453d40b586aa 0x354c1aa805f07a2 0xd5405080b5074a 0x23c402a88fd002a) (w 0x2142050c07b0676 0x17042e78047005e 0xe9c46880cd01e2 0x2841f8846300a2)))) (q (q (q (w 0x110419d88f100f6 0xbe02a801506aa 0x14602a87e111f9 0x3c4428821f1375) (w 0x23c46f484870066 0xbc02a88fd00a2 0xf441ef8a7a80a3 0x14444d85cf00be)) (q (w 0xbe00a8355005e 0x3cc22a806311a1 0x8e4160835f002e 0x5e1ef86010896) (w 0x3cc22a8b7111a1 0x1a9472682c106be 0x17c5048651002e 0x541aa85cf0352))) (q (q (w 0x144c3028dda802f 0x156169802e80a3 0x233c25e4017802e 0x2144723890f1226) (w 0xbc06680f1056e 0x17e00b833b11e2 0x396402a81a91411 0x15600b835500be)) (q (w 0x23f4248821d03e5 0x44017801700aa 0xc040b04017802a 0xec2fc85e71236) (w 0x1ac43aa402f819a 0x179c17f827b08ce 0x60419b80430b06 0x10e4017801306de))))) (q (q (q (q (w 0x5c6ce8e2d0c9e 0x226c2e0890f0746 0xf2424883ab0b9e 0xd5400a88fd07b2) (w 0x2144239891a805f 0xbc25b84f109de 0xf241d585cf1136 0xd5447e849107b2)) (q (w 0x2e22017c017002a 0xee34b86950c36 0x10e0838c951f21 0x23c4243836b074d) (w 0x29e42ad890f00a2 0x246c017801506aa 0x15627d842d096e 0x1444788c6d026d))) (q (q (w 0x13ec02a85c1121e 0x14625b891b005e 0x5c02884a910a1 0x246a028c91b005e) (w 0x10c1e64055853a 0x24e438087a300bf 0x226c2148a870f2a 0x604077835d10f2)) (q (w 0x154267885108c2 0x1ee42f3836106ea 0x156c2e08a790afa 0x5448988cf06aa) (w 0xcec47880171236 0x2ed202ac02f00a2 0x1e8a031c043129e 0x18c1e683af1e62)))) (q (q (q (w 0x214407788790852 0x233c26784cb0976 0xcec478891b1226 0x154487802f00a2) (w 0x18e01080171136 0x1e6c18482371cbd 0x1b742b787d5192a 0x1ebc3d287a90e02)) (q (w 0xa3c2da83cd1832 0x1bf439081c280f7 0x1e92050c0430da2 0x18c05083cd0be6) (w 0x16d448988cf0042 0xa3c02a890f1136 0xcec478891b005e 0x2ac2010c01700a2))) (q (q (w 0x246c25d867f0a1a 0x14419d88f1005e 0x3d6c03d4063802e 0x17cc37c407b8086) (w 0x246c48988cf00f6 0xbc028833b11e2 0x154487889b002e 0x9a4397407b80c6)) (q (w 0xab40f7879b0612 0x36c03789f70e42 0x10c36886f90dfa 0x2d8423440a1851e) (w 0x181c1b18939144a 0xebc3d180b58a22 0x60402380a1079a 0x133c265885108c2)))))))) (q (q (q (q (q (w 0x233c010806300f6 0x23c4017891b1226 0x16d400b80510676 0x8602a890f1136) (w 0x1a5c57f82a503c5 0x30641d784cb0bde 0xb64381811080c7 0x129434a8a7d153e)) (q (w 0x10c425d867f0a1a 0x325402180b500c6 0x1e8c38089451272 0x64c2da87af0f4a) (w 0xec2d486d480c7 0x243c29b840f0602 0xee4a289131b52 0xaa42f380cd085d))) (q (q (w 0x11aa03dc28d1db6 0x112411b86390a5e 0xbe403d40a18b6a 0x1f5401d80a10e5e) (w 0x27dc4a28939144a 0x10c37c86f70dfa 0x63c0c98063079a 0x226c2da8021031a)) (q (w 0x5c48988cf06aa 0x154487802f1236 0x86028833b11e2 0x5c48d89f70e71) (w 0x396406680210b9e 0x33478a805106aa 0x840c68a091cb2 0x97a010c05106aa)))) (q (q (q (w 0xee37f89a50046 0xa3c01d874512c1 0x1cfc06689ac8077 0x72421482c910f2) (w 0x84145803b1e72 0x5c48d8913119e 0x23c402a890f005e 0x40a010c0510676)) (q (w 0x1c413e862f1856 0x243c44d88330c0a 0x17042e7840b0836 0xdac1d383a30b56) (w 0xcec24380cd1c9a 0x8400a83551bd2 0xee20d8116802b 0x79c4878ec7005d))) (q (q (w 0x8400b801511e2 0x1fdc3ac81fa802b 0x34c44d802f8cc6 0x14b40938891113a) (w 0x1460a38ac68087 0x2d6434a867f0805 0x2274444889703f2 0x5dc60040559076)) (q (w 0x12dc02a406389e2 0x1cc03181751802 0x25143fb875907ce 0x6c44786610fda) (w 0x1d642d7883a80ab 0x223c02886610fee 0x18e02a881f0036 0xd1479583551125))))) (q (q (q (q (w 0xb541a68463031a 0x197410a886d05e2 0x1fb449687f70eb2 0x152a028c0510cc2) (w 0x34ac028407b8792 0x15440f806309e2 0x2e82028c01b111e 0xb946b6827106aa)) (q (w 0x6c44780730cba 0x14602880558b56 0x288409d801308b9 0x14402a866113b2) (w 0x6b416040518922 0x198c2208a6280ab 0x14444880730086 0x8ac675804e8087))) (q (q (w 0x2e6c50c84cb0976 0x19f41808bc315b6 0x1fac4b387f70eb2 0x13e33187f5134a) (w 0x13a031c52703e1 0x1444488889112e 0x223c27d8376809f 0x9cc16740518086)) (q (w 0x223c42b805100c6 0xdda028c04f0086 0x10c447805109d2 0x1d641be404f809e) (w 0x13c01740518fee 0xdac072402f9342 0x223c017889d1c12 0xbbc3bc404f8086)))) (q (q (q (w 0x19d46e380631376 0x22742438c69009e 0x10c4478435005e 0x45c1128478805f) (w 0x31a469c8a0500c6 0x1964244843510ae 0x2242021c02f1136 0x226c02180010036)) (q (w 0x148c4484001805e 0x640fb88948087 0x1022027c02f1136 0x26c2a5406389e2) (w 0x13c451681730812 0xb540fc83010b36 0x226c2498857009e 0x1522027c68d005e))) (q (q (w 0x234013409b8792 0xbc44d8493009e 0x226c00080c2809f 0x13c046c891005e) (w 0x22441e48056809f 0xd547558ec7039a 0x6444a88570b96 0x13c2858001111e)) (w 0x286017889b092a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118211795550248),(1,8120885333),(2,67),(3,186344840991359768994928734849620777411365039845818408),(4,60479649857616),(5,207993875794555023565875363844),(7,1040455223477985427),(8,163),(9,117112150016204),(10,136354811519096),(11,1117018615964434484),(12,2040039),(13,15101255893),(14,1697984618370637911),(15,123709823836305),(16,1135043460908884088),(17,2293765),(19,138555177050236),(20,10920940892388331790341),(21,12013690932),(23,117109263638568),(24,334876068777182413059631867426199879860264),(25,1031442526463115316),(27,16711950505),(28,468400752277372945),(29,119860794851473),(30,1607818055877165076),(31,616568497062346369871525888084),(32,8121024615),(33,1004420925678682152),(34,75263565267271056190570536),(36,70125999554385141145075847),(37,1013429224444977192),(39,122060086247464),(40,25301065757),(42,8449455560357066211380),(43,574473397201542205998965735476),(44,117661972242516),(45,562999436679544873),(46,8412728729034286047332),(47,7140101464690230811781161137119273),(49,8302007727800892760116),(50,8389361717),(52,309517050156049052476931489858),(53,68726389776444),(57,139102516093015),(60,60480119693350),(61,8302034753247485034656),(64,14832607357),(65,92367030632488),(66,14094924818162213699654),(70,123159597875240),(71,77380403053824951515848824),(72,4612235513112969232461),(73,9445854479701162770485),(77,9445746397716005208280),(78,27716984935),(79,563000534513295380),(80,1139536614101680168),(81,7748189990480908060372143360655404),(82,138552828133500),(83,68726389776476),(84,12544348973407935283220),(85,881444743768972747298807537673),(87,123709890871453),(91,4612235516959581970452),(93,6510272560),(94,609134811717862121814629720211),(96,75566055071195379098902675),(99,139103053660317),(100,901180),(101,117108525670534),(105,1135044006570106920),(106,96724396223269458797633542),(112,9335088446873300566118),(115,86321663205428),(116,1031443076219117715),(117,117107988783156),(118,86321663090740),(120,117108525670452),(121,117107988668468),(122,702643465285042229),(123,1139534415615705294),(124,68725986926652),(125,1071984270166769830),(130,1139536064345776180),(137,1873555725612712021),(138,963856092164268118),(139,14631420108),(141,136903760986196),(142,226514227404901),(143,9298276032316340748380),(144,1153045214564941969),(145,1126023616599310493),(146,8302034751047588905117),(152,7895913610609311793204),(154,1711436585126035509),(155,122060220833949),(156,53332622835791),(157,123709353992340),(158,901203),(159,58488181990141857073435361134482866180),(160,8120868893),(161,563016481123401788),(162,116556622143572),(163,8322211925),(164,1035944469373296661),(165,1139537163924217958),(166,58491711151697928975909271040224993298),(168,169330495414325),(170,3088494),(171,139103053717710),(172,574469467786570378860645466257),(173,136901614182452),(174,1139547610023682263),(175,563009330606145553),(177,15385147566804842225684),(178,8265145765950108827744),(179,11438242391875406626857),(180,138555176222816),(181,1139533865390080096),(182,436900847076171846),(183,96717976715815356159508533),(188,57181517291558),(189,9076798002144061571207),(190,8194856082979735404881305390972934),(191,218259904036963),(192,9798992004),(193,1121518367436087446),(194,175929981485122),(195,1720583986340667452),(196,32439150198804),(197,274854728797776962301364633666),(203,1121515615501860904),(204,563006585048571949),(206,10773132750418941878276),(207,14094924821460815765542),(208,563006585048907836),(209,127008962699470),(211,92919806599220),(212,125905424130100),(215,125905155432500),(216,774711505958502453),(217,1026915284316102788),(218,309517050156049052476528828482),(219,116558702215221),(223,60479649857628),(226,9335174032859749687512),(229,14966300759),(230,6912983093),(233,574471886228748638149097848967),(234,61146678563865985976694842920517632044),(235,12684599388),(237,3121205),(238,56494725384532895667503592563737272326),(240,9298280535365206507668),(242,140754200223928),(243,139103723774005),(245,756690507694514216),(250,9335065932723589333078),(252,1134999475543580712),(254,34897455415694465272689880874883252403447223926850),(256,8389599335),(257,578548647392205315295559533102956842500162),(263,130576016263947002168746070),(264,77379554481079563276517416),(265,487302628465918862921509093492559708536876),(266,21475328017),(267,1711436585126027349),(268,487342837693925947103844233271058948071490),(269,990910679572783238),(272,1035920281661546606),(273,102266259734690),(274,5131999341297973902823682334802054),(275,111234309981779505667915821),(278,1950126815486730306),(280,175929175703597),(288,1139537164662710374),(289,1842040974185308206),(290,55528894357545),(294,227056131301446),(295,1153060608130375893),(297,1139528367697264668),(298,8302039255746660859944),(300,3732404126320364942259166202101781),(301,5699619573350319670413094504013890),(303,7139717697535322614285582689419268),(304,257522057164249040121491521541),(305,633901773896568273578000793804),(307,495449291633688659),(309,9335169523762027266236),(311,9298203974172413665476),(313,981902929958592674),(316,335889),(322,66527433515093),(323,262474421304599456974683562005),(330,12550823988),(331,14094969864054159048751),(332,1026874047126208553),(333,8389378135),(335,274854728576330451828112572469),(343,77682819084262887344283700),(344,202317388120111),(345,103916265316404),(346,103916265185332),(347,101715899752500),(349,846777896962129972),(350,846777896961998900),(351,206724830396456),(352,846774597487591476),(353,846777896022474804),(358,1261100265110151208),(360,454896001514602537),(363,20804247611),(365,4650222659586080175621638772194707298239266894),(366,9298122839000980299817),(367,1026943325017047140),(369,6198669009303070220328),(371,999917878962077843),(372,7896161319035788394536),(373,9076770979996205965462),(374,27716673606),(377,1157563653974515752),(381,6510272572),(390,517249969057433733453393728888890271940654),(392,103916399468596),(393,1139514621251829812),(395,103915459944500),(396,532364997348725147961905283112),(397,139100905775156),(399,68725181382685),(400,1135011022429847605),(401,116556286443604),(403,1697925785975382064),(404,9445872513898733871156),(406,495455338007855152),(408,9445854497302006538292),(409,1121517267790217412),(410,1010270297069634516180458315824),(412,851275997957562420),(413,125908847091925),(414,1022420481855488052),(415,1022418281489924148),(416,950348591616016516),(417,124804368744580),(420,118208037281844),(421,77380587620352029118365748),(435,37782732347152691108692044),(436,972894631594336308),(438,77380587498732847335899188),(444,118211795263540),(448,4564091872093495685050651462860957),(450,56631157473327),(451,1153060607123234868),(452,31435797993673398306545684),(461,1112492474402897972),(464,70126147029240944149037108),(471,15053020595190753755202),(473,1008859098793811989),(474,85767611654165),(475,846777895552704564),(476,1112492474402766900),(477,1044961022799028276),(478,1121518367436087494),(479,76471347276163675183022132),(484,15101280465),(486,123323420671528301392224322),(491,1657391190574424109),(492,125909182669013),(494,702644564997996597),(496,66800826099900788803485832),(497,77380587539282836839481501),(498,1121517267924459716),(502,990910679572701236),(503,851272699623800885),(504,972894630654926900),(505,959370087072161844),(507,70126147164345635039248436),(510,86321663098932),(511,8449455563653923258420),(515,950360687451996212),(516,8117540287063797243956),(520,932341890627543176),(524,567611759361752436411184634296069907660844),(526,127008962281605),(529,108210888601076362637918286),(531,945823972857035625859088220226),(534,121510330744989),(543,6247556631322284981176775152672818),(545,70126184012817578937352326),(549,138554371571901),(552,136903760986165),(553,6912622639),(571,8560329705424642769032),(575,842263300809064500),(578,563009333223563293),(588,76473745542069733964357766),(592,1013428124195520564),(597,7674638256168252833927),(598,53332488618004),(600,1153058410315161816),(601,4501501007125659033647),(608,6510272597),(617,74961960997161203802169446),(623,2515281262251981731506388558430236),(641,574459795051730760290869575733),(642,1135030266232471708),(643,1135030266232430748),(653,262472306053458114634320543810),(661,74356907868128918664757301),(665,544993833457786929),(669,9335178524913900683425),(671,1139547610023649437),(688,68725987065948),(689,8560302679978654875781),(698,9335174023513430991036),(709,1396174161554251780),(715,1139547610023633044),(718,1121531562716471480),(720,549499634658893865),(721,1711436586065436741),(733,74357498236005668710121607),(746,13909408048608015351885),(752,24093106279),(753,15385147574503235821645),(762,2941038),(763,307042076661112988414421516332),(767,468429893094064169),(768,138554371571884),(778,131407009210574),(790,1108009217821393103),(799,1013431976714764433),(803,794711),(810,991240),(818,4612149944718371233828),(822,60480186753118),(825,4058770141607484588068),(826,120960709206164),(832,74357498236005667501834391),(846,8389451824),(864,19948751844240868136501252),(866,1769950938648330244),(867,3449113),(869,1751958533056086060),(870,1823994134176776196),(871,2629652),(874,15385147558008749203476),(875,393236),(876,1769972931565568044),(877,47834460635174),(878,3547445),(879,1540287703718486023),(880,9335065928322052685958),(881,210014103593039),(884,12416516149),(895,3514649),(896,3547417),(901,36875853429412795251048468),(902,136903627808903),(908,1842018981268070406),(911,3449129),(913,3547433),(914,14499618272979467206722),(917,14942340130748496445506),(918,9335174023513430990996),(921,56631359103055),(925,8449613206687674122437),(926,4706086072895540253909463344054357),(931,3547447),(933,3350845),(940,3547457),(941,20737663086),(942,208915598712924),(944,119688268305299409180672066),(945,20771337609745775837220521830676529156),(948,3318087),(949,3318109),(951,1878068121400131634),(953,14610298737421724516418),(954,1117016417612955768),(960,8121016361),(962,8302034749398522790045),(963,68725986992181),(964,1024059),(965,68726724976688),(967,3449175),(969,57181517570055),(975,68727597760541),(979,9187478468785342161058),(981,2891897),(984,8389042205),(989,127008962699430),(991,33249260523574189116170278),(994,3481959),(1001,1022435323047624836),(1002,3481969),(1006,1153045214430691535),(1010,262472608284849956900372332588),(1012,66527433293872),(1016,544993836008218653),(1020,8121041000),(1021,8389492796),(1030,24092926046),(1037,196819494412358),(1041,2535576055185145854442073225543724),(1048,15436906723),(1051,8302034753247350333585),(1052,68726389776454),(1056,68726255165481),(1066,25233924199),(1074,37783433336941040001228877),(1076,563016480653590596),(1083,1603350193733673028),(1089,197370525311070),(1100,13208422760010325221414),(1117,130307430326444),(1119,563016481123401820),(1123,16979255381),(1124,208915598884909),(1125,626467786025530756280627101858),(1136,1540401502701559815),(1143,13209409045030117236743),(1149,9445746397716004733073),(1164,118207634522244),(1169,25636610142),(1170,188022797295701),(1172,37783433363963737478234150),(1174,3416421),(1175,33249445004552116728627268),(1177,96717976684280812919078941),(1179,169330495422517),(1180,3383639),(1181,3383607),(1184,434196),(1185,696373),(1186,3416445),(1189,68725315903517),(1190,25636585575),(1192,2539643),(1193,3383390),(1197,1657381843852976176),(1198,1130524467246309524),(1200,2539573),(1202,1531292598621872157),(1203,3383679),(1204,3137917),(1207,153937332379656),(1220,1153058408100200617),(1221,1139536613564719249),(1224,436900847076171858),(1230,3416405),(1231,1544801748974714930),(1234,3514721),(1236,6510329873),(1237,3726512548007385628713),(1240,3449173),(1241,22951977047),(1243,990910679573217485),(1245,122060287959175),(1247,3137857),(1248,8121024572),(1249,491573),(1254,25636585519),(1255,21542658055),(1256,1724939137671037008),(1258,1044953874766020741),(1259,262470492037476332793191841836),(1265,968383332164452484),(1266,15237506058024617959431),(1267,9187509991782569017477),(1268,1139528367697362984),(1270,139102651064525),(1274,1044953874564694152),(1275,3416373),(1279,1013430876934627488),(1280,1139547059529613432),(1282,1108004270019068039),(1283,3137584),(1289,14094969864054427680815),(1291,3449209),(1294,8121024560),(1295,8121024529),(1297,8188182588),(1298,3383655),(1300,25636380763),(1303,1819512527466643500),(1304,563010433540988976),(1312,51681073471508),(1313,1139540463332327612),(1314,32988906012692),(1315,4026966036),(1316,3557007380),(1317,434205),(1319,21475328041),(1323,3121463),(1330,210015110414430),(1331,1044961022799683748),(1332,3137879),(1335,6510272565),(1336,1711543788650840109),(1337,224857241894961),(1338,1657391190574424112),(1340,9298203974172413624516),(1345,32040223973969267557703684),(1346,1116968032187777040),(1348,139102919516317),(1349,1139538264443338957),(1350,126455112474729),(1353,13134545706772720951337),(1354,3514711),(1357,32946955232168386186657838),(1359,188022797295635),(1361,208915598770268),(1364,53332622934076),(1365,423386197755600925),(1366,8389042196),(1367,499938592508919812),(1369,1135033558257049705),(1370,1153058410315186389),(1371,2621481),(1373,68727664902204),(1374,563017030878797872),(1382,127008694296791),(1387,1787965337157812228),(1388,8389361724),(1393,1531305793096949828),(1396,1711498158918287452),(1399,37783433354950489835978772),(1408,14905446644798758191148),(1411,102770058244436240212721684),(1413,9076770979995400183955),(1416,1139547610023649464),(1417,123314344747336099095494722),(1420,1819512529882685493),(1422,1112516666678870180),(1429,1585320401457291293),(1430,77380587498748243787415740),(1432,50583239802900),(1433,3375152),(1434,1711436586065502237),(1435,6510313489),(1436,1711436586065633340),(1439,9076798001593970114695),(1440,175929175973948),(1446,393254),(1447,1153058410315161825),(1448,1013430876867526816),(1452,175930249445405),(1458,210014909030494),(1459,1139547610023633080),(1461,3121509),(1465,1121531562515169464),(1478,9445746394417134698656),(1487,68727597760606),(1488,1044953874766004359),(1489,126458065182804),(1490,1035945576267300947),(1501,7382745136),(1504,66497856797758229383905413),(1505,208915598639164),(1506,1071978770998018193),(1507,32040297760945562395926534),(1511,25636610158),(1512,3088432),(1513,991279),(1514,1135033560404377661),(1516,1026937271394050132),(1523,7563957791726800871560),(1526,8389304373),(1527,3383349),(1529,1062977070777917636),(1532,210014908588079),(1537,53332622516241),(1541,262474421489161483201370275844),(1543,991273),(1544,66526963810396),(1548,15053020599039849799746),(1550,13577299091390624178253),(1553,16644513833),(1556,8744801644812892143752),(1561,3547144),(1567,6913040425),(1568,6510305365),(1569,7674638256169058181253),(1570,56631627259945),(1572,2539539),(1573,1531305792627163204),(1574,136354743525417),(1577,193520556793941),(1580,130307430523052),(1582,2539603),(1583,13134568224770857705508),(1585,59152755433121046056936128967443071012),(1586,193520556744781),(1588,1139529467276443853),(1590,1117015317564457080),(1591,1024053),(1592,68726255222832),(1597,886463599641382996314285588558),(1600,208915598712892),(1602,136354743656489),(1608,1117010915222388856),(1613,127008492937429),(1622,153937332477957),(1624,1153060606586691772),(1626,66527432966152),(1628,13134568226422474448964),(1629,13134550210374026240036),(1634,130857387729111),(1635,2621629),(1638,108312969494662),(1640,10920940921525859852293),(1641,127008023158934),(1646,25636487227),(1647,21475860533),(1651,2535563671855448907461402672087084),(1656,8188051516),(1657,20871856222),(1659,491540),(1660,1139540462862303419),(1661,3579091739247865643028),(1662,74961370777932934717407352),(1669,126459139006569),(1670,1121517267924459668),(1676,13209309965838315200559),(1680,74357498236005667501834374),(1682,8389402653),(1685,11275468849),(1688,1661881595122647120),(1695,8560262141533486194824),(1699,1468220762757849127),(1701,574473397422916649530787659940),(1703,76170886956420411942215844),(1706,9187586560124268249257),(1710,25636380751),(1713,4612172464368661545008),(1714,9335174032859279851704),(1718,125355600846953),(1719,1657384043480358929),(1720,486445940870971409),(1721,25636429918),(1722,118761685311583),(1729,9076770979996407218326),(1738,309517049860838085356178350126),(1740,136904567349432),(1747,1603340847884836900),(1749,8389599342),(1751,16040706225),(1752,175930249486384),(1756,68726389440553),(1757,991285),(1758,16040730801),(1763,990910679573217413),(1764,1153060607593439420),(1766,8389304349),(1768,9445746396616224645215),(1769,1531277205324726301),(1771,118761685901447),(1772,68726389440560),(1776,843817),(1778,756690505009790997),(1779,76473265944715673285705885),(1780,125908511531156),(1781,66527232188501),(1783,990910679572783237),(1786,8302034753247350751377),(1789,15906668685),(1792,1130525566757953671),(1795,1031443076219551892),(1802,188022998655063),(1807,70125593703468927250366550),(1808,1062977070777933988),(1809,13134550210374361784388),(1812,991252),(1813,15101255815),(1816,188031454339154),(1822,1612345848116297775),(1825,1657381842846081063),(1827,127008962683044),(1834,262472003526792244406432153644),(1835,66527567560748),(1836,1022438075987951764),(1837,32038969464750270773895174),(1838,12876304794493026664514),(1840,56631627595814),(1841,193520556679197),(1842,1044962114592628775),(1848,13577299091390355341329),(1849,2150173130585465956269840052797468),(1850,1697924136976580687),(1853,8744770122914773704864),(1857,1139534415614607388),(1858,1819512527667970077),(1860,2621457),(1861,25636610151),(1862,68726389776432),(1864,1139533859148005463),(1865,1450105),(1877,1139531116745236676),(1882,25300754502),(1883,10773132750418941878293),(1884,1842030525804879918),(1886,8389451829),(1888,468430991934406697),(1891,6913007703),(1894,1531292598890307652),(1902,2150175605558518084890695901233196),(1904,210015110357086),(1906,8560118009301034123409),(1909,208915598762037),(1911,68727597809768),(1913,208915598770235),(1916,227056332455986),(1917,25636356143),(1926,1139532766214004893),(1928,981897982156013608),(1931,15200572009439448866836),(1934,1819512527668027438),(1940,66527366406229),(1941,13134644787616005259300),(1949,1932095923027591238),(1955,1116978477548609557),(1956,1008892084881104917),(1958,633901773896604304574244364498),(1967,93997893635188841955999764),(1970,3023169),(1971,13208337187768913027151),(1975,1026943868463816800),(1982,210013633863767),(1992,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101469583990159 0x3c443028bbb038a 0x190445d8dfb0472 0x14ec3578b2d1962) (w 0xf242a986e9056a 0x1ae42778597049e 0x142c00c889516ce 0xbc44d8495009e)) (q (w 0x13a017c08d0142 0x2274000888f0396 0x10ac0034001805e 0x5d400f8425111e) (w 0x205c3ac8215103e 0x2f0c2638891092e 0x2234770880f128a 0x147c02440078002))) (q (q (w 0x207c0ac8075106e 0x22442e588571d12 0x39c1fe868d01a6 0x2242578254805f) (w 0x53c744881f106e 0x5cc24b802f02a6 0x224417881f90602 0x215444d80d3000e)) (q (w 0x285c40b87590d1a 0x18aa003cee11022 0xbf413a82a7045e 0x9d4118862a805f) (w 0x222444b822c8093 0x196435c8b4e809f 0x35cc0278816811b 0x304444d4007800e)))) (q (q (q (w 0x444684c70032 0x286001888e809f 0x444680191136 0xf8c00c86be815b) (w 0x1eec662825d10ae 0x20ec0038895015a 0x444688911656 0xf242dd8d20816b)) (q (w 0x17042ad8acd0916 0x2d205cc3710cb6 0x226c027889d0f56 0x2b405c88910032) (w 0xb32003c007112a 0x1c0442b86bf07c6 0x223444d86630fee 0x331412e80190002))) (q (q (w 0x2a2027c0b90f76 0x194c214899d04b2 0xb4c33184830fda 0x227426382e30d02) (w 0x2e412e8891009e 0x170466287bb06e2 0x156c003850b10ae 0x223400c889b0cb6)) (q (w 0x634583404f8002 0x37c2be857f068a 0x1ae466386aa8153 0x3a2c359889d0cf6) (w 0x259c3ed87590c0a 0x390c44c40ad8f9e 0x259c5128605052e 0x2d63f987d50fd6))))) (q (q (q (q (w 0x1faa061c26d0c5d 0x13c44a8661013a 0x11e41b0824c813b 0x9ac320864b0916) (w 0x351c44c40c58d5a 0x1b64359824d0ece 0x18a415883d707d6 0x225c66e80c50bce)) (q (w 0x289432e84650a16 0x1fcc3ea87eb12ce 0x31630282f10cc2 0x1b64319876718f5) (w 0x2262067ccdd0d66 0x1a06bcbf90496 0x22740278895018a 0x225c06740c5813a))) (q (q (w 0x1fac4b38a2508ca 0x34aa072c6050cc2 0x14544ad8891003e 0x19843f987d501ca) (w 0xf5c11587e881cb 0x3be33087f30faa 0xf1c2fb84a30d65 0x2d406b83eb14ea)) (q (w 0x222430280ef01ca 0x1f543f58967144a 0x157c06286610fe6 0x2740278895000e) (w 0x11e2027c04f151a 0x11632c847d008a 0x10f42be8ccd0afd 0x1a844dd80450c9e)))) (q (q (q (w 0x12c42e5850b0d1a 0xfbc159409d8cb2 0x2d62be857f06b2 0xeac159803507dd) (w 0x112c1a88581083e 0x5cc6f240b5816a 0x202403387010206 0x1a4c20f8e7b0756)) (q (w 0xbc42f3844b0ae2 0x227433e8001111a 0xeac25a83c880cf 0x8ec190803505c2) (w 0x3162c282b307de 0xd6478880c10685 0x5ec03380c506a2 0x1924327862d08fa))) (q (q (w 0x142c04e86bd016a 0x12c46cc85cb000e 0x226c32c8465032e 0x1f4c23e4067809e) (w 0x27632c864f02f6 0xb0205ac6e91b31 0x27405a81af0632 0x1944327847d008a)) (q (w 0x1c2858001111a 0x226c32c8465032e 0x2462033c067009e 0x11f40bd80b50776) (w 0x65c2e580070a16 0x13c44d865908ca 0xd46a5409d80ce 0x2d61ac85cb13ce)))))) (q (q (q (q (q (w 0x160413980351851 0xd041ac857d016a 0x27421e843b1aea 0x226c0cb85cb00ce) (w 0x1c2858857009e 0x2234050803588ca 0x34ac34e404f8002 0x51c2858497106e)) (q (w 0x6444a8001111a 0x13c44d80d31122 0xd4447800113d2 0x26c44b24007800e) (w 0x135434a804f9006 0x19f4003883b03f2 0xd444789e9028e 0x2fca003c001111a))) (q (q (w 0x142c6e98045068a 0x181408981bf133a 0x65c44a86710d3e 0x226c00c86590b96) (w 0x20ec25b88970282 0x27a444688c70d1a 0x429680070a0a 0xf0c06e8a82806b)) (q (w 0x145462e8445088e 0x269429b8c530a62 0x1fb43fa8747133a 0x157c44b86630fee) (w 0x44468007096e 0x35d40b88030808b 0x12dc59b81bf103e 0x1c01a84ff09d6)))) (q (q (q (w 0x196444688c7032e 0x34c00089e90c0a 0x11444d8019112a 0xd657182c08063) (w 0x2d94408878f1249 0x226c33e8019112a 0x444681470006 0x26744a282da808b)) (q (w 0x2532033c1470856 0x12dc2af8067101e 0x22540a3867d000e 0x11428c85170032) (w 0x444680031136 0x22543028220808b 0x2244022888f0172 0x1d41a0409d8062))) (q (q (w 0x18b42b183a9087a 0x7e427280af0702 0x25147448bc3103e 0x1acc40b880f0eb2) (w 0x12c429c85430a8a 0x27444d85cb0cb2 0x215c346867d0c0a 0x22542458007096e)) (q (w 0x2244022888f0172 0x38a444d409d8062 0x227427b8de5011a 0x1c000888d013a) (w 0xc44488045111e 0x1fdc38082cc800f 0x1c6b687f88063 0x33741874045912e))))) (q (q (q (q (w 0x204c3a5832b044e 0x37c60c87590f9e 0x14dc3e48a250f8a 0x18146298219020e) (w 0x24b42d6855704b6 0x307411389d6813b 0x346466e850f0a2a 0x28944b38d730faa)) (q (w 0x1ebc3d187a90eb2 0x16b42ab8889112e 0x28630280071126 0x145429780c313ad) (w 0x3bec76e8534815f 0x204c1138cdd015e 0x27451287c50f9e 0x2846298c650432))) (q (q (w 0x22344448897125a 0x224c2d685570002 0x86204ec605000e 0x181404e87a50f82) (w 0x225434685570b5a 0x11444d801901a6 0x1c4498889112e 0x44468465024e)) (q (w 0x13dc3ae889c808b 0x2760038893096e 0x182c44d8d6d1ddd 0x2c0444a872b0032) (w 0x224c444889706ce 0x16b404140a1800e 0x20e00388931ada 0x6444a80ad03a9)))) (q (q (q (w 0xc9c28d40ad9112 0x284056889b0cc6 0x134402188371a56 0x1d7446482171de6) (w 0x44468889112e 0x114448848b08ca 0x1c44985e90106 0xbcc35940438cfa)) (q (w 0x1ff44b381730422 0x19f402288910086 0x6415f4043913a 0x29c4018895142e) (w 0x227402184b7013a 0x11444880071126 0x1ae40b982108087 0x114448804309ee))) (q (q (w 0x20dc6958bd0813b 0xf245a840a18a16 0x2846b98895159a 0x198c3f5896702e6) (w 0x10c27b809d1136 0x10e02288910916 0x12dc41b8d2b0dad 0xd941d7871915de)) (q (w 0x20e428b85190122 0x222444b850b0cfa 0x226c00c88950856 0x224c2f4804b0006) (w 0x10c4478147000e 0x1062022c001111a 0x203c136827505ee 0x29946b181a11ece))))))) (q (q (q (q (q (q (w 0x51c2f485e10c0a 0x224c4448897008a 0x226c00c8895000e 0x223c000888d0006) (w 0x1aa022c0830086 0x35b4174404b9b2a 0x11444880d31136 0x4003804313d2)) (q (w 0x7e402786968087 0x231c0a384d50bd2 0x444680071126 0x3a12022c0431076) (w 0x3242118e3d0ed2 0x152407b83e70bea 0xf2429186050aae 0x7ac44e86b902ba))) (q (q (w 0x22340038893112e 0x20c00c88950002 0x20ec022888f091e 0x96c083404f8086) (w 0x11444488971bca 0x20c00388930aae 0x22540218001111a 0x1e02788910032)) (q (w 0x444680310ccd 0x20c003889b0086 0x1e27180f68003 0x1aaa018c8831035) (w 0x67a021c6a918b2 0x1163028a2512ce 0x13e41388c71051 0x24ec163863d1661)))) (q (q (q (w 0x132406c81070dee 0x20e46b831b04a6 0x16d413d80451665 0x452022c01911d6) (w 0x36467b409d8262 0x29e1338cfa8143 0x37c05386cf02dd 0x40e08044814f)) (q (w 0x235a022c01911d6 0xcc2050c2f10142 0xe6a056c0450ba2 0x2112057c34b0352) (w 0x2b4057831b0142 0x56c4c4804502b6 0x274435940a1808a 0x1adc66e87e4815b))) (q (q (w 0x1d3c40b8c1d0092 0x1d0c49d87470faa 0xa2447482c70b5a 0xb0c15e82490352) (w 0x22e4476809d077e 0x64475860510d6 0x11435c88e702b6 0x30744eb40498142)) (q (w 0x19cc49682750fa2 0x33746ae8a9b18c6 0x16b42ab86051452 0x6a4474832b137e) (w 0x23ac45c88ed031a 0x92417888e70032 0x2be2e6857e813b 0x2bc47485ad03f9))))) (q (q (q (q (w 0x28944b387d51aba 0xcac319874f0eaa 0x22e4476833f1446 0x56c00c88eb0c0a) (w 0x1d3c1018754816b 0x16b42ab86050656 0x190c22b8d548173 0x173404180af0b0a)) (q (w 0x22e447680b911d2 0x2d40ad801911d6 0x1a844358313013a 0x1ae4473804905e2) (w 0x270c024c0450142 0x23aa04ec2f10107 0x20a2049c0190126 0xcbc74482651dca))) (q (q (w 0x1f6c01780ce8143 0x259c4fb8d5d144a 0x2843a787510eb2 0x181447681790372) (w 0x29a017c28b08a6 0x235c75c8c651626 0x27dc4d2843f0106 0x22e447687510eae)) (q (w 0xa2c22985d10c0a 0x64475803711ce 0x24c33486450c86 0xcca041c0450092) (w 0x131435688d70af6 0x1fc1058503096e 0x5bc13286271052 0x1454041832f1d12)))) (q (q (q (w 0x181445c88ed0cda 0xbc2d688e9013a 0x1242e8803711ce 0x190400c88eb008a) (w 0x11446aa40838c8a 0xbc2d688e90106 0xdc47380490ba2 0xbe00c88eb008a)) (q (w 0x16b43b4822d041d 0x270c4748f1d0aae 0x22e44768943007e 0x239c14584530ba2) (w 0x19ac00c88eb006e 0x24c346802f0cde 0x2017c0450092 0x6a400040378416))) (q (q (w 0x1166aa8000807f 0x241a024c5bd0509 0x81c0004083802a 0x27629481648127) (w 0x10d44f6822504e5 0x33cc4b040a186e6 0x2be00c88ea814f 0x20a44198003104d)) (q (w 0x2e65b38252816b 0x39ca060c3451d99 0x52c07040c3878a 0x276291809c818b) (w 0x51a05ccb110171 0xabc1c340cf8bc6 0x35e4a5814681a7 0x2f206cc6110965)))))) (q (q (q (q (q (w 0x4446540bd817e 0x3760718260817f 0x2070c30102c5 0x173400040e38506) (w 0x3be2e8800081cb 0x207bc5c30001 0x172400041018b9e 0x43e1408000821b)) (q (w 0x203fc07f0001 0x69c000407780ee 0x44e0e780008223 0x208ac1d10001) (w 0x6ac0004119834a 0x1f603e80008253 0x2095c15b0001 0x814000412d8412))) (q (q (w 0x4be0ec81b28003 0x1ba2098c1d90361 0x175c051413383b2 0x53e01f85808147) (w 0x15f42c0823f0261 0x42401282aa8263 0x64485415981b6 0x1f1c042415b9226)) (q (w 0x148c46b4085902a 0x16ec4ea818082c3 0x17042ad861507f6 0x58e1b8865b198a) (w 0x3ee1ba811501f5 0x14e1b980531b05 0x596077812b0ced 0x2dcc02b864304dd)))) (q (q (q (w 0x4b20b7c3550b96 0x203440d417b84ca 0x360c0c183610a16 0x281c35941838cb2) (w 0x4c63278130831f 0x1d6a030c0610a55 0x3bc2ce41938c0a 0x16d40e08178832f)) (q (w 0xd540988332833f 0x2f413941318b96 0x27b468681811616 0x12544378435140a) (w 0x1b7a0d2c0191062 0x6442c541a78a26 0x21c07182468323 0x8fc01b41198232))) (q (q (w 0x29cc1d741a98472 0x22404a81168357 0x39c204ac4ab0162 0x17ec08c41ad84fe) (w 0x6c61a38e228233 0x15fc1a286510069 0x6ce2f380358b0a 0x23bc06a820d1cad)) (q (w 0x3ca447341bf8b66 0xbc40d941c391ee 0x72e094841c8367 0x20e7c2950575) (w 0x1f40c041d1822a 0x38c05941d580ee 0x602043c171010e 0x278c59f41d9822a))))) (q (q (q (q (w 0x2f0416041df8302 0x440ef41e381da 0x15618b805483bf 0x4220f4c3fd07fd) (w 0x1aca014c06f0052 0x622037c5dd0bb2 0x145409c4109851a 0x3a247b281ac8273)) (q (w 0x2eec20681aa8313 0x424520829f0012 0x12e40d586d68013 0x42606f8109098a) (w 0x12e408485150011 0x244c004c0df098a 0x6b648580088213 0x19ec700850b014d))) (q (q (w 0x54243821b1e9a 0x238c053c6bf086a 0x7ae4a1852d096e 0x441398d3f022d) (w 0x43c1ed8de683db 0x108404380b30756 0x2a240b881ed0112 0x123c0c4882700fe)) (q (w 0x7ac00c8ba301de 0x21e00884b71286 0x226244870d0931 0x209a043c1eb010e) (w 0x2eec08b827f1316 0x7be544850b0a52 0x193c094891908f9 0xd442fc8a8b0b0a)))) (q (q (q (w 0x279a094c9bb0cb2 0x11e421e818100fa 0x1f64dd812904e6 0x236c5d18a8903de) (w 0x119419185ad0236 0x442d586590032 0x7ac04380890237 0x28467e40879286)) (q (w 0x121c4f68dc718da 0x7ae4718011086a 0x20e48785ad0105 0x12dc42884c903d5) (w 0x213400441eb810e 0x21c0db84c9107e 0x45c41880bc8013 0xbac4f6833b017b))) (q (q (w 0x371c21a83dd01ea 0x6de21a84891a1a 0x7ac00c86590012 0x243a004c4b7010e) (w 0x32442858cd30342 0x121c6f78907026e 0xc0447188510042 0x12dc48d84c7099e)) (q (w 0x1af455a40878012 0x14b40d0c65901de 0x7c63ac8cde83d7 0x131c0f9cebd0645) (w 0x7de004808703d6 0x7dc0fcc94311c9 0x26043800903d6 0xf60ca803d1525)))))))) (q (q (q (q (q (q (q (w 0x1cea043c527022d 0x254c78b41eb8a52 0x19d448380cd0516 0x2425b850b002a) (w 0xe220fbc90f1936 0x116c2d88557068a 0x19d42438907019a 0x2425b81f7002a)) (q (w 0x233c08441f7886a 0x17fa084c1f711c6 0xcec28589010b72 0x7de00880190f4e) (w 0xc8c00c88c50359 0x42400484b703ee 0x4240cf80088213 0x196400c81b68013))) (q (q (w 0x6b612088f68213 0x6920dbc1eb11e9 0x371c32c801b0676 0x2c420d2c489086a) (w 0x6960d288d90266 0x60a0fbc01b11e9 0x7ac0fb860500c2 0xf942448d0d0196)) (q (w 0x6b432c84350f4e 0x712030c0110032 0x18446c848d01de 0x2425b81a50cb2) (w 0x23dc01e81b680c3 0x6429183450602 0x343406683e50f4e 0x148c0d0403d8022)))) (q (q (q (w 0x440b487a7007a 0x12dc030816903e6 0x67c0d6403d8012 0xbc452140618032) (w 0x1b744ce89370152 0x35cc2fc8817101e 0x2a2403e850b013a 0x640d684b70cb2)) (q (w 0x4403088f501ca 0x1f618e811880c3 0x1b32030c48f00c1 0x205c0be87471892) (w 0xe146b981c90e62 0xa2c0bc8bef01ba 0x22f447c85ad0aae 0x1dac26e40a98766))) (q (q (w 0x1cc43d9817d0362 0x5e45f781c9038e 0x2a424d85ad0aae 0xecc45e88f90d1a) (w 0x640d6812700c2 0x18629f8009007a 0xf40308bed02d1 0x58404d403d8012)) (q (w 0x4240ae86b908ca 0x5a408488d9091a 0xcec1a780bc80c3 0x371c1ee80f505d6) (w 0x10d41f284891a1a 0x210a054c6590032 0x18605480610f62 0x2a61da8a49108d))))) (q (q (q (q (w 0x1ae424685230135 0x2a425b816902ba 0x2a675e884a8137 0x12dc030809b09aa) (w 0xf601e80190012 0x148c0b98a8900f5 0x12dc00488fd00c3 0x2447e848b007a)) (q (w 0x5cc047407b807a 0x1ec00488fd0d76 0x292c4284009807a 0x2601e800900f7) (w 0x19e201ec6050159 0x1834411409b81de 0x2f671e8212815b 0x246a053c4fd014d))) (q (q (w 0x29e00480a700ca 0x2144053894311c5 0x4411140a79496 0x3d6008833881bb) (w 0x1b82084c0110625 0x4413941198022 0x15e0088056824f 0x5ba050c0110141)) (q (w 0x48c08b40118022 0x122c27b80608247 0x58603d80a700c3 0x20cc0bb86bb011d) (w 0xc0436a8751042a 0x37c00481611236 0x1ec053801b11c6 0xd842fa881a8013)))) (q (q (q (w 0x181421a86590a56 0x49c1fc83bc80f7 0xcec7558157017e 0x123c21a8c6906aa) (w 0x2244a188dc814f 0x2400c8a4b1096 0x14ac16f80a08113 0x10d403d8c69014e)) (q (w 0x286302848f0cb2 0x4a4413807f03d9 0x2a2408d81ef0312 0x18142478a4b1086) (w 0x250c00480ef0142 0x5c41328be6817f 0x2a24197807f03da 0x624421874f104e))) (q (q (w 0x236c2d68a4b17de 0x28405f89430c0a 0x22400480ef091e 0x1ec05381f68113) (w 0x250c46c407b891e 0x6404488f700f6 0x244203dc00901de 0x3af40fc408998de)) (q (w 0x1ec0d080190112 0x524556407b8012 0x7140b480a19d7a 0x6403d852d0036) (w 0x24077848f0cb2 0x2a6c19a8c5e80f7 0x143c75c892d0faa 0x26ac3a887550a2a)))))) (q (q (q (q (q (w 0x16e412285ff05a2 0x242c480832f032a 0x14145827b033e 0x35944208026814f) (w 0x640cf88f71202 0x640998d99014e 0x2403d848f0cb2 0xf2c1e2892e8013)) (q (w 0xd8c28c803080f7 0x397426c40a78cfa 0x1ee1e7807a817f 0x51c24d8513017d) (w 0x18142ab807b039a 0x21431a8f3a80f7 0xc61b185190062 0x20c00a890700f6))) (q (q (w 0x246c0f38a01121e 0x244788913119e 0x241c0ed8c8080f7 0x216180868d0042) (w 0x64c0a881ab1bb1 0x38c409040bf8602 0x57c07088330f1a 0x24478842b01be)) (q (w 0x386471878711fa 0x6ac05189bf1b61 0x17c40bf870b051a 0x1d8405f80e10bd2) (w 0x37c21584d1097e 0x244c467808511c6 0x1a3435d867d096e 0x1ec00488f10602)))) (q (q (q (w 0x8449288e2810b 0x25143c78b39120e 0x1464532880f1022 0xc0433e80850c16) (w 0x24478807b0d1a 0x2b5c0cd82ac8043 0x1e3c0d38a9f1f22 0x144c40b88110dba)) (q (w 0x103c6988c1c80f7 0x27947c88a44810b 0x8540c7874f0c6e 0x18fa051c60504fe) (w 0x144c47e84ef0922 0x3e440be40bf8a16 0x1f5420b86df1c86 0x204c03d86dd0f1e))) (q (q (w 0x35cc73088171022 0x1df40518833017e 0x1dcc392872b075e 0x544838913119e) (w 0x1ee00488f11402 0x5cc3c28f0d0791 0x28e285851311fa 0x1ec17f88511632)) (q (w 0xc448988cf0e56 0x23c45008015120e 0x104c196407b8012 0x2fc41980df84fe) (w 0x38600a89070bd6 0x20cc21287751be9 0x23f4277849101be 0x17ac1e080e1010a))))) (q (q (q (q (w 0x73200ac015120e 0x5417f88510146 0x1814500808300f6 0x2447881e7121e) (w 0x73200ac91b0042 0x79c48780150a2e 0x19400488f11236 0x34436040158042)) (q (w 0x41c0ac810b1ade 0x24b438086dd0fa2 0xf3c1e58cb90f7a 0x3852010cc450516) (w 0x137c24f849d133e 0x1e4c0a3828b0042 0x30ca010ca4b0aae 0x35c43d780658d82))) (q (q (w 0xebc60c85eb0a6e 0x250406d80d11f22 0x21617f8aaa80f7 0xa8429a8b411b4d) (w 0x1dbc3d181070546 0x24e43ac8701125a 0x127470a87950f1a 0x1ccc2ab84df093e)) (q (w 0x1b740ac4085810a 0x10cc3d78c0b0e02 0x2644298863d0862 0x26ca042c08502da) (w 0x36f409640a394d2 0x295c16340df8752 0x31a413140e19902 0x42e55a86410c8a)))) (q (q (q (w 0x5400c8ec71095 0x46e5258009108a 0x46e08d8a4b108d 0x3a0c35c80ef0215) (w 0x94c2498845028e 0x2e4099852d02d2 0x54004852d02d2 0x2a205cca4b0236)) (q (w 0x292c05c80150032 0x2e601788f28153 0x42e00c8a6f11ed 0x21628683ad0109) (w 0x862d6802100f6 0x20ac1d489f50075 0x1d3c2368e8906c2 0x1d1449d8f0d152a))) (q (q (w 0x7344b0850b027a 0x86c03b8ec70c0a 0x3bc00480b909fa 0x9ba08dc015092a) (w 0xd541d583330c9e 0x844844129892a 0x86c02380770252 0x1424a80ef028e)) (q (w 0x860b48733122e 0x1ccc2d6879300f5 0x12b42058ba080f7 0xd540f080cd0196) (w 0x21403d40cb892a 0x12dc27d80cb1212 0x46c48b81690042 0x42c0a380ef000a))))))) (q (q (q (q (q (q (w 0x5405480090172 0x2453780b88043 0x37bc098407b802a 0x2a6c0518f7c810b) (w 0xc43df8673037a 0x23d4302819505a2 0x22f413d8495010a 0x6447b85b50172)) (q (w 0x540b484fd0012 0x8601080a900f6 0x239400c8ec70189 0x2400a80b9028e) (w 0x2e40a3802111b2 0x732010c009002a 0x6b427b84971ba2 0x1ae405480190a5a))) (q (q (w 0x8600a8021004e 0xe9c221836f0859 0xd5407481d50252 0xc624a80ef0032) (w 0x291c19589cf1f21 0x1b7c12f407b8602 0x1e543d780db01a2 0x28e18081f1148e)) (q (w 0x66c43b8e3d0ec5 0x1f244048ef3026a 0x17a433281990f7a 0x23a40f885570b5a) (w 0x6400488ed11d6 0xeba062c301002a 0x1a34044407b80f6 0x3e4002807a8113)))) (q (q (q (w 0x1ee288850d0602 0x9fc06d80d100c9 0x2af405b88090392 0x176477589031252) (w 0x1418085d70bba 0x19403d80a280cb 0xc400280c50112 0x2a400a80190012)) (q (w 0x19601084410d1a 0x640328ebd11ed 0x27a032c0150042 0x12dc27d81e1019a) (w 0xb74474807b810a 0x2a400a8009092a 0x17a044c0210d1a 0x1b1c4d28eeb000a))) (q (q (w 0x1d443a98757128a 0x840448301149e 0x1ec47a405f80ca 0x17c24a868d1082) (w 0x54054802100ca 0x3af4070890080bf 0xc418080190516 0x5405480090d1a)) (q (w 0xc046dc40098042 0x2404288411202 0x5424980210032 0x26054805f09e2) (w 0x2400a80190141 0x2442004cdbb0042 0x3a4447f40158296 0x24440d6884a8043))))) (q (q (q (q (w 0x11dc00781d48063 0x4342458acd0792 0xee210803a80bf 0x310c0c080750129) (w 0x1d6294808680cb 0x4da03dc1011c41 0x3c0b140858a46 0x25740098122801f)) (q (w 0x13c4248813b13fe 0xec032408782e6 0x375c173818080cb 0x55c1ab81270a52) (w 0x121c33a845f09ce 0x26dc08b4089886a 0x4dc2948527085a 0x3a04ac487086a))) (q (q (w 0x27b4044400f8916 0x27e2c886b28113 0x28626884bf084d 0x214c0b18ab30fe1) (w 0x37a424380f101d6 0x28e00488f3122e 0x234c05d853305f5 0x52051c0a3122e)) (q (w 0x6c47940159c8e 0x102051c0a311fe 0x119400a80418b66 0x56004803f0146) (w 0x3124165804d155d 0xa43a381551d6a 0x1fdc380827b0e46 0x28c00a85bd0cce)))) (q (q (q (w 0xdcc03b83a6802b 0xd5401984870202 0x18140aa40298012 0x4040208e1e809b) (w 0xa6014803f0abe 0x303c004801500e6 0x240958044802b 0x172c02983a6808b)) (q (w 0x12241aa803306e6 0x5a019c0090cb2 0xcc00ac009002a 0x64763891080a7) (w 0x5402980b902d2 0x2d9c15a857480e7 0x65a051c0090e5a 0x4ac01f8355163a))) (q (q (w 0x54054c00901ca 0xec601882e816f 0xd542e580571d56 0x642898ec7092a) (w 0x9f401c40bb8012 0x3aac01d81c11056 0x12541aa85cb00ae 0x6405d88f70b6a)) (q (w 0x2e405b80090146 0x56039801500a6 0x15fa01cc47f01b9 0xf2402b4053867a) (w 0xd5408083d90922 0x18142d040738012 0xa600480288147 0x3be41e682430655)))))) (q (q (q (q (q (w 0x238400582930866 0x41c5e986550046 0x1d1c3ac800500a2 0x1fd44d287f70e02) (w 0x2433187eb1272 0x396427d86008017 0x5434680f100aa 0x2a011c0090ca2)) (q (w 0x2e01480150882 0x23dc01181bf108d 0x40403d8e4714ce 0x23e401f800506aa) (w 0x24e451280290012 0x1fdc3ac87010fd6 0x5c039800b0cc6 0x2400b8c0f0012))) (q (q (w 0x112a00bc0330017 0x190c58e857f06b6 0x4ac07280450736 0x2c00a868d007e) (w 0x179c24240238012 0xadc25b88450b0a 0x193c703833301e2 0x172c008805704de)) (q (w 0x2c00a868d06aa 0x125400b80230012 0x2a400540118016 0x8e0048062802f) (w 0x172c02b83d90791 0xa6004800b06aa 0x12dc256403391ee 0x193c7038333019a)))) (q (q (q (w 0x172c02b840b04de 0x2c00a868d06aa 0xd840e940518012 0x3b0407881810a0e) (w 0x16d470383690666 0xa41f8826f0c9e 0x1a341aa85cb00ae 0x44004800b002a)) (q (w 0x460058495002e 0x6400880510065 0x2e00584950016 0x245e181b31545) (w 0x5667c80dc8023 0x76200bc5b50145 0x6a402940298396 0x2401f8037046a))) (q (q (w 0x45c29481de8067 0xdb432085f901da 0xc6c194826b1b92 0x14600483491512) (w 0x10441f082570071 0x49c01d8bc50132 0x31c27f807d02e2 0x2403f803f1512)) (q (w 0x1d6403781848073 0x198c3f589670fee 0xd2029c0050077 0x244ce894515d2) (w 0xb0c19e873c80ab 0x14448d40578012 0x14b435f84b7098e 0x2c47184c111e2))))) (q (q (q (q (w 0x262c636803880c7 0x1be004803f00a2 0x1ce1978c650355 0x145402a87510f4a) (w 0x2b642b082f105ee 0x20cc037891b0cfa 0xfc4898063166e 0x23c429686bf0202)) (q (w 0x2c4718c410982 0x319449940558012 0x1bfc38087570f5e 0x103409c4063820e) (w 0x18e4288f4700c6 0x2c4718c4100aa 0x15602980051226 0x31246ae8cad027d))) (q (q (w 0x24ec4b386c7134a 0x1d3c3a98757008e 0x308c1978c4103d2 0x2c471800504f6) (w 0x1be00480531226 0x14c02a891b0636 0x75c037407b8012 0x2c02988e3098e)) (q (w 0x2a0a037c05500f6 0x35746e98cad1cc6 0x259c4ce86c7134a 0x1d3c3a887530eae) (w 0x157c13d832f1882 0x15403788511226 0x156029800b11c6 0x1be0048311039d)))) (q (q (q (w 0x19f456c82f100ad 0xe5c1fe83a080af 0x1ee004803f00ee 0x1f60058de10645) (w 0x246cc812b0cba 0x36646f0812a8133 0x35740a640a38012 0x259c36389a51892)) (q (w 0x1d3c3a987571276 0x56c13d832f1882 0x366409580990146 0x235a04cc0090cba) (w 0x1404c800b1d8e 0x131c02b40a380aa 0x37202bc4c10172 0xdc019809304a2))) (q (q (w 0x2401f806f00f6 0x4ac02b80a28067 0x15404c85cb007e 0x2e201bc009000a) (w 0x378401b4057828e 0x237426088ea806f 0x140058099006e 0xaf201bc0550032)) (q (w 0x2416040558012 0x1ee00482c280df 0x3aa049c00901e1 0x2415a40998012) (w 0x2a600480f28147 0xaa05bc009056d 0x240ce402b8012 0x31600481ae8177))))))))) (q (q (q (q (q (q (q (w 0xca2063c0090635 0x2407a40cb8012 0x36e004810881a3 0xa62074c0090691) (w 0x241bc40eb8012 0x3ce004839a81e3 0xeda07ac0090771 0x241dd40f98012)) (q (w 0x34e00480d28213 0xfca085c00907d9 0x241fb411b8012 0x49e00484068247) (w 0x1022082c0090209 0x2407341298012 0x4c600483fc81cf 0x11fa076c00901d9))) (q (q (w 0x2425041338012 0x4de004814e826b 0xfa095c0090255 0x24088403f8012) (w 0x4e600481648223 0xd209dc0091d6d 0x240f140358012 0x3cc6a78b1c8013)) (q (w 0x4ac6cc413d8c86 0x17640508010827f 0x36ac4ce894512ce 0x51433187ed0fd6) (w 0x4601b80050016 0x772050cdcd10a1 0x1cfc7af899d019e 0x33e36d82cb06ca)))) (q (q (q (w 0xa406e80e70265 0x146a073c03f0226 0x112c03740c18182 0xd6408485850ca2) (w 0x4d40928131018a 0x3162918e2b02e6 0x42632c848d0089 0x1444c5809d0071)) (q (w 0x41a01cc03f006e 0x3a2441580391e92 0x1afc3fb87590e02 0x2c46c865d0cc6) (w 0x4fc47e4039806e 0xe601b803900a3 0x378447b409d981e 0xdc04e88fd0032))) (q (q (w 0xe601b88ff0072 0xfc01c84650021 0x14601b80510202 0x29e453285d50181) (w 0x170430183b107ce 0x19f43468cc50346 0x1e0447b855b12ce 0x198c3f587ed133a)) (q (w 0x119402885bd0072 0x1400588d911f2 0x5c47b409d806e 0x274060c8fd0032) (w 0xdc01c867d00a2 0x198c07b801c8073 0xe447388d90386 0x211a00ec0370016))))) (q (q (q (q (w 0x1af406b86790066 0x394005803711b2 0x239c00e88fd0256 0x2c01c803702d6) (w 0x7402480c0803b 0x5ac47380a50cfa 0xdc00588d90072 0xce0958b10803b)) (q (w 0x104018814111b9 0xde01b800b0073 0x40401f84650022 0x5d420880068083) (w 0x2a144198265003e 0x2532003ce89065e 0x1d3c49d896712a2 0x12648d8007003f))) (q (q (w 0x1d640bb8e891065 0x1aec0508817011e 0x12433e868d129a 0x2c02088e3121e) (w 0x74007801d0212 0x243c04689108083 0xdc00e80411bc2 0x1260b4891a806f)) (q (w 0xde00e800f006d 0x312028cc0f0081 0x243c425848d0b96 0x144191831f0d1a) (w 0xdc33e80170016 0x3c00e804104f6 0x2c02c400f803a 0xfc7498000806f)))) (q (q (q (w 0x3a24027807f0202 0x2c33187f70eb2 0xd14625806e8083 0x156c089813701b6) (w 0x18dc31e894d11d6 0x1040dc82c50512 0x2943a3899d12ce 0x443fb87ed0fd6)) (q (w 0xdc00181010cc6 0xe01f800f0016 0x2c7407986b91a9d 0x4ac02286790c86) (w 0x2c4718101092e 0x4f40224011807e 0xde080803f0256 0x10605280571401))) (q (q (w 0x19f43598e8b09a5 0x1164b382ed06c2 0x13d406886010069 0x48408780e3096e) (w 0x3a2454280b50002 0xfc022874f0efe 0x28434686bb0202 0x2c020829b0a16)) (q (w 0xac091400191e2 0x156c01480e7019a 0x33c165890f1ebe 0x28428c80010372) (w 0x23c448981010536 0x10433e80050abe 0xc008800b001e 0x125c01b4001803a)))))) (q (q (q (q (q (w 0x44020868d0002 0x3c00e800b0006 0x23c2001cc0f0003 0x1be40b34011815e) (w 0x12dc18280670e7e 0x2d4090802980b6 0x9e428585170a32 0x1a342af86bb0536)) (q (w 0x19f400b801102b6 0xc03e800b0082 0xae00e800f0002 0x14644178029106d) (w 0xa6c13c850b0a2e 0xac00c84971096 0x56c13d831f0abe 0x10433e80170022))) (q (q (w 0x2c00e800100fa 0x40a000c00f0006 0x28bc14386cd00da 0xb1c62486371192) (w 0x72449d89450d8e 0x1d3c3a88753038e 0x1e2413f832f169a 0x2e076806e8007)) (q (w 0x6040ea80b703a1 0x602007c10b08ba 0x1d407884871376 0x7604489ed0132) (w 0x744288d251235 0x2a40c04029812a 0x1345ea402b8132 0x334c685865f1382)))) (q (q (q (w 0xd60008095003a 0x3fc07e80f10301 0x1fe2014c029006a 0xa446f88e317b2) (w 0x16dc3fc40298002 0xa447888e911da 0x1e7c47f40298002 0x3dbc04a801d108e)) (q (w 0xa446c88fd11ce 0x1a2406e401d8002 0x4071810f0086 0x5c407480650053) (w 0x19201aca89018e 0xa407481711512 0x31c4d488330053 0x77c088800a806f))) (q (q (w 0x193401b850b01d2 0x31c6e480cb0c82 0x2e25b84c71236 0x158417880291235) (w 0x269403940299552 0x202440382f70eb2 0x246a01bc75d15b2 0xa428a8037006a)) (q (w 0x1afc0058b371066 0x31044838913000a 0x3104031800111fa 0x14c48988fd01d6) (w 0x2e0008005003a 0x2c47888b90075 0x604088807a8017 0x204094401d8262))))) (q (q (q (q (w 0x24c33b864501ea 0xa605c812b092a 0xa201ac12b03c9 0x440da88d701de) (w 0x23b405c88b90cba 0xa601a800111d2 0x23b442284cf00d1 0x22e405c801111d2)) (q (w 0x197435e8029006a 0x792014c0010016 0x4ac01488e70d7a 0x123c09c40298016) (w 0xa401780358cb2 0x70403c40298016 0x3ac014402f8c0a 0x30fc01440378002))) (q (q (w 0x6401b88f711ea 0x191c005c0010016 0x5606d80148053 0x46c36b81d502f5) (w 0x71c1788e5b01de 0x1e4c09580c90372 0x23e445e8c3f00f2 0x23dc47a85ad0c0a)) (q (w 0x23fc06988470032 0xa4005802111fa 0x27c16540218002 0x2c49d896705da) (w 0x21a431d82c6806f 0x26cc16b830d0b46 0x39d447c88bd0882 0x320449c87f70e8e)))) (q (q (q (w 0x259c50987ed128a 0x1fcc3ea85e90fd6 0x23d42db800b0cbe 0x4010867d0052) (w 0x354061875c8077 0x1ff437b8517007a 0xdc14d87930e9e 0x17a422088f9117a)) (q (w 0x19f406c800b014e 0x6447b88f50b5a 0x84014803b11fa 0x36402540218002) (w 0x24447c88bd0536 0x16b421581470cfa 0x37ac47e801911ee 0x23d4005802111b2))) (q (q (w 0x21a005c0010052 0xac08c40218126 0x135c261818a8053 0xc1c56c8a2319e2) (w 0x244c33e800b0a5a 0x2a015c851119e 0x39945e740378042 0x24ec4b382ed0596)) (q (w 0x1bc11e812e8077 0x404981530012 0xbc48040098ca6 0x2f54638403f8002) (w 0x2cd2020c27b005e 0x240446d8e8b12d2 0x10e000867d1092 0x14b400d805f0071))))))) (q (q (q (q (q (q (w 0xe60008c850016 0x2c29680070091 0x17c4874007803e 0x1e01c800b000e) (w 0x162c5a680ab058d 0x3344030885112de 0x24ec496871f0d8e 0x2adc3a787510ea6)) (q (w 0x241c005801b11c6 0x4626827b1226 0x14b401c8049000e 0x17c08f40078016) (w 0x29c40c382f719ce 0x182c3ac894512ce 0x1fb43f585d90c1a 0x5143318dab0fee))) (q (q (w 0x1a34002800b0036 0x1c00082010cfa 0x5dc047401f981e 0x2c00d88e30142) (w 0x3a24419868d0d76 0x1d7477980ac8073 0x259c4a28bcf1192 0x17a433e874f0ea2)) (q (w 0x2144718039008b 0x7c48389130056 0x40058005000e 0x7e0178322800f) (w 0x1d4c03886c712dd 0x2e340ba832f105e 0x2c296802f0062 0x6c1e4801f04f6)))) (q (q (q (w 0xcc0ae81c50b56 0x197400c80270d72 0x6e005848d0cb2 0x2402015c035000d) (w 0x162a00bc001002e 0x106439f871d19a2 0x214306860b1746 0x104518815b060a)) (q (w 0x1a34005802f18e2 0x9ec2f4878b0b72 0x64002802b002e 0x1c00d867d0cba) (w 0x1a1c0458116800f 0x37ec04b86ad002a 0x104405980b103ea 0x270419782f104ca))) (q (q (w 0x19843fb8759084a 0x16dc50f882902ea 0x4005800711d2 0x16dc50f882900fe) (w 0x23a405c88f311e2 0x32d200ac001000e 0x1c3c05d80250276 0x275c49686cb1976)) (q (w 0x182c3f682f7060a 0x19840a1849b0c1a 0x16dc5cf8eef117e 0x17a447688b911e2) (w 0x400388e9002a 0xbdc1f480bc802f 0x3a34035803d04ea 0x16b42ab88390bc2))))) (q (q (q (q (w 0x5c00c88eb0c0a 0x23a400a867d0bd2 0x56000800711da 0x16e461f8a1d0021) (w 0x1c474801504f6 0x182c37140078002 0x16d401f4011800e 0x14c48380191202)) (q (w 0x2d6442440158002 0x1914096802304ca 0x6e4077819700fe 0x1d1c74482cb105a) (w 0x9c74588170eb2 0x240400a812b16ce 0x2c48380190926 0x20ca00bc00100a6))) (q (q (w 0x1bdc13f8953017e 0x38f472d81070dae 0x1430285570bea 0x4144288913002e) (w 0x14c0038029008e 0x3a00dc0010016 0x27d41fd80131b5e 0x4341ba80fb0752)) (q (w 0x1dc006800b0922 0x181400d80c8801b 0x34007c90f0106 0x13bc029812b0052) (w 0x37c07d400d8016 0x1dc086811506ea 0x2d9c0148491001e 0x36029800b001a)))) (q (q (q (w 0x15a43be802d0d89 0x24b420b8c4910ee 0x203c13f88650e8e 0x1acc746803d102e) (w 0x17a433e800b0a5a 0xd942ab8605014e 0x2aea007c0071072 0x4e01b8851060e)) (q (w 0x1242f4867d0256 0x2c2968053001a 0x19f4009401b802e 0x14c00680490bd2) (w 0x4e00b800b0a5a 0xbc47958b6b1901 0x19dc02a818d0b56 0x19143298127068a))) (q (q (w 0x13c4049802308c6 0x1fea012c00b0926 0x16b4007402797aa 0x1242f48027001f) (w 0x9e005852d00a6 0x6c0098019004a 0x2c296800d0092 0x3600b800500a6)) (q (w 0x2cb41a787dd022d 0x165c35c80a3049e 0x2c2778c230926 0x64463140138002) (w 0x145c668863b0522 0x24b438f82c70022 0x6ec49d896712a6 0x2d343a787510ea6)))))) (q (q (q (q (w 0x4c5b38913065e 0x2c0028053000e 0x3413d80170b72 0xbc40b980088023) (w 0x10463884f10046 0x14c024827b0b72 0x2c24980190a5a 0x260068011002e)) (q (w 0x31c4183802110a1 0x9ec00880490012 0x2c2968017001a 0x47447d400980a6) (w 0x5cc28580b50076 0x243c14d8e89021a 0x12400780a1008a 0x244c48386bb11c6))) (q (q (w 0x1194005852d1402 0x240028053000e 0x125c04d400d8002 0x2c29680490d72) (w 0x20da008c12b00a6 0x20b4285805d092e 0x236c48080030536 0x1c00c800b1206)) (q (w 0x2f1c23640018002 0x273402388110f1e 0xbc46ca80f9003a 0x14c007815b0cfa) (w 0x1c14d85170a32 0x38414881aa8007 0x146428b800318e2 0x23745d2829b0122)))) (q (q (w 0x1194000800f02b6 0x4ac00c8053000e 0x3400880050cfa 0x9c02140018012) (w 0x64008868d0002 0x60048005001a 0x203c49180911ca9 0xc14306860b0832)) (q (w 0x30fc6388a3102b6 0x10ac33e85e90f16 0x542dc801f028e 0x1c004800104f6) (w 0x500a6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h63 h64 h79 h91 h100 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1036,(R u101 Z1997 101),(R Z2803 u120 120)⟩,⟨⟨(R Z188 u76 76),Z4012,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1214,Z2221,(R u57 Z3112 57)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4141,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u32 Z1513 32),Z2376,Z3439⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1845 100),(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u85 Z1073 85),(R u100 Z2050 100),(R u56 Z2869 56)⟩,⟨⟨(R Z379 u16 16),Z4037,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1294,(R u37 Z2287 37),Z3199⟩,⟨(R u79 Z657 79),(R Z1548 u96 96),Z2413,Z3512⟩,⟨Z920,(R u100 Z1865 100),Z2642,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2117,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),Z4087,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u122 122),Z2336,Z3317⟩,⟨Z708,(R u101 (R u65 Z1703 65) 101),Z2471,Z3575⟩,⟨(R u27 Z945 27),Z1905,(R u100 Z2676 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R Z2168 u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,(R u85 Z1481 85),Z2356,Z3341⟩,⟨(R u79 Z768 79),Z1765,Z2553,Z3637⟩,⟨Z999,(R u101 Z1940 101),(R u101 (R u85 Z2742 85) 101),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1040,Z2009,(R u56 Z2813 56)⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,Z1235,Z2252,(R u121 Z3138 121)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4146,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,Z1518,Z2381,Z3452⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1849 100),Z2600,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),Z2064,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),(R Z3206 u122 122)⟩,⟨Z688,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u79 Z2426 79),Z3521⟩,⟨Z924,(R u100 Z1869 100),Z2646,Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3953,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2342,Z3322⟩,⟨Z717,Z1732,Z2482,Z3602⟩,⟨(R u27 Z956 27),(R u37 Z1909 37),(R u100 Z2683 100),Z3792⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3997,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u56 Z1189 56),(R (R Z2191 u44 44) u59 59),Z3084⟩,⟨⟨Z492,Z4125,Z492,Z492⟩,(R u85 Z1488 85),Z2362,Z3357⟩,⟨(R u79 Z772 79),(R Z1788 u36 36),(R Z2563 u58 58),Z3645⟩,⟨(R Z1011 u28 28),(R u37 Z1959 37),(R u56 Z2764 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),Z2026,(R u63 Z2824 63)⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4152,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1532,Z2387,Z3491⟩,⟨Z896,(R u100 Z1854 100),Z2613,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3912,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,Z1317,(R u101 Z2320 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R Z693 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨Z930,(R u101 Z1889 101),Z2651,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3958,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),Z2148,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z462 12),Z4098,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),Z2346,Z3327⟩,⟨Z721,(R u100 Z1750 100),Z2486,Z3615⟩,⟨Z972,(R u101 Z1932 101),(R u100 Z2693 100),Z3827⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4001,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u32 Z1193 32),(R (R Z2196 u11 11) u59 59),(R Z3099 u122 122)⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,Z1500,Z2368,Z3415⟩,⟨(R u79 Z805 79),(R u100 Z1799 100),Z2573,Z3663⟩,⟨Z1016,(R u37 Z1970 37),(R u56 Z2768 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u100 Z2042 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u79 Z335 79),Z4029,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1280 121),Z2276,Z3186⟩,⟨⟨(R u79 Z647 79),Z4159,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1544,(R u63 Z2399 63),Z3505⟩,⟨Z901,(R u100 Z1860 100),(R Z2620 u59 59),Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2330,Z3302⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),Z2464,Z3569⟩,⟨Z936,(R u101 Z1894 101),(R u56 Z2660 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),Z2161,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z472 12),Z4115,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u21 Z1455 21),Z2350,Z3334⟩,⟨(R u79 Z763 79),(R u100 Z1754 100),Z2511,Z3619⟩,⟨Z989,(R u101 Z1936 101),(R u37 (R u21 Z2716 21) 37),Z3831⟩⟩,⟨⟨⟨Z179,Z4006,Z179,Z179⟩,(R u32 Z1199 32),Z2217,(R Z3104 u122 122)⟩,⟨⟨(R Z508 u76 76),Z4135,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1507,Z2372,Z3433⟩,⟨(R (R Z829 u76 76) u96 96),Z1809,Z2583,Z3670⟩,⟨Z1026,(R u101 Z1986 101),Z2796,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1037,(R u101 Z1998 101),Z2806⟩,⟨⟨Z247,Z4013,Z247,Z247⟩,Z1220,Z2222,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4142,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,(R u32 Z1514 32),Z2377,Z3445⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1846 100),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R u56 Z2871 56)⟩,⟨⟨Z391,Z4039,Z391,Z391⟩,Z1296,(R u37 Z2290 37),Z3200⟩,⟨(R u79 Z660 79),(R Z1550 u96 96),(R u79 Z2415 79),Z3515⟩,⟨Z921,(R u100 Z1866 100),Z2643,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2135,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z446 65),Z4088,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1340 u122 122),Z2339,Z3318⟩,⟨Z714,(R u101 (R u65 Z1704 65) 101),Z2475,Z3577⟩,⟨Z946,(R u37 Z1906 37),Z2677,Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R Z2169 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,(R u85 Z1482 85),Z2358,Z3351⟩,⟨(R u79 Z769 79),Z1782,Z2557,Z3641⟩,⟨Z1001,(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z2011,(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z289,Z4021,Z289,Z289⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2254 100),(R u121 Z3150 121)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4148,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,Z1519,Z2382,Z3454⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1850 100),Z2601,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),(R Z3207 u122 122)⟩,⟨Z689,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2429 u127 127),Z3522⟩,⟨Z925,(R u100 Z1870 100),Z2647,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2343,Z3323⟩,⟨Z718,(R Z1734 u36 36),Z2483,Z3604⟩,⟨Z959,(R u37 Z1910 37),(R u100 Z2687 100),Z3816⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3998,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1190 32),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3085⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u85 Z1490 85),Z2365,Z3395⟩,⟨(R u79 Z773 79),(R u100 Z1796 100),Z2564,Z3649⟩,⟨(R Z1013 u28 28),(R u37 Z1960 37),(R u56 Z2765 56),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u56 Z2027 56),Z2851⟩,⟨⟨(R u79 Z331 79),Z4026,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 (R u27 Z1251 27) 57),Z2261,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4156,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1533,(R u63 Z2388 63),Z3495⟩,⟨Z897,(R u100 Z1855 100),(R Z2615 u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1325,(R u101 Z2322 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R Z694 u16 16),Z1659,(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨Z932,(R u101 Z1890 101),(R u56 Z2652 56),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),Z2152,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z463 12),Z4099,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2347,Z3328⟩,⟨Z723,(R u100 Z1751 100),Z2487,Z3616⟩,⟨Z981,(R u101 Z1933 101),(R Z2695 u120 120),Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4002,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u56 Z1195 56),Z2205,(R Z3100 u122 122)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u32 Z1501 32),Z2369,Z3417⟩,⟨(R u79 Z807 79),(R u100 Z1800 100),Z2574,Z3665⟩,⟨Z1017,(R u37 Z1972 37),Z2770,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R u56 Z2862 56)⟩,⟨⟨Z336,Z4031,Z336,Z336⟩,(R Z1282 u91 91),(R u37 Z2278 37),Z3187⟩,⟨⟨(R u79 Z648 79),Z4165,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1545,(R Z2404 u15 15),Z3508⟩,⟨Z903,(R u100 Z1861 100),Z2630,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1336 u122 122),Z2332,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2465,Z3570⟩,⟨(R u27 Z941 27),(R u101 Z1895 101),Z2662,Z3782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z473 12),Z4116,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1456 21),Z2351,Z3337⟩,⟨(R u79 Z764 79),Z1755,(R u121 Z2516 121),Z3620⟩,⟨Z990,(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37),Z3832⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4007,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u56 (R u32 Z1200 32) 56),Z2218,Z3105⟩,⟨⟨(R Z511 u76 76),Z4136,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1510,Z2373,Z3434⟩,⟨Z830,Z1810,Z2586,Z3689⟩,⟨Z1029,(R u101 Z1987 101),Z2797,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,(R u101 Z1999 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z284,Z4014,Z284,Z284⟩,(R (R Z1230 u96 96) u120 120),Z2250,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z4143,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,(R u32 Z1515 32),Z2378,Z3446⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1847 100),(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u100 Z2055 100),(R u56 Z2875 56)⟩,⟨⟨Z392,Z4040,Z392,Z392⟩,Z1305,Z2299,Z3204⟩,⟨(R Z669 u69 69),(R (R (R Z1601 u91 91) u96 96) u127 127),(R u79 Z2417 79),Z3517⟩,⟨Z922,(R u100 Z1867 100),Z2644,Z3759⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z447 65),Z4089,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2340,Z3319⟩,⟨Z715,Z1712,Z2477,Z3578⟩,⟨(R u27 Z953 27),(R u37 Z1907 37),(R u100 Z2681 100),Z3789⟩⟩,⟨⟨⟨Z139,Z3995,Z139,Z139⟩,Z1182,Z2170,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,(R u85 Z1484 85),Z2359,Z3352⟩,⟨(R u79 Z770 79),Z1785,Z2560,Z3642⟩,⟨Z1008,Z1957,(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1044 21),(R u56 Z2019 56),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z291,Z4023,Z291,Z291⟩,(R u57 Z1242 57),Z2255,Z3158⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4149,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1520,Z2383,Z3458⟩,⟨Z883,(R u100 Z1852 100),Z2604,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨Z690,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2435,Z3524⟩,⟨Z927,(R u37 Z1875 37),(R u56 Z2648 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1435,Z2344,Z3325⟩,⟨Z719,(R Z1735 u36 36),Z2484,Z3613⟩,⟨Z968,(R u37 Z1911 37),Z2688,Z3823⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3999,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3096⟩,⟨⟨Z502,Z4127,Z502,Z502⟩,(R u85 Z1493 85),Z2366,Z3399⟩,⟨(R u79 Z774 79),(R u100 Z1797 100),(R Z2565 u58 58),Z3651⟩,⟨(R Z1014 u28 28),(R u37 Z1961 37),(R u56 Z2766 56),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u56 Z2031 56),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,(R u121 Z1268 121),(R u100 Z2263 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4157,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1536,(R u63 Z2390 63),Z3496⟩,⟨Z898,(R u100 Z1856 100),(R Z2616 u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4081,Z406,Z406⟩,Z1326,Z2325,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨(R Z695 u16 16),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3566⟩,⟨Z933,(R u101 Z1891 101),(R u56 Z2654 56),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2156,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z470 12),Z4100,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1447,Z2348,Z3331⟩,⟨(R u79 Z751 79),(R u100 Z1752 100),Z2488,Z3617⟩,⟨(R Z983 u91 91),(R u101 Z1934 101),Z2700,Z3829⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4003,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u56 (R u32 Z1197 32) 56),Z2207,(R Z3101 u122 122)⟩,⟨⟨(R Z506 u76 76),Z4133,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u32 Z1503 32),Z2370,Z3420⟩,⟨(R u79 Z812 79),(R u100 Z1801 100),Z2579,Z3666⟩,⟨Z1020,(R u37 Z1973 37),Z2771,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2046,(R u56 Z2863 56)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1288,(R u37 Z2281 37),Z3188⟩,⟨Z651,Z1546,Z2409,Z3509⟩,⟨Z904,(R u100 Z1863 100),Z2636,Z3747⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z440 65),Z4085,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1337 u122 122),Z2333,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z706,(R u101 (R u65 Z1692 65) 101),Z2469,Z3572⟩,⟨Z943,(R u101 Z1898 101),(R u56 Z2665 56),Z3783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3989,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R Z2166 u122 122),Z3052⟩,⟨⟨(R u12 Z474 12),Z4117,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1475 85),Z2353,Z3339⟩,⟨(R u79 Z766 79),Z1758,Z2537,Z3632⟩,⟨Z992,(R u101 Z1938 101),(R u37 (R u21 Z2720 21) 37),Z3833⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4008,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u56 Z1201 56),Z2219,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1511 32),Z2374,Z3436⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R Z2588 u122 122),Z3690⟩,⟨Z1033,(R u101 Z1995 101),Z2798,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u101 Z2000 101),(R u56 Z2812 56)⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,(R (R Z1232 u96 96) u120 120),(R u100 Z2251 100),(R u121 Z3137 121)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4145,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,(R u32 Z1516 32),Z2379,Z3447⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1848 100),Z2594,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R Z2061 u120 120),(R u56 Z2878 56)⟩,⟨⟨Z395,Z4041,Z395,Z395⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨Z671,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u79 Z2421 79),Z3519⟩,⟨Z923,(R u100 Z1868 100),Z2645,Z3760⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z1128,(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2341,Z3321⟩,⟨Z716,Z1729,Z2481,Z3579⟩,⟨(R u27 Z954 27),(R u37 Z1908 37),Z2682,Z3791⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,(R u32 Z1187 32),Z2181,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,(R u85 Z1487 85),Z2361,Z3353⟩,⟨(R u79 Z771 79),(R Z1787 u36 36),(R Z2562 u58 58),Z3644⟩,⟨(R Z1010 u28 28),Z1958,Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2025 56),(R u63 Z2823 63)⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),(R u100 Z2257 100),Z3168⟩,⟨⟨Z618,Z4151,Z618,Z618⟩,Z1525,(R u63 Z2385 63),Z3488⟩,⟨Z894,(R u100 Z1853 100),Z2610,Z3719⟩⟩,⟨⟨⟨Z61,Z3911,Z61,Z61⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1316,(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨Z691,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2437,Z3525⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2649,Z3764⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3956,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u21 Z1142 21),Z2147,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z460 12),Z4097,(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2345,Z3326⟩,⟨Z720,(R u100 Z1749 100),Z2485,Z3614⟩,⟨Z969,(R u37 Z1913 37),(R u100 Z2689 100),Z3826⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4000,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u56 Z1192 56),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3097⟩,⟨⟨Z503,Z4128,Z503,Z503⟩,Z1496,Z2367,Z3403⟩,⟨(R u79 Z775 79),(R u100 Z1798 100),(R Z2567 u58 58),Z3661⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),(R u56 Z2767 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R Z2033 u36 36),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨(R u79 Z334 79),Z4028,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1271 121),(R u100 Z2266 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1543,(R u63 Z2394 63),Z3501⟩,⟨Z899,(R u100 Z1859 100),(R Z2618 u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R Z429 u11 11),Z4082,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1328,Z2329,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3568⟩,⟨Z934,(R u101 Z1892 101),(R u56 Z2658 56),Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),Z2158,(R u121 Z3027 121)⟩,⟨⟨(R u12 Z471 12),Z4114,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1452 21),Z2349,Z3333⟩,⟨(R u79 Z762 79),(R u100 Z1753 100),(R u57 Z2490 57),Z3618⟩,⟨(R Z988 u91 91),(R u101 Z1935 101),(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u56 Z1198 56),Z2215,(R Z3102 u122 122)⟩,⟨⟨(R Z507 u76 76),Z4134,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u32 Z1504 32),Z2371,Z3432⟩,⟨Z818,Z1808,Z2580,Z3668⟩,⟨Z1023,(R u101 Z1985 101),Z2778,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u100 Z2048 100),(R u56 Z2866 56)⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,Z1293,(R u37 Z2284 37),Z3198⟩,⟨(R u79 Z656 79),(R Z1547 u96 96),(R u79 Z2412 79),Z3510⟩,⟨Z908,(R u100 Z1864 100),Z2641,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z441 65),Z4086,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1338 u122 122),Z2335,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z707,(R u101 (R u65 Z1698 65) 101),Z2470,Z3574⟩,⟨(R u27 Z944 27),(R u101 (R Z1904 u69 69) 101),Z2675,Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R Z2167 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4118,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1478 85),Z2354,Z3340⟩,⟨(R u79 Z767 79),Z1763,Z2541,Z3635⟩,⟨Z996,(R u101 Z1939 101),(R u101 (R u85 Z2736 85) 101),Z3835⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4011,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u56 (R u32 Z1202 32) 56),Z2220,(R u57 Z3111 57)⟩,⟨⟨(R u79 Z556 79),Z4139,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1512 32),Z2375,Z3437⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R Z2589 u122 122),Z3707⟩,⟨Z1035,(R u101 Z1996 101),(R Z2802 u120 120),Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
