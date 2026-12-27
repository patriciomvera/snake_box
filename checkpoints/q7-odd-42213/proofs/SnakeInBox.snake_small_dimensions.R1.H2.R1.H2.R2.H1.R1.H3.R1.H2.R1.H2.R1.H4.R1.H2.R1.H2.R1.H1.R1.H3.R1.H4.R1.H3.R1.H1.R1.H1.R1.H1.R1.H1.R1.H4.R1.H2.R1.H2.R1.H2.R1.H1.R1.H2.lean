import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275624488) (lf 57349) (lf 57349)) (lf 3288702989) (lf 14430150867) (lf 1007667)) (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 20669964324) (lf 53332555767837) (lf 1153061709118554334)) (node (lf 10537361555) (lf 2621502) (lf 53332690051153) (lf 3522863)) (node (lf 125905692598437) (lf 1695939) (lf 15638257833) (lf 3359079))) (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 990910679573217428) (lf 17181638840)) (node (node (lf 7674566190327676371080) (lf 125359358771296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819308695) (lf 123709890977949) (lf 3260675)) (node (lf 121506840682645) (lf 11953940561512599404548) (lf 9445746396616225063072) (lf 3522881)) (node (lf 10847144904496058220550) (lf 14832771277) (lf 8389501029) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 14564384981) (lf 2072701)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 9298167940976811344028) (lf 3326221)) (node (lf 855771900466610318) (lf 14430101703) (lf 130307497435301) (lf 3342673)) (node (lf 57727649128457) (lf 14027448519) (lf 8523735143) (lf 3408255))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 97318457376912) (lf 16846135515) (lf 1153060608667254972)) (node (lf 5838659591) (lf 1135011022429913244) (lf 15101321435) (lf 3227941)) (node (lf 1368227) (lf 15637995657) (lf 127008828350631) (lf 3342685)) (node (lf 368675) (lf 6510223377) (lf 7449976913) (lf 138548129792016)))) (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 7315234829) (lf 14430134419) (lf 1666398938913718322)) (node (node (lf 9731956871) (lf 126458065109076) (lf 9731956871) (lf 9731956871)) (lf 103916265447589) (lf 68725718556749) (lf 1148555359906676926)) (node (lf 12550627475) (lf 565315) (lf 193520556818512) (lf 3424565)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 15638241449) (lf 3506535))) (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 1761367) (lf 8523849851)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819161239) (lf 123709890928845) (lf 3350935)) (node (lf 6936696433977169445004) (lf 15369674949) (lf 8634112179769926238370) (lf 3293509)) (node (lf 15503532199) (lf 15906611405) (lf 8389500973) (lf 3449251))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 1777879) (lf 1711436586065690716)) (node (lf 117110136283283) (lf 12550824091) (lf 53332690034775) (lf 3293463)) (node (lf 999903581619536014) (lf 14430036103) (lf 1062975421309026468) (lf 3473749)) (node (lf 10920940892388331913224) (lf 14966972615) (lf 8523735087) (lf 3539327))) (node (node (node (lf 2751602697) (lf 15033172035) (lf 2751602697) (lf 2751602697)) (lf 3557187603) (lf 14698569883) (lf 69827243532351)) (node (lf 14429642899) (lf 8523341883) (lf 140202833862863) (lf 3326247)) (node (lf 29140078370853) (lf 972891882010476680) (lf 1044962122311188646) (lf 3408225)) (node (lf 1433773) (lf 123709085573265) (lf 7449747505) (lf 98966515908636)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228414548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 1531274456545771588) (lf 1859795)) (node (node (lf 927837190414786694) (lf 139652204838996) (lf 927837190414786694) (lf 927837190414786694)) (lf 846777897163571364) (lf 105181121531399715726983244) (lf 17249050849)) (node (lf 156136825397260) (lf 1614019) (lf 123710025113761) (lf 3211583)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 909419) (lf 3342701))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 1540278906820018198) (lf 8523833403)) (node (node (lf 3422773267) (lf 15772450916) (lf 3422773267) (lf 3422773267)) (lf 104465954029718) (lf 123709890863261) (lf 3514795)) (node (lf 8117414157133615890572) (lf 125907840311429) (lf 59930162274341) (lf 3342663)) (node (lf 15503515783) (lf 1695823) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 3288670225) (lf 1843417) (lf 141304224768189)) (node (lf 117110136283269) (lf 139100906021045) (lf 69825498701903) (lf 3473689)) (node (lf 15100813457) (lf 8486466157489704943750) (lf 61029808365639) (lf 3408215)) (node (lf 128104447402149) (lf 16040714383) (lf 140203773452495) (lf 9664225296))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 53332555817045) (lf 1720444884026638398)) (node (lf 14429642887) (lf 17114325179) (lf 14967070935) (lf 3457321)) (node (lf 55528088969221) (lf 1044953874766004360) (lf 57731273498665) (lf 3514795)) (node (lf 1433763) (lf 15101206673) (lf 7047094321) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 186923151433796) (lf 17248886969)) (node (node (lf 10035389090457605734408) (lf 14362173526) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 846777897163456660) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 103914386186381) (lf 1613893) (lf 9445746397716005191888) (lf 3408193)) (node (lf 1368103) (lf 5167947789) (lf 1958123) (lf 3441009))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 972895731106496662) (lf 17114816731)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 1515689) (lf 139103053717661) (lf 3293449)) (node (lf 14966595735) (lf 56630687948871) (lf 13134568226422339960868) (lf 3260747)) (node (lf 22542605918217) (lf 6375989319) (lf 1135037413930598604) (lf 3506557))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 8255152219) (lf 1153060609606910172)) (node (lf 954862087049461892) (lf 139100905971869) (lf 12913288357932669026382) (lf 3391773)) (node (lf 319523) (lf 13356277897) (lf 13208364209916567142438) (lf 3539287)) (node (lf 8560081976655523119240) (lf 53331750412305) (lf 1144045712696983758) (lf 123154966773776))) (node (node (node (lf 15944059559941) (lf 1925315) (lf 15944059559941) (lf 15944059559941)) (lf 1482805) (lf 51133398294557) (lf 141304358887647)) (node (lf 18790662152) (lf 2089151) (lf 17114587351) (lf 3244331)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 15638257893) (lf 3424613)) (node (lf 1925307) (lf 6107603027) (lf 1657385142991847472) (lf 15771861020))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 7315267629) (lf 14698586323) (lf 811091)) (node (node (lf 112710479126669) (lf 117661971955796) (lf 112710479126669) (lf 112710479126669)) (lf 101716973740181) (lf 68725987057741) (lf 1153061709118554302)) (node (lf 12550643867) (lf 21475344432) (lf 1585320401457348688) (lf 3277107)) (node (lf 99517145063557) (lf 1794255) (lf 15638257833) (lf 3408231))) (node (node (node (lf 1597587) (lf 876579) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 972894631594852500) (lf 15571026104)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416508055) (lf 139103053766869) (lf 3293443)) (node (lf 103914386137229) (lf 14295867589) (lf 1859683) (lf 3547567)) (node (lf 11745435815) (lf 15906513101) (lf 7315693645) (lf 3391859))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 14564384981) (lf 1711436586065690716)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107379) (lf 9298154428528259072156) (lf 3522833)) (node (lf 999887088542466190) (lf 15503843527) (lf 1062977070778040516) (lf 3375445)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 7449927759) (lf 3441023))) (node (node (node (lf 2751537159) (lf 14228676692) (lf 2751537159) (lf 2751537159)) (lf 97318323159184) (lf 14967070931) (lf 2089087)) (node (lf 1252047976952643590) (lf 1135011022429847708) (lf 123710025162959) (lf 3309861)) (node (lf 1466531) (lf 15638077637) (lf 131407143297191) (lf 3211615)) (node (lf 483373) (lf 12396644407632502292496) (lf 7449976881) (lf 139647641436176)))) (node (node (node (node (lf 286727) (lf 1335363) (lf 286727) (lf 286727)) (lf 11879686309) (lf 14698569875) (lf 2056419)) (node (node (lf 11745239183) (lf 14227955796) (lf 11745239183) (lf 11745239183)) (lf 103916265447573) (lf 51132995575837) (lf 17249067261)) (node (lf 981886983818403986) (lf 581699) (lf 193520556802128) (lf 3473717)) (node (lf 125906229502117) (lf 1679437) (lf 1908905) (lf 3539303))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 91277957943850287122137102) (lf 52232641372183) (lf 8389615707)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 104465954128038) (lf 139103322218709) (lf 3416479)) (node (lf 8117288054694580748428) (lf 14295801989) (lf 1876069) (lf 3211591)) (node (lf 127004935774343) (lf 14832738445) (lf 68726792429645) (lf 3187075))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 15101272277) (lf 208915598770268)) (node (lf 99516339626117) (lf 16845856923) (lf 69825498701915) (lf 3375385)) (node (lf 999903581216882830) (lf 15503777927) (lf 1062977070777794724) (lf 3490133)) (node (lf 97318121824421) (lf 16040714439) (lf 7449731119) (lf 10939924496))) (node (node (node (lf 9740061023700435124228) (lf 15033983072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11289668610479358230546) (lf 16846119067) (lf 1720444884832075870)) (node (lf 1237127) (lf 8523341871) (lf 15101321423) (lf 3375401)) (node (lf 55528357437477) (lf 1044949476048404616) (lf 1071984270166769830) (lf 3440993)) (node (lf 1417379) (lf 15101206733) (lf 7315726417) (lf 10469531676)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 186923151433810) (lf 1859763)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 846777897163571348) (lf 105180088500219139439820828) (lf 141304291885280)) (node (lf 88521223397525) (lf 1630403) (lf 123709890961617) (lf 3277119)) (node (lf 8412526040113757855906) (lf 5436448781) (lf 876643) (lf 3285391))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 1540282755446259734) (lf 17114833147)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 104465551376534) (lf 139103322218653) (lf 3547567)) (node (lf 10805797015) (lf 125908377182341) (lf 13134568226422340206660) (lf 3162443)) (node (lf 8486285992611741450374) (lf 5436465223) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 401449) (lf 1794139) (lf 141304224653533)) (node (lf 810733704834072708) (lf 139100906021021) (lf 69825364451415) (lf 3490073)) (node (lf 123705863938193) (lf 14027382981) (lf 13208364209916567371846) (lf 3424599)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 140203773452463) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 15436636262) (lf 9731907717) (lf 9731907717)) (lf 1532083) (lf 68725987057755) (lf 141304358985967)) (node (lf 18790662152) (lf 17114325179) (lf 17114587355) (lf 3522857)) (node (lf 29140078338053) (lf 647245) (lf 7047274537) (lf 3539297)) (node (lf 1532079) (lf 1008921229322190992) (lf 1657385143260479568) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 119311307530437) (lf 17248755897)) (node (node (lf 97316510998665) (lf 15772336214) (lf 97316510998665) (lf 97316510998665)) (lf 12819308723) (lf 105181121531399715324264476) (lf 3219847)) (node (lf 121506572230797) (lf 55531042086981) (lf 8302034753247350751392) (lf 3440961)) (node (lf 56628003282983) (lf 7315628109) (lf 1925347) (lf 3457393))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 999917878962077846) (lf 17114816699)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 12416622761) (lf 139103053652125) (lf 3326217)) (node (lf 14966841505) (lf 56630687883271) (lf 130307766132933) (lf 3293515)) (node (lf 26940786663433) (lf 7449731143) (lf 1067481769849749676) (lf 3539325))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 6376087635) (lf 1153060609606910140)) (node (lf 954862087519248516) (lf 139100905906333) (lf 12913288357382577635406) (lf 3440925)) (node (lf 417827) (lf 14564335815) (lf 13208364209366475784230) (lf 3178845)) (node (lf 8560118005452542083208) (lf 5436465169) (lf 1144045712696983726) (lf 125353990062096))) (node (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 169328347856932) (lf 68725718605853) (lf 141304358887615)) (node (lf 18790662152) (lf 17114325167) (lf 17114587343) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 15638257893) (lf 3457381)) (node (lf 1053944579064430754) (lf 5704933395) (lf 1657384043480219696) (lf 138548935098396))))) (node (node (node (node (node (lf 286725) (lf 12080930868) (lf 286725) (lf 286725)) (lf 3020201997) (lf 14295916691) (lf 811059)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 103915996995749) (lf 53332555702301) (lf 1153061709118423230)) (node (lf 14698127515) (lf 21475344432) (lf 193520556818524) (lf 3375413)) (node (lf 125906229469349) (lf 1794243) (lf 1908965) (lf 3424615))) (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 990909030104334484) (lf 140753059381432)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819259543) (lf 121510733455517) (lf 3318163)) (node (lf 121508719730837) (lf 15369609413) (lf 6913040483) (lf 3178821)) (node (lf 127005338443943) (lf 14832738501) (lf 7315693613) (lf 3424627))) (node (node (node (lf 1543577607) (lf 15771959336) (lf 1543577607) (lf 1543577607)) (lf 3288719401) (lf 15101272279) (lf 208915598884972)) (node (node (lf 99516339626131) (lf 17047576702) (lf 99516339626131) (lf 99516339626131)) (lf 16845873339) (lf 9298167940976408625308) (lf 3211543)) (node (lf 999903581619568790) (lf 13893165191) (lf 1062977070778040484) (lf 3391829)) (node (lf 10920940892388331929636) (lf 16040730831) (lf 7449927727) (lf 3473791))) (node (node (node (lf 1140924421) (lf 14362001475) (lf 1140924421) (lf 1140924421)) (lf 1466419) (lf 16846151899) (lf 69827243663455)) (node (lf 1237139) (lf 1135011022027194524) (lf 140202833862871) (lf 3211559)) (node (lf 1859747) (lf 14564237449) (lf 1071984270166999238) (lf 3318163)) (node (lf 876603) (lf 15101206735) (lf 7449944145) (lf 10469269532)))) (node (node (node (node (lf 548871) (lf 1597603) (lf 548871) (lf 548871)) (lf 12685025453) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 13892722831) (lf 15772319828) (lf 13892722831) (lf 13892722831)) (lf 101716973625493) (lf 68725718556701) (lf 141304359002337)) (node (lf 1286173) (lf 680003) (lf 141302345490653) (lf 3506485)) (node (lf 125905692565637) (lf 5436448837) (lf 1925227) (lf 3228009))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1540282755446358086) (lf 8389615675)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 104465954128022) (lf 123709890928797) (lf 3449251)) (node (lf 8117414157133615939732) (lf 15369543813) (lf 55531981545509) (lf 3227975)) (node (lf 11745419399) (lf 15906480269) (lf 68726792429613) (lf 3219847))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 15101272277) (lf 141304224768237)) (node (lf 117108525670533) (lf 9224227824150620029082) (lf 53332690001999) (lf 3408153)) (node (lf 10805813393) (lf 118211393151111) (lf 1892455) (lf 3539285)) (node (lf 101716168335525) (lf 13893165199) (lf 69826438291535) (lf 92368640737296))) (node (node (node (lf 9731907719) (lf 15301640259) (lf 9731907719) (lf 9731907719)) (lf 1482931) (lf 9224371956933029675162) (lf 1720444884832075838)) (node (lf 14429642887) (lf 1432213954964701230) (lf 17114603743) (lf 3408169)) (node (lf 29139809902597) (lf 1044953874094915720) (lf 1908841) (lf 3473761)) (node (lf 1532077) (lf 14027432081) (lf 7315726385) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 186922681647172) (lf 1728691)) (node (node (lf 26939175837705) (lf 125358687682646) (lf 26939175837705) (lf 26939175837705)) (lf 828761849185206420) (lf 105181121531399715726983196) (lf 3162371)) (node (lf 86322065875085) (lf 1728707) (lf 141302345474257) (lf 3350935)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 1007723) (lf 3375473))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 999917878962176198) (lf 16980599003)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 12416622761) (lf 139103053717709) (lf 3383707)) (node (lf 10805764239) (lf 8412670172895966150788) (lf 13134568226422340206628) (lf 3195211)) (node (lf 1384489) (lf 6376005711) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 6376104027) (lf 141304224653501)) (node (lf 954848892909928580) (lf 103915996946589) (lf 69825364418639) (lf 3522841)) (node (lf 1335331) (lf 14564253893) (lf 13208364209916567371814) (lf 3473751)) (node (lf 6789194545579406164104) (lf 1712209) (lf 131407143362735) (lf 116557896908816))) (node (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 1466515) (lf 53332555816989) (lf 141304358985951)) (node (lf 18790662152) (lf 1564847) (lf 140202699579599) (lf 3162411)) (node (lf 55528894341157) (lf 745549) (lf 7047258153) (lf 3375461)) (node (lf 1925295) (lf 1728595) (lf 1657385143260479536) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 117112149942421) (lf 17181769944)) (node (node (lf 114908697043081) (lf 138552827412566) (lf 114908697043081) (lf 114908697043081)) (lf 12416606375) (lf 123709890978005) (lf 3227907)) (node (lf 88521223348365) (lf 55531042021381) (lf 9445746397716005191840) (lf 3473729)) (node (lf 56627600613383) (lf 6241755149) (lf 2056427) (lf 3482023))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 999917328870719638) (lf 16846119099)) (node (node (lf 12013723795) (lf 139653412798566) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 9298167940976811344076) (lf 3178765)) (node (lf 12819062935) (lf 12027664488512300269574) (lf 130307766132901) (lf 3342667)) (node (lf 26940786647049) (lf 5302181903) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 97318457409704) (lf 6376087579) (lf 1153060609606779068)) (node (lf 1237015) (lf 851282596235411612) (lf 123710025195735) (lf 3490077)) (node (lf 811043) (lf 15638077639) (lf 131407277777095) (lf 3277149)) (node (lf 8560118009301034123400) (lf 6510223437) (lf 1076488969238724782) (lf 126453501706256))) (node (node (node (lf 9887797121271134789636) (lf 16913031292) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 20669964338) (lf 53332555767885) (lf 141304358756543)) (node (lf 2293768) (lf 21475344432) (lf 9371954918371161194702) (lf 3309867)) (node (lf 99517413531813) (lf 1679555) (lf 128108608659625) (lf 3506533)) (node (lf 1417261) (lf 6107619411) (lf 1007715) (lf 139648446742556))))) (node (node (node (node (node (lf 548869) (lf 548899) (lf 548869) (lf 548869)) (lf 7315234853) (lf 14698602707) (lf 679987)) (node (node (lf 918820095555379332) (lf 125358553464916) (lf 918820095555379332) (lf 918820095555379332)) (lf 103915996995733) (lf 68725987057693) (lf 1153061708313116862)) (node (lf 120407060603027) (lf 2621488) (lf 1585320401457348688) (lf 3391797)) (node (lf 125905424130181) (lf 1925339) (lf 15638241449) (lf 3457383))) (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 990910679573102740) (lf 2056315)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12013854871) (lf 139103053766813) (lf 3326211)) (node (lf 121508719730829) (lf 13758931077) (lf 15504023779) (lf 3227973)) (node (lf 11342766215) (lf 15906480325) (lf 8389501005) (lf 3252619))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 401455) (lf 15101272279) (lf 208915598884956)) (node (node (lf 117108525670547) (lf 139654889193596) (lf 117108525670547) (lf 117108525670547)) (lf 16845889723) (lf 1826911) (lf 3277079)) (node (lf 999903581619568782) (lf 15503909063) (lf 1044961022799544484) (lf 3424597)) (node (lf 10920940892388331929608) (lf 14027448463) (lf 8523735119) (lf 3506559))) (node (node (node (lf 2751537157) (lf 14362894422) (lf 2751537157) (lf 2751537157)) (lf 3959857203) (lf 14967070875) (lf 69827243663423)) (node (lf 14429642899) (lf 1564735) (lf 15101321431) (lf 3227943)) (node (lf 1351717) (lf 1044953874766020804) (lf 1071984270166999206) (lf 3375457)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 7449944113) (lf 92369446043676)))) (node (node (node (node (lf 548883) (lf 14227767331) (lf 548883) (lf 548883)) (lf 15906250925) (lf 1744981) (lf 2056371)) (node (node (lf 13892706439) (lf 138552693194836) (lf 13892706439) (lf 13892706439)) (lf 103915996881045) (lf 68725718491165) (lf 17249067233)) (node (lf 156136825397274) (lf 811075) (lf 141302345490641) (lf 3522869)) (node (lf 125906229436549) (lf 6241787981) (lf 893035) (lf 3309933))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 1540282755446358038) (lf 8523833435)) (node (node (lf 5570224147) (lf 15301697636) (lf 5570224147) (lf 5570224147)) (lf 101167016493206) (lf 139103322218701) (lf 3482023)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 57731139018789) (lf 3293511)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 110016824868412175078228012) (lf 3375485))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 401453) (lf 1777877) (lf 141304224768221)) (node (lf 117110136348821) (lf 103916399665309) (lf 69825498701911) (lf 3424537)) (node (lf 15100813469) (lf 127008023044231) (lf 61029942616135) (lf 3359063)) (node (lf 92919941079177) (lf 16040845519) (lf 69826438291503) (lf 98965710602256))) (node (node (node (lf 11342520455) (lf 15302418532) (lf 11342520455) (lf 11342520455)) (lf 12550840499) (lf 1810525) (lf 1720444884831944766)) (node (lf 1761431) (lf 1564859) (lf 140202699612375) (lf 3424553)) (node (lf 55528894308389) (lf 1044953874766020744) (lf 7047274597) (lf 3490145)) (node (lf 1925293) (lf 123709085556881) (lf 7315529777) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 1531274456545771588) (lf 137454121795762)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 846776247694688404) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 103914386186389) (lf 1859779) (lf 141302345474209) (lf 3375425)) (node (lf 8412526037914533249156) (lf 7315497029) (lf 1941739) (lf 3408241))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 999917878962176150) (lf 16980598971)) (node (node (lf 12013707411) (lf 15435915366) (lf 12013707411) (lf 12013707411)) (lf 1515701) (lf 121510330736797) (lf 3178761)) (node (lf 12819112087) (lf 1630279) (lf 13134550210374361710628) (lf 3244363)) (node (lf 26940786663461) (lf 7449747535) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 401425) (lf 6241869907) (lf 141304224522429)) (node (lf 954862087519248530) (lf 139100905971885) (lf 12913153249393756520526) (lf 3293467)) (node (lf 303139) (lf 15637995717) (lf 13208337187768711561254) (lf 3490135)) (node (lf 8560118009301034123428) (lf 6510223439) (lf 140203773255855) (lf 117657408552976))) (node (node (node (lf 11342585993) (lf 1597547) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 68725718605909) (lf 141304358985919)) (node (lf 2293782) (lf 17114325167) (lf 14967038159) (lf 3195179)) (node (lf 55528894275589) (lf 745551) (lf 1621353597059760168) (lf 3391845)) (node (lf 1532067) (lf 5839167571) (lf 1657385143260282928) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 990910679573217476) (lf 17181769912)) (node (node (lf 6493974569610265067656) (lf 139652339056726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819308711) (lf 139103322218715) (lf 3252619)) (node (lf 103914654638229) (lf 11953868503918561476612) (lf 9445746397715736690848) (lf 3506497)) (node (lf 10846892702916925472774) (lf 14027432133) (lf 1941613) (lf 3539313))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 123709622509781) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 4228341787) (lf 8265136760400524181660) (lf 3293453)) (node (lf 14966841487) (lf 12027736546106338197510) (lf 128108474179749) (lf 3178833)) (node (lf 57727112224777) (lf 7449862223) (lf 1957999) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318457409680) (lf 14967087323) (lf 1139548160517701820)) (node (lf 5838659603) (lf 1135011022429913260) (lf 140202833862875) (lf 3522845)) (node (lf 1351843) (lf 14564253833) (lf 128108608413863) (lf 3293533)) (node (lf 8560118009301034107016) (lf 53331750395921) (lf 1144045712696787118) (lf 9664552976))) (node (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856932) (lf 68725987057749) (lf 140204578824383)) (node (lf 1270064576834265106) (lf 21475344432) (lf 1843297) (lf 3326251)) (node (lf 95119098552453) (lf 1794253) (lf 1908967) (lf 3539301)) (node (lf 3288703013) (lf 5839151123) (lf 1007699) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232619c84cd0859 0x1b3c465c7a90ed5 0x233e13682ac919b 0x234606581830531) (w 0x10ba469c6290cdd 0x84c09448d587ee 0x17fc20848d78422 0x17fc33748d98c86)) (q (w 0x23762c1836a91b7 0x1e5c3bbc7b30eed 0x1ad43a7843291bf 0x13d421a48e18d96) (w 0x23963df874e91c7 0x1da4473c7b30f61 0x23ae282864311d3 0x42476c5ab0906))) (q (q (w 0x242477c06300ce 0x184c2b348f1847a 0x23d62e0866c91e7 0x1b2a47bc60d0d01) (w 0x13841c448f991ca 0x181c21748fb89d6 0xf4063802491fb 0x108247fc41f0842)) (q (w 0x1962480c6590c1a 0xfdc20949038c66 0x241e3df87bc920b 0x31409449098f5e) (w 0xd0421d490b8202 0xcac211490d89c6 0x239c3cb490f81a2 0x244e2f986431223)))) (q (q (q (w 0x42a48ac60704f9 0x240a085c27504e6 0x217442f89178d16 0x246e29285529233) (w 0x1b6248ec44f109d 0x162c31246d98f66 0x1d3c3df8742923f 0x1c62491c42d1243)) (q (w 0x1eb439a49258f66 0x24a6319865c924f 0x1ef4495c7bf0ecd 0x1822497c509125b) (w 0x18723d0c6b50f42 0x1ea438449318d16 0x1e1c3ce87549267 0x24de17c82b0926b))) (q (q (w 0x1d1249cc2f90559 0x24f63b4893b8f66 0x15a2495c92b0e9d 0x1dc43b7493f8352) (w 0x14244a1c71f1283 0x251e4928706928b 0x1d1a4a4c3470871 0x105c36d894b8f52)) (q (w 0x139c21b46db8222 0x253e2ff866a929b 0x196a4a8c323083d 0xd2421d49538c66) (w 0x7ea4abc4f912ab 0x57c0be81851162 0x256e3df871692b3 0x1eba4aec68d1251))))) (q (q (q (q (w 0x24cc140495f8f7e 0x7ea4b0c2fd0e36 0xc8c213496382fa 0x11bc2cf865e92cb) (w 0x99c33582ec92cf 0x1efc3ca49698c02 0x188a4b6c78112d7 0x1a94364496f8b16)) (q (w 0x1b2635886dc8d4b 0x14224b8c32910a9 0x1d9439d49738ece 0x25d60f383790dfa) (w 0x3244bbc2710525 0x79c35486fe92f3 0x25ee30285368dff 0xc124bec2d90cb9))) (q (q (w 0x260638d897f85ce 0xe224c1c4b90841 0xa4a4c2c4a5096e 0x82c0fd498784da) (w 0x262e3d987069313 0x26363a587710e19 0x264620a898f84fe 0x264e3bd879d0e91)) (q (w 0x142a4cac537082a 0xd2421c4997927a 0x266e13a80249333 0xa4a4cec1a90ad5) (w 0x68c158499f85b2 0x268e17881fa9343 0xc144adc95b0f79 0x269e4a38306934b)))) (q (q (q (w 0x1d2a4cbc9970831 0x1a2c30f49a98ee2 0x26b615d861e9357 0x76a4d7c6150871) (w 0x19824d8c15f02c2 0x139c21d49b38b3e 0x26de3df8780936b 0xaba4dcc62f0cdd)) (q (w 0x18d423649bb8c2a 0x26fe2538388937b 0x79a4e0c6070829 0x25ac3de46fd8dfa) (w 0x7724e1c66d12d7 0x11b24e2c5830356 0x23d2083c40b020e 0x121c08849c792b6))) (q (q (w 0x5840b182ae9393 0x267e136899e9397 0x9f4499c9330f69 0x273e2438647139b) (w 0x1ed247fc98511fd 0x269c14049858f52 0x274e0b789d184a6 0x20ea4eac5a10c95)) (q (w 0xe224ebc1a913a6 0x108c21384030752 0x73410a81910076 0x225419485430a8e) (w 0x226c0b0885113ae 0x118430b41cd8c46 0x188c15b81cc93af 0xc8c066842693b3)))))) (q (q (q (q (q (w 0x10141c48025096e 0x259247fc8ff0806 0x94c18349db896e 0x277e03f809e93bb) (w 0x27861ea806106e1 0x19124f1c46f0c8d 0x193c30b49e59212 0x249649287b093cf)) (q (w 0x1ecc37649e98602 0x7144f6c70713d7 0x27be129857504f6 0x1ea438d49f182de) (w 0xe9c2de49f38dde 0x119e23384fc93eb 0x27de0a481410792 0xe224fcc3290a8d))) (q (q (w 0xadc31149fb8806 0xa024ffc44f13fb 0x280635581670e0e 0x712501c29f0295) (w 0x11bc20f4a0582ce 0x28263d48752940f 0x28362168a0b8f86 0x1a72507c6330d01)) (q (w 0x4437c8a118f4e 0x151c10a85bc9427 0x8540ef4a158a86 0x7ea50bc5bd041e) (w 0x1ea43774a1985ae 0x28661688a189437 0x44508ca110e6d 0x5340854a1d86f2)))) (q (q (q (w 0x42e15681490296 0x9d430b86770559 0x258e4b18294943f 0x1cda510c3331429) (w 0x28441bc4a238f4e 0x28962fe85349423 0x10b2513c26d0529 0x129c2364a29899e)) (q (w 0x16c42a14a2b820a 0x28be2d88544945b 0xb4e16982db03f5 0xeba4dfc4bb137d) (w 0x7ec01285b7007a 0x41408180b50712 0x26fc1698131025e 0x9431a81069463))) (q (q (w 0x28c4041807f0712 0x14da519c14d137e 0x1aa43534a3582de 0x1aa613880c28d4f) (w 0x77c2a3820f13e9 0x27d615d81850a8a 0x7ea51bc6390c2d 0xa5414982ef0422)) (q (w 0x9251cc26d119e 0x9cc30b4a3b818a 0x28fe3b48504947b 0x25da3abc7710ead) (w 0x3144cf4977818a 0x290e0b781c49483 0x9cc0fd4a458aea 0x2926065899e948f))))) (q (q (q (q (w 0x1ad4525c7670a09 0x293e2168a4d8e9e 0x185a528c47f07ee 0x118e27e84630c6a) (w 0x7ea27ec4810825 0x18d431b83890b6e 0x26fc16986610cba 0x23a6474850a937f)) (q (w 0x28fa529c93d0a09 0x27a43234a3f8d56 0x9f44a3830094ab 0x191c51f87b094af) (w 0x189c52cc47f147f 0xa7c3438683098e 0x297617c868294b7 0x158c2af8a5b0c3d))) (q (q (w 0x297e221861c94b7 0x220c530c44f0c39 0x167c2a1888694c7 0x1ec43778645148a) (w 0x1c6438d86ab0d5a 0x24743138253060e 0xa7c15b88390d06 0x187c22783550352)) (q (w 0x158c2b081990c3a 0x7ea52dca5b0abe 0x113c4414a658c76 0x29a6492864494cf) (w 0x157c5314a6b860e 0x19142f0850894c7 0x1ef43d8876f0cd6 0x1c7c35a86ab0d62)))) (q (q (q (w 0x29b631487170e32 0xc1c129844f1071 0x1912536ca6d14df 0x133c5364a718b52) (w 0x298e2af861d14c6 0x298c536c44f1121 0x298e0d4855f0c3a 0x298a36ac6b30da9)) (q (w 0x13c421b4a63868e 0x94c2d08a6a94e7 0x298e52d8a6294eb 0x190a53bc3e10a11) (w 0x252c3da4a798b42 0xc64321841914f7 0x29f62a285470b3e 0x29fe32385ff0825))) (q (q (w 0x1ab435887b50e96 0x42384c7090e1a 0x22d23a5c69f0d3a 0x18040b3816f14fa) (w 0x11fc384827d0502 0x1ab43a3841294fb 0x9f43da86070e8f 0x3f2540c7090c8e)) (q (w 0x29f44244a838d9a 0x296c0d485610abe 0x24845144a7d94c6 0x2a1e1fb8413150b) (w 0x104a4f5c9eb0e89 0x1c1c3a2827f0c0e 0x298c23f8a809513 0x51253eca7d0c52))))))) (q (q (q (q (q (q (w 0x133c5284a8b8206 0xcdc1a3885114a3 0x298c53e861f056e 0xadc42f4a638abe) (w 0x29f430f8a63151b 0x3da52dc55f14b6 0xe5c3214a6381ba 0x6bc52382ac94fb)) (q (w 0x9b41484a8f82c2 0x1bbe46586ee9523 0x2a3c13982c70c2d 0x232e0d7816103f6) (w 0x7ea379c6b30de5 0x1acc38741a5834a 0x284e50981e68d67 0x289a549c18b1521))) (q (q (w 0xc642a34a95856e 0x1d14544841902ce 0x1c26384827c952f 0x20cc540ca810c02) (w 0x2a6e23f8a809533 0x104a54ec6f903cd 0x2a863218a9f94f6 0xde2551c5fd0a65)) (q (w 0xb3c0fd4aa58e6e 0x249432542cf85aa 0x183c1628962954f 0x17fc32349638b3a) (w 0x1d143d884111553 0x1e743cd4aab8d56 0x17ec556c76d0f37 0x131c3444aaf8a16)))) (q (q (q (w 0x22cc34588b49563 0x2ad6082846c9567 0x1b3255bc63909e6 0x3f455cc7070f66) (w 0x2af61298a449577 0x1d1455fc9c104fd 0xec1494ac18e0e 0x2b1610882929587)) (q (w 0x2b1e14886510c2d 0xb32564c2b71521 0xadc4674acb8206 0x2b3e2d98544959b) (w 0x151c568c3190829 0x2b56300866e95a7 0x4256bc93b0d99 0x104a56cc6970d2a))) (q (q (w 0x1b3456dc6ab0e8a 0x1fec24080fd15bb 0x5840d78ac9059e 0xd1c44e83f71182) (w 0x2b8638c830695bf 0x2b963a28ae38d56 0x1fec573c4810826 0x6f40d78ac9059e)) (q (w 0xfdc4608161108e 0x59c56f81a902ce 0x22ca56fc347113a 0xec51d4ae98aea) (w 0xadc1678ac90526 0x2a1c4634a3b84da 0x9405c80b3143e 0xcdc56482930076))))) (q (q (q (q (w 0xadc30f826d0ac2 0x28ec3fd84810abe 0x58402e88c1035e 0x1bb40e24a1f8626) (w 0x1d1435582530aea 0x185a575c3f70826 0xb145668aed817e 0x62c01281fb0582)) (q (w 0x2bac4598547031e 0x28ec3fd8481143e 0x9b4423862306aa 0xc4c0d481af056e) (w 0x157c02e819902c2 0x23041a3889d0ac2 0x1e743784a1f95be 0x70c577c6d115bf))) (q (q (w 0x1a7c34e88ef01fa 0xe2c578c3790e6e 0x18e412983430712 0x133426488c70d12) (w 0x10b451480df098e 0x66419b83130862 0x20ac46088bf0ac6 0x2af41904af390f6)) (q (w 0x4434a86970e4a 0x2bd6016806301be 0x2b0407e80f708fa 0x1aac36586eb1512) (w 0x2b063a787510d6a 0x6a414f884715e6 0xfdc43d882b0332 0x23e647c843095ef)))) (q (q (q (w 0x1c6407e81bd060d 0x10543a286ab0d9a 0x5bc45985470632 0x15842af81a9108e) (w 0x217457b816707ee 0x2bde1a3889d143e 0x3f407b8af50829 0xfdc36586eb0e86)) (q (w 0x151c4594af588fa 0x2bca57cc16702de 0xfdc51488c705f2 0x2b0419b81a9108e) (w 0xd540d4884715f2 0x287c42e8af70c46 0x22742b0855f0332 0x287e43d882b068e))) (q (q (w 0x10ca560c4810a09 0xbe43444af381ba 0x9fa57cc4c715ef 0x17ac2854afb8d66) (w 0x3741738acc8bd7 0x1b3438c80f70602 0x104c3a286ab15fb 0x9b415b893895ff)) (q (w 0x29962ce8a649603 0x191c28286271561 0x1aac35887b10ede 0x2ac618387190e3e) (w 0x20cc1298b0385f2 0xfdc2b181a915fe 0x2bfc42f4b0588fe 0x2bfe1fb847f160a)))))) (q (q (q (q (q (w 0x104c582cad701ed 0xcdc5288afe960f 0x55c0ad827e95ff 0x2bfe54d8afe9613) (w 0x1aac3a287b114fd 0x2a6c428847f15fa 0x287e1a38a1f15fe 0x28ee0b081af1475)) (q (w 0x1fba57ec3190821 0x5bc44a4aff9476 0x2a265718a971512 0x157c0d4883b04a6) (w 0x2a1e19b8a870ac2 0x212454bc71913b9 0x1d140d486ab15c7 0x2a1c44f83f70826))) (q (q (w 0x151c5594a878d16 0x2c2e320816702de 0x9a421684cd15e1 0x105418c8b0b04fe) (w 0x2a5c35587070e8a 0x94c57a86b50e9e 0x20bc43f81a91092 0x15842af81991186)) (q (w 0x2a1c238847d0d16 0x2bd2578c33707ee 0x105418487051612 0x1aa57ac3f70e86) (w 0x1a5c35b8af507c2 0xb418480110d2a 0x105428480df01c2 0x1d9c07b80fd1612)))) (q (q (q (w 0x1ad436587050e86 0x2bc42678a290e9e 0x2a1c0cc833707ee 0x2bd6082838895e3) (w 0x534518812f07da 0x1ea43674a3185a6 0x3dc586c71b1617 0x9403f8a30961f)) (q (w 0x3da588c89b0156 0x1dac35686cf01c6 0xde426883d70a12 0x1a6c34f86c50e6e) (w 0x2c4447786990d3a 0xc4c03180690fae 0x1a6e43288131132 0x7ec08282730599))) (q (q (w 0x28bc567864d0712 0xb9c0b388950a8a 0x1bc418281c3157a 0x1b4435686af0e36) (w 0xd0c34d80fd0d9e 0x6bc41d82d304a6 0x226c44f87ef0352 0x120423e847115e2)) (q (w 0x5841898a8708de 0x15842af805d0332 0x266c231469b8d16 0x1f3c5188a3300fe) (w 0xf541f083430fd2 0x1414284846f0902 0x1d3c0d786b50ece 0x216c1fb84cf1452))))) (q (q (q (q (w 0xcdc189885110be 0x158402e816109fe 0x2904524802488c7 0x28be38b83069337) (w 0x28a4518c74f0d6a 0x266c3f387fd04a6 0xcdc18981a9056e 0x1a6c231805d02c2)) (q (w 0xfdc1a38a1f0d16 0x133c5268a289337 0x29361fb8b069467 0x59c0c58aeb1169) (w 0xbbc0fd82d71592 0x212452680dd159a 0x28cc46281a9035e 0xcdc1fb899b0902))) (q (q (w 0x1a6c231819902c2 0x266e1a38a1f0d16 0x94c1828adb0e31 0x6a4566883b05ce) (w 0x266c345869b08c6 0x29362408a1f068e 0xd541a183af0711 0x1934327821306b6)) (q (w 0x185c56386230c6a 0xfd413682b71196 0x15842af8313149a 0x1a2c44d869b08c6) (w 0xd6e50f83471336 0x94c47781670385 0x9b415b883b158e 0x6641fa83fb0352)))) (q (q (q (w 0x1a74209881310ca 0xf741bc87370d3e 0x141428584d10996 0x1abc3a2876b0de2) (w 0x1b3c36886ab0d5a 0xd6c06e80f70d9a 0x219434d84630ac2 0x266c345889f1132)) (q (w 0x2bfc2408a1f068e 0x1a6c231899b1136 0x287c02e83130d16 0x18cc341435b868e) (w 0x120452984fc8c9b 0x1abe1fb8a288d37 0x94c3f784811511 0x1b3e44d883b137e))) (q (q (w 0x26fc1298ae70ff9 0xfdc35788c51092 0xcdc18984630d9e 0x19342b0855f02c2) (w 0x6a40d782b7053e 0xd6c1a1861f0ac6 0x1d3c1a3855f143e 0x1b3e27e87fc88c7)) (q (w 0x227c46283f7137e 0x5840d7829f0c9a 0x11bc519476b8c3e 0x167444d865907ee) (w 0x1804335499b8b2e 0xde40b783b704fe 0x1f0c39287370642 0x1a7435686970d3e)))))))) (q (q (q (q (q (q (q (w 0x142423e84710d2a 0x19c47784150ea6 0x1abc2678a3301be 0x1fac3fb87e707ee) (w 0x1a563f787e90fca 0x214434bc91509f9 0x1a542408505099e 0x266c4df80f701fa)) (q (w 0x1dac0d481af056e 0x158c0b083370626 0x287c1ad83430c3e 0x1c1436583470abe) (w 0x118c35a87670e86 0x118e1a38a6686b7 0x157c30e871714dd 0x150c4e988868d2b))) (q (q (w 0xd542db891d1072 0x18d41898389089e 0xd0c2ce863703f6 0x1d3c21683f50c2e) (w 0xcdc26786950d6a 0xadc30e835b0ac2 0x157c30f8161053a 0x193430e835b14da)) (q (w 0x157c30f81af053e 0xd6c23181a90ac6 0x220a34ac55f0c3a 0xc942a1469d868e) (w 0x28a44d389148d3f 0xd1c4418a31066e 0x213c0d4883904a6 0xd6c34a868b1122)))) (q (q (q (w 0x94c51746ad856e 0x1d2a3a9c8390e6f 0x79c01286f9004e 0x232c15681fd04ea) (w 0x38417382e905d6 0x236c1fa83ff01ba 0x1d3c3de8a290866 0x118c26787530d6a)) (q (w 0x58419b83130352 0x2184407856100ba 0x1a2c448888d1116 0x1a542af86ad0c46) (w 0xd0c4ec446386b6 0x1ab62b0855f0626 0x1be6267844f068e 0xe223a9c44f08c5))) (q (q (w 0x185c31a864f12a2 0x14241ea83708c9f 0x1ad421387670066 0x943a7846f0646) (w 0x10145148a330712 0x211432783f50806 0x14223b5c3370626 0x1d9c36580fd13c2)) (q (w 0x266e4fd864e9197 0x266c4588abd10b5 0x1bac46583230652 0x185c2ce864e9197) (w 0x1ad43a78a2907ea 0xd0c356876b1196 0x1d4c311829d068e 0x58419b83130352))))) (q (q (q (q (w 0x15842af805d0332 0x1ab634a84630df2 0x1be6355870704f9 0x109c559803b13f1) (w 0x12d419189d3004a 0xa74327899b080a 0x21241a1844f0c46 0x1ab442f88c50352)) (q (w 0x157c02e81610626 0x1a5434586410ac2 0x157c4ff464f88c6 0x118e231864f0d2b) (w 0x151a327c44f0c45 0x2c3407d46ad8666 0x121c5814753860e 0x1dbc28284cf1122))) (q (q (w 0x121c183871f0d62 0x223c2b1869d04a6 0x1ac6231835b0d2a 0x1a5435881a91071) (w 0x28ec3f646b186b6 0x223402e83130d62 0x28da34ac35b0d2a 0xd0c19283890816)) (q (w 0x22342b083131122 0x198c34946b186b6 0xfc01282750d62 0x168444385430a8a) (w 0x58427f83130b3e 0x118c4478a5b00ba 0x1ac61ad855f0ac2 0x20e43b5c25314d5)))) (q (q (q (w 0xd6c231888f0352 0x2be421646b18d62 0xc1c38b86b50e9e 0x189c314889104a6) (w 0x20e42b186b10bfe 0xcdc231888f0352 0xd6e1ad869d06b6 0x23fa34ec1010259)) (q (w 0x1740b08313089e 0x20412d80a88d63 0x180432346b5829a 0x1c1c3d8874f84fa) (w 0x232e3b487078d56 0x1a2413282e714ad 0x23fe20186390c2e 0x266e219892b0a11))) (q (q (w 0x121c4e786071465 0x28044fc49bf8c52 0x274c18388b30e32 0xd6c2b0855f04a6) (w 0x276623181a9108e 0x1ec403086ab1505 0x11bc1d0864706e2 0x189c3068323083e)) (q (w 0xe2431c86928d57 0x13fc189844f0d56 0x118c2af83430b3a 0x2122355c9d906b6) (w 0x185a3d8c83b099e 0x30a4f0c40504ea 0x1a224fdc0c70202 0x94c5584a0185e6)))))) (q (q (q (q (q (w 0x28be267885f143f 0x1dbc3b8871f13b9 0x1fa42438a2f0a0a 0x214442d88330d62) (w 0xd1c1a186950ac6 0x113c311829f0572 0x1d3a517c35b0abe 0x23ba3a7c7b90e1a)) (q (w 0x230c417887f1422 0xc8c1c488ff0f62 0xf5426384cd06e2 0x18406f845d0726) (w 0x43c088850b0a0a 0x1b743b780fd01ee 0x26fc3a787710da6 0xc4c19b8487039a))) (q (q (w 0xd1c34a85630ac2 0x113c31183430572 0x736517835b0abe 0x11765198a1f0ff9) (w 0x27e436ec9d30fe5 0x117423784270076 0x185c01283f50656 0x1aac3f387ef13c2)) (q (w 0xcdc0b086b1039a 0xd1c2b185610626 0x298414f829d0572 0x113c311805d0686) (w 0x736517835b0abe 0x11765198a1f1189 0x121c21380cd0ff1 0xfd4195845d08de)))) (q (q (q (w 0x21144f08617004a 0x5840e6859d1136 0x158c2b08313066e 0xa7415c834700ba) (w 0x157c2278623053e 0x276442e41cd86b6 0x7362318695039a 0x4b21adc7bf0dd5)) (q (w 0x2d40a1445d820a 0x1a56200843688c7 0xb2616582c90c2d 0xb2e1bc89270ec5) (w 0x18ec50044db89b6 0x24611b80908d57 0x1bc4322879d0f6d 0x16844f88abd0c02))) (q (q (w 0x1bc610882e28d63 0xb923b7c0bf0819 0x17d2170c2e103da 0x914172c66b12d6) (w 0x273432242458b92 0x22842da85428ff3 0x20f442988a90d62 0x18741c4835508a2)) (q (w 0x167431c8a650792 0xadc32686830d0e 0x6640d481af053e 0x15842af831302c2) (w 0x157c30f81cd0ac6 0x23fe228861c91df 0x157c0e688ef1156 0x249e15b861e91df))))) (q (q (q (q (w 0x5240a283cd15e9 0x146a4dfc31311f6 0x16d40c849cd89ce 0xdc42a18547006a) (w 0x276622883eb064a 0xfdc4f8cae50829 0x285418c83291122 0x22d41a3889f13b2)) (q (w 0x66442482530d62 0x23142b0855f02c2 0x22ac34888c704f2 0x27660d488ef039a) (w 0x28062a383a70a89 0x157c4ec89fd10bd 0x27660e688ab08a2 0x18e41c485b50d3d))) (q (q (w 0x584355868903f6 0x158c2b0855f0626 0x23bc4ec868f114e 0x1a7e0d78343039a) (w 0x186c508c03506e1 0xe8c2da8a8f0322 0xe2419285470a86 0x157c189816109e6)) (q (w 0xd0c0da88a70ac2 0x214c35888a10d3e 0x1a3c0cc868b1152 0x3740e688ef13b2) (w 0x37458089d905f2 0x2c3c183455f93b2 0x157c34fc2530ac3 0x157c0d4883c8abf)))) (q (q (q (w 0x23bc4ec868f039a 0x1c2624687088abf 0x52a3dfc7bf0ee9 0x42617780e50212) (w 0x23be13f86050a69 0x1c8c3d4870f0ef2 0x191a387c7bb0f6a 0x17d24ecc90514f6)) (q (w 0x1dbc30b49c39386 0x16741c3859b10f2 0x21e630185528edf 0x12344824a1f8862) (w 0x28c62e0866a945f 0x1ef251bc48d0825 0x25ac2fc47bd8f7e 0x28ee3d487c28f7f))) (q (q (w 0x15a2526c44d0c41 0x1de2529c5790a4e 0x2b0c5644985930a 0x10d2533c26d14b7) (w 0x10e2536c40709ba 0x2a0e0748a6f8812 0x248646a89210825 0x3d2543c4ed0d09)) (q (w 0x2b7407a4a898daa 0x19144af878081eb 0x257e29285a10aaa 0x1144558c5850c45) (w 0x123454f86469587 0x24d42184a9f8c52 0x6541484ac78ab2 0x1e0a56ec1ed04de))))))) (q (q (q (q (q (q (w 0x1741574ae58f66 0x130c28c4aeb80b6 0x2bd61e585de95e3 0x173e2e685cf12e9) (w 0x2bfe2fa896d0aa5 0x188a581c5270acd 0x2c462288b0f8afe 0x1e142fa87a90f31)) (q (w 0xab411a81b28f33 0x1552589c6151376 0x17044af47998f32 0x237c2fa4b158c52) (w 0x2c662fe8552962f 0x12bc58dc3eb0a41 0x105c53d8648963b 0x2c8618d85ab163f))) (q (q (w 0x14ca3bcc7a90ef1 0x28ec3c249939326 0x213442d88fa9477 0x1e1e3ce878691f7) (w 0x155c3a2cae50e89 0x2c8e273851e95cb 0x2c9626e84a10a39 0x19121adc35b0f01)) (q (w 0x1e743bd47818b42 0x1e762bc86228ef7 0xa5414982c10de1 0x8fe045823e8de3) (w 0x2c9e17380dd0559 0xeba594c1af0555 0x1a52595c59f0632 0x17044444695887e)))) (q (q (q (w 0x26261178988965b 0xa52597c6130521 0x1a9c0084b318c26 0x2cce272843a8d4f) (w 0x29a59ac08b0291 0xbdc4d14b378112 0x2ce60f982e29347 0xaaa59dc18f0529)) (q (w 0xbdc3418b3d8472 0x8d41574b3f8c66 0x19c25a0c26d119e 0x17045a1c30312b6) (w 0x18dc5a081fa968b 0x2d262928554968f 0x10da562cac50529 0xb9c1584b4b89ca))) (q (q (w 0x2d3e3388b4d8332 0x1c825a8c5c10be9 0xb9c15547218e46 0x2d564d188ce96a7) (w 0x191a51ccb411471 0x2341e94b578c52 0x9b459f8a1896b3 0x108c194819496b7)) (q (w 0xfdc54f4b5d852a 0x2d8605c861696bf 0x6c5b1c01301a9 0x2d9e02c82aa96cb) (w 0x1e125b4ca3b0ce1 0xfdc49047858f52 0x168455383029243 0xde4511872696d7))))) (q (q (q (q (w 0xbcc3424a238642 0x652179ca6503f6 0x23c25b6c0390426 0x15c04848f187a2) (w 0x2db60af8b6c8123 0x176231fc59d0c7d 0xc4c1a845d98b32 0x17762cc85dc86a3)) (q (w 0x14a22edc5990bb5 0xc542064529862e 0xcd61888334881b 0x6ca486c4451219) (w 0x16642ef41b382c2 0x16e62cb85b88bbf 0x16f22ddc5970b75 0x57c0ca45bd8b2e))) (q (q (w 0x6460af8190832b 0x64a0cbc15f032d 0x57c4c4419382be 0x2bd62cc8af49313) (w 0x6822d7c58f0b5d 0x5640cf41a182b2 0x9ae0ad826a833f 0xcf2190c3090641)) (q (w 0xc2c19f433d8616 0x5e60ab8178867f 0x5ea18fc309063d 0x3b44ab417b82ae) (w 0x271603789c492af 0x25ba533c2b714cd 0x165c50b4b6f8572 0x26fe0a789be942f)))) (q (q (q (w 0x2c520fbc1f715b9 0x12245904add8ade 0x173e2c885ce962b 0x424afc56f12bd) (w 0x1a6400846a38d46 0x4635080108d33 0x79a350c6f503cd 0x1bec0f346f58dee)) (q (w 0x8ae380822a83cf 0xde2135c70304d5 0x1cd41bc46f78e66 0x1c0639c83788df7) (w 0xde2381c73b06f1 0x1e8c30443798e7a 0x18263d286088e67 0x1822399c7b30e65))) (q (q (w 0x1dc436946098f52 0x1b7e39186de8da7 0x8aa361c7230d85 0x1eac350422b8e46) (w 0x1bde3d586f68d43 0x1bd234cc7ad0d31 0x1eb437d46f58f5a 0x1b863d386e08df7)) (q (w 0x1c9a373c7a70dcd 0x1e9c39647238f4e 0x1cb63d3878c8e4f 0x79a008c7930021) (w 0x1e4c38041e78f26 0x1ae63b286b88e03 0x1b5a35fc7650d7d 0x1d9439446d78eca)))))) (q (q (q (q (q (w 0x1cbe3b2872e8e53 0x1a8a39ac7650ebd 0x1d9438146a38eca 0x1ba638a86e88e07) (w 0x1b0235dc7150d75 0xe0401246c18e2a 0xc5618a80248703 0x92188c3110049)) (q (w 0x21dc01247159012 0xc4e18980248e73 0x9218bc3170049 0xe14012437d86fa) (w 0x1cee41b8024870b 0x9239ec86f0049 0x21f4012475f90c6 0x1dc644080248ecb))) (q (q (w 0x923c6c8670049 0x21ac012479390e6 0x1e9642680248f47 0xe22012c7d30049) (w 0x20341c440238046 0x6600c83888f4f 0x1e9a00fc01f0711 0x59429443899052)) (q (w 0x1c560aa87148a53 0xc5a39cc8270e71 0x200439d431782ca 0x1cf640e873c8e77) (w 0x1d923afc8110ebd 0x20c43b84765905a 0x1e3640a878c8ee3 0x1e8a3c9c8210f25)))) (q (q (q (w 0x20143d247a39032 0x963e580248f4b 0x27d23d3ca8f0561 0x5bc47747a98b0e) (w 0x5bc4bd827a8f57 0x9a41338a128f5b 0xa0413e816d0f67 0x262c3bb87ac8f97)) (q (w 0x1f4e3bb85348f5b 0x29d418385fd0e32 0x20262ba816f0b42 0xc1c406c7070e31) (w 0x1c3c3224829891a 0x20de0b785750b42 0x7a426c6f10555 0x2d22431c4df09d2))) (q (q (w 0x1972433c5c1169e 0x21be2dd886b842e 0x108421383a70c1a 0xa4a439c4ab1202) (w 0x183c31d8ac505c6 0x61413882948c77 0x21f64d182ac90ef 0x1962440c5c110ad)) (q (w 0x107c1d3886f90de 0xc7403c86da91df 0x1c2c3bd853480f3 0x20dc13d85fd0db7) (w 0x20de2d0816f0aea 0x20224bdc9a704f5 0xec148480984a6 0xc7a0fbc1f704de))))) (q (q (q (q (w 0x1bdc0b889f58e4a 0x120c1eb85350a66 0x17ec2fe862b08fe 0x239c3cd87810c96) (w 0xc1c38c871d0eee 0x29d612985a10aea 0x239c29a85fd0c85 0xfe450e4a8f8eee)) (q (w 0x2b5c20c4b2187f6 0x2d3e1ee8aae95af 0x1c6c1834b718b46 0x2dd607e8b739616) (w 0x28725bbc2150b75 0xa41fc8063076a 0x3f4282850b015a 0x250408781110826))) (q (q (w 0x1c7c36c893b1616 0xc1c2b087190e36 0x1fbc129848116e2 0x2264432881305b2) (w 0x29d444e43f98aea 0xfe644c886507f2 0x262c49d89c104f9 0x66c0ce8a129383)) (q (w 0x2de631986849427 0xa4a5bdc1990389 0x4ba0fbc26f03ee 0x132c4dc4b7d8976) (w 0xf5c1ee83789373 0x2e062d185f296ff 0x38a5c1c60d0871 0x17ea363c0110d8e)))) (q (q (q (w 0x27724b3c50b12ce 0x16442fa4b858e42 0x55c0e24b878b1e 0x101c5154b8982b2) (w 0x1e7a515c63509e2 0x39c0614b8b8daa 0x4041388b8d8812 0x1e3c2d74b8f818a)) (q (w 0x24b4282478f8e06 0x2e4623884cb1372 0x2e4e23884cb0a09 0x26ca5cac4f916f1) (w 0x236c20949b388de 0x1da43b3893b120e 0x16fc2fc4b978a0a 0x2e6e39083069733))) (q (q (w 0x2e760b380610391 0x3f25b8c47d16e1 0x3bc21b4b9f9616 0x100427c84411743) (w 0x2e961a283689747 0x12e45d3c0cf0841 0x2eae1d4865c9753 0x25425d6c34111c5)) (q (w 0x3442104baf896a 0x2ece2e085529763 0x1fc0544bb58a4a 0x6400f8770976f) (w 0x1cc0544bb9918a 0x1b459b4bbb80fe 0x2ef61ee850a966f 0x55c0ae85351035))))))))) (q (q (q (q (q (q (q (q (w 0x2f061a387f4977f 0x142a4aac0ed12a9 0x191445f4bc388fe 0x1e025e2c58f0b2a) (w 0x11fc5474bc78c52 0x239c4ea4a8f8b42 0x2f262ca864293ab 0x26625e5c5ef0a15)) (q (w 0x13dc21d499981da 0x2f3e3168646979b 0x2f4611082230cd9 0x2f4e18683090821) (w 0x10da5eac3470869 0x8fa5ebc4010882 0xbe45bc423f85ea 0x2f6e2c9853497b3))) (q (q (w 0x190a5e4c58f1791 0x2f762d5838d1546 0x2d225efc04d0aad 0x3f2111c223043e) (w 0xc6c5904be180ce 0x2f4e5e984130832 0xee45f1c3bf0aa5 0x12e0258bde97cb)) (q (w 0x231a5efc38d063d 0x14942994be789f2 0xe541cd853897d3 0xa5c307865c97d7) (w 0x16542c8866a97db 0x2fc61cd853297df 0x19aa5f9c3470ac9 0x2fd62688509076e)))) (q (q (q (w 0x19125edc58f17b5 0xba418045ad8b5a 0x2a8e551864497ef 0x104a5fcc03f0621) (w 0x7c39e40af815e 0x192a5fdc0190046 0x19c0e44bfd8406 0x11044a44bff82e2)) (q (w 0x1b4c07b4c018802 0x301657781c89807 0xb9c3374c0781fa 0x2fe60af8bf89813) (w 0x10ea605c0ef0565 0x19b2606c337098e 0x8c1894c0f8c62 0x304e3938aa49823))) (q (q (w 0x8c00c801f0f19 0x241c3374c159136 0x1c4c1764c178e2e 0x3245628b5c85db) (w 0xc02138c90f04e2 0x1c6c1804b5d982e 0xbbc0fd4c199616 0x307658680fc9837)) (q (w 0x1b1a60fc9070ce1 0x1b5420980f707f6 0x14143b4893b0ee6 0x308e36a8be09843) (w 0x2f52612c6370cbd 0x28a5eac4410802 0x10ea09ac0a9026a 0xb140fb4c27866e))))) (q (q (q (q (w 0x27a64f48b5683ef 0xadc5488a670329 0x307660e83049853 0x2952615c629147d) (w 0x29a41804a55890e 0x1344265870294d3 0x13442658aa4985b 0x30c62408b96985f)) (q (w 0x2ee646280231771 0x224260fcc1f0ecd 0x110c2104c3389f2 0x250c2824c358802) (w 0x30e60778938986f 0x30e24a9c68b12a5 0x2bbc07d4c3b84da 0x66406e80fb838e))) (q (q (w 0x2bbe13682ab119e 0xaba61ec5a10bf5 0x11fc2824c3f8366 0xf7e1ef850a9883) (w 0xa42621c4870a09 0x1422622c16302be 0x3042623c0fd119a 0x243a608c3410692)) (q (w 0xc9c1b8490f8802 0x2a9c1834c4987da 0xc1a625c5a9154f 0x13dc21a4c4d924a) (w 0x1b41b74c4f8682 0x31260398c4898a3 0xd9a294c59b0a51 0xd9a629c36f006e)))) (q (q (q (w 0x1c5c1824c55866a 0x272c138831298af 0x6d44cc80ef0872 0x11244878401056e) (w 0x243e15b8c3a84e3 0x104a4e5ca1b1409 0x2816282893d927a 0x2a5454882d901a9)) (q (w 0x35425d865e98b3 0x8445628215003e 0x13dc62c819503de 0x266421d860d080e) (w 0x6cc02e801b0026 0x1a4c0778b41055e 0x6d427f826d121e 0x112415b86230afe))) (q (q (w 0x85432f427184e2 0x316e11d85dc921f 0x254a62ecb79141e 0xadc3104bab9756) (w 0x9c6138844918bf 0x1cc19383ed06d1 0x18a44e3830498c3 0x2d240db85f4938f)) (q (w 0x19aa631c79b0a6a 0xda2496c505125a 0x18a43354335866a 0xadc5ad8c2898cb) (w 0x2ca617a8b2898cf 0x31a606782cf0525 0x227444c886514e9 0x27a635c271112a)))))) (q (q (q (q (q (w 0x29040a6878d0112 0x30843a58c2e98db 0x1fbc06a84810156 0x2dc41058b6d18da) (w 0x30a45338ac90526 0x227c1fc857504a6 0x249c327868b1106 0x22644328813036a)) (q (w 0x31ac15b826d112a 0x1f5c031806700c2 0x2b22055c27100d2 0x2d6c633865b042a) (w 0xfe615b868b0c66 0x2d2432dc7850e35 0xabc1738199060a 0x2dc615b826d159a))) (q (q (w 0x2dc4610c0dd0ac1 0x15fc44b82530b82 0xfe444f88950ada 0x9c40da889b102a) (w 0x2e7c4c08aee96e3 0x2dc4055857504a6 0x9c415b889518d6 0x26061e285de8157)) (q (w 0x5e2111c2230609 0x2f942844aef8dc2 0x2e7e027833c96e3 0x24ec2d5831b11b1) (w 0xecc2a945ab91ce 0x2dc65b888d9876e 0xc605380310149 0xaaa126c24d060d)))) (q (q (q (w 0x13bc21a4be58346 0x31ae073873c98cf 0x239c554caa9146d 0xc7420c4c6d9276) (w 0x31c62df855498df 0x198c2b2855f0acd 0x31ce05f840c8abf 0x1306262837f0981)) (q (w 0x147a262c3290329 0x31de2758c7587ca 0x31e62e0862905c9 0x188263dc6910c41) (w 0xf241a84c7d8d1e 0x168431489c28793 0x31fe1a38a829387 0x2a8a640c4ab084d))) (q (q (w 0x180c58f4c838b42 0x26a420b4b1f8bfa 0x192429985ff0efa 0x167c2a54417963e) (w 0x1df625c87e68c93 0x2c7e282892b085d 0x17411c85630365 0x321602a873a8ac7)) (q (w 0x15761e5855d0bb9 0x2aba360c6c100f5 0x19c2557c25707c2 0x2ab42854c878b82) (w 0x131c4aa4c898bf2 0x32364c2864a9917 0x151a262c32b0989 0xf541b54b319662))))) (q (q (q (q (w 0x2b643928320991f 0x23a6474864a8e4b 0x159a648c5b30cbd 0x150a0e6c565039a) (w 0x2cf2649c5790a4e 0x3ac39d4b3d8476 0x100421c4c9581ca 0x3266062873a992f)) (q (w 0x113c64dc4c5084d 0x344064873a993b 0x32860d88a52993f 0x2d9e1368b671599) (w 0x18cc3458b5b0cb9 0x329602c81b29947 0x329e2bc85270399 0x154a654c5790c3d))) (q (q (w 0x12fa219c433126a 0xd1c1b344bf86f6 0x100420f49358892 0x32b62c2864e9957) (w 0x1614657c4490c45 0x2c3e2248b0e9963 0x112c659c329083d 0xa542258c9a996b)) (q (w 0x23944db8a1e9937 0x32de2558660943f 0x2a4a4c9c9930829 0x32c59d42d585aa) (w 0x2cee07582ae9527 0x2bac22380f11369 0x15bc29a49b584da 0x32c64c4cb98a4a)))) (q (q (q (w 0x2ff65fe83069933 0x116e22a845b0825 0x1c3265dc5270c2d 0xf42104c039806) (w 0x2b5c07b4cbd883e 0x32fe36a80f695af 0x2b02660c5bf194d 0x263413e4ac1899e)) (q (w 0x33419584269987 0x331e0a8851a998b 0x108a664c3f10a35 0x8540c84ccb8652) (w 0x333e2a08424999b 0x197a668c34706d9 0x314c62a4cd38972 0x3356359827c98ab))) (q (q (w 0x335e18783091469 0x10e266cc6b30efd 0x1c1413e4cdb8682 0x253266fc7a119bb) (w 0x1a2c5bc494d888e 0x338e2bf861c99c3 0x339621083a50845 0x1872673c68f0c39)) (q (w 0x1c843bf4ce98b0a 0x33b62bc861c99d7 0x10da677c4510c49 0x16ea678c43500b6) (w 0x112430e4cf3874e 0x10042218cf099eb 0x14cc46f85f299ef 0x33ee2da819099f3))))))) (q (q (q (q (q (q (w 0x105267ec14f0a39 0x21fa67fc309061a 0x131c28c4d018b82 0x341627585189a07) (w 0x2404640853b0c39 0x1a0462d86848a77 0x10042208bae9203 0x32063068cf098b7)) (q (w 0x341e273844512a9 0x109a684c3eb0a35 0x10142104d0b8652 0x86610c85bc9a1b) (w 0x1d62687c5270a8d 0x13ac28d4d11997e 0x345666184149a27 0x345e26f863908d9))) (q (q (w 0xe8c20f860d0cb1 0x53c28d439f873e 0x188a68dc4b11a33 0x11243104d1d8b02) (w 0x348612985f89a3f 0x21c2691c92f0ce1 0xca41b34d258aae 0x34a60b3854a9a4f)) (q (w 0x32aa0d5c1ab03b5 0x101c5394cab8652 0x34ae203843694e7 0x18442a38ccd0a85) (w 0x34b60d481da999b 0x1882697c2f90565 0x12ac20f4d318d16 0x34d60d482ae9a67)))) (q (q (q (w 0x2eca69bc26504f9 0x6425d9c30f0616 0x2bdc43f42138426 0x16fc26386270cca) (w 0xad40c28a268ccb 0x34ee03a81da9a73 0x1cc1b44d3d8b06 0x64011875e9a7f)) (q (w 0x177a6a0c88d003e 0x9bc1484d438466 0xce4357426f830a 0x351e226861c9a8b) (w 0x352623f862911d5 0x67a6a5c03f0321 0x89e2a98557044e 0x24fa48fc2b9123d))) (q (q (w 0xf9c5ac4d4d8a4e 0x11fc314892c96b3 0x7ec1698c249a9f 0x2aae23f8aaa9aa3) (w 0x7a231c0b308c5 0x19326a9c3e507d6 0xb040fd4d559346 0x355e32e8659042e)) (q (w 0x356601d803303a9 0x319a3d9c7b304f9 0x15f46a64c67880e 0x254625489509a9b) (w 0xf442ee4d5b8c22 0xecc19f423d847a 0x357e23f8b1e9abb 0x23526b0cadd105d))))) (q (q (q (q (w 0x35962678d639a22 0x9c4224896f0ffd 0x1f0c33742719026 0x197c31386098c12) (w 0x290416c8c59042a 0x11fc3f2882b1492 0x7ec5cb8c3108de 0x2b345a082e705de)) (q (w 0x203c1fb8d6501ba 0x574412815502b6 0x2e2262cc4cf056e 0x2d243c586f304a6) (w 0x162c40f87ff0b82 0x3164327856d0afe 0xadc40d815904e2 0xb5461887e484e3))) (q (q (w 0x2d0417382ef03f6 0x20940aa80dd159a 0x10ba618c4cf056e 0x121c51f4c599a22) (w 0xadc65682709a23 0x203c6188d64995b 0xc02138c271195a 0x234c3e48c318e42)) (q (w 0xa4c0598714995b 0xaac0d18a1914ce 0x20940aa8acd16ce 0x2aa6b2c2b704da) (w 0x3ac38a4d6784e2 0xadc13682930166 0x209417a8a1914ce 0x5f41fc4d6982aa)))) (q (q (q (w 0xbd450c82911346 0xadc1368155104a 0x2d861638b609ad7 0x6a40fd87150a52) (w 0x20940aa817d034e 0x114463d4d6d84da 0xadc6b388171adf 0x35a41578d6d0ffe)) (q (w 0x299c1498d6b105e 0x209417a8a190522 0x359e15b826d02aa 0x359c60dc18b1835) (w 0x55417a8a190522 0x359e15b826d104a 0x35943ff80dd0d3d 0x1c526b2cd67159a))) (q (q (w 0x31f26b3c0eb0196 0x2cc6b34d6988a2 0x306660c80f69acf 0xadc5b382e701ba) (w 0x35c61068d589ad7 0x123407b8c6d0d99 0x35ac38a80d1101e 0x20ac0598d670fca)) (q (w 0x3582636c0dd1aca 0x206a6b0c1590d1e 0x35944158d611586 0x2c4440f4d67856e) (w 0x18826b3c2b71ace 0x359e15b8d6708a2 0x162c40d8a750ffd 0x35ae41188070b0a)))))) (q (q (q (q (q (w 0x1c544b1852915d9 0x55402c81a30352 0x34e415b826d0526 0x2e22576ca950306) (w 0x286c4a0864b0bd6 0x1c6438d871f11ce 0x2bb43ff8253060e 0x9c441789a30556)) (q (w 0x1124407881308fe 0x205c6b586230c9e 0x5546368ac51ace 0x20ac15b826d104a) (w 0x24e441742719aca 0x2bb622488128bd7 0x20ac24689e90bd5 0x9b416787e505ce))) (q (q (w 0x2d044128d65159a 0x17ae0aa82b704e2 0x188440b8d611035 0x193c2278d6b0b0a) (w 0x34438a81b1103e 0x1bc42f5880f0192 0x20ac4128155059e 0x9b41578b411aca)) (q (w 0x17ae1388acd056e 0x30723f2c1851ad9 0x306a60ec06904a2 0x17ac148882502aa) (w 0x2b3415b8b4104da 0x33ac5df415584e2 0x94c2d08575060a 0x359441581551036)))) (q (q (q (w 0xabc3f287ff05ce 0x17ac1498a670522 0x2b3415b8b4104da 0xcc0ed415584e2) (w 0xbd415842718306 0x6bc58142918346 0x1f964a7842e8bd7 0xa52412c06901f9)) (q (w 0x62c567494f8c2a 0x2efe30889f89607 0x15525f9c52717e5 0x183421e4b6996d2) (w 0x111c63e4c1b8d12 0x35862638a3098db 0x1bb26b2c68f0c3d 0x330440f47d38fa6))) (q (q (w 0x19aa660c66b1462 0x24126b3c629099e 0x262c5844d6b88fe 0x200a6b6c1551006) (w 0x2a5a6b9c1551612 0xae46b6c7ff1ada 0x35de1d183709aeb 0x193a6bcc3a30a85)) (q (w 0x1ffa6bac80f1aea 0x16142c5881b0d62 0x55440181591aea 0x1e843d787808d63) (w 0x56c347882f0c52 0xae43114d7582ba 0x35f63828d729af7 0x11fc40b868f11fd))))) (q (q (q (q (w 0x2c2438689a90826 0x1e84314882f0b0a 0xfdc0ae815b1afa 0x2c2635881551006) (w 0x554401815b106d 0x35d467748379036 0x263e4c7841299df 0xae4677881708fe)) (q (w 0x206c41b87ff0b16 0xfdc0ab815b1612 0x1ac635881551006 0x187a41bc47d1779) (w 0x35b4584c2b90b16 0x2604568836a99df 0x207c6538a53035e 0x15b42b9881b00c2))) (q (q (w 0x2e2452281c3066e 0x239456f89a90d5e 0x35cc382870b0e1a 0xfdc0ab815904a6) (w 0x291641781551006 0x142403586bb16fd 0x250431780fd14ee 0x1c1438687a10da6)) (q (w 0x2c002815b04fe 0x208c403815d02ae 0x133c0aa880307ee 0x1a4440b8a45105e) (w 0x33bc358882b0d16 0x2e3488d46800b 0x1ac44158005101e 0x14530880e82bb)))) (q (q (q (w 0x1dcc3598d728d77 0x14227880e948b 0x35ec0198ccc99df 0xca4213841f06e2) (w 0x142428283d508de 0x144078155148a 0x1aec345882f099e 0x57440b86b11056)) (q (w 0x35ec3ff400599de 0x1440d8575101f 0x5644f7400599de 0x554401815702b6) (w 0x199c3c785f482b7 0xc141eb838f0c5e 0x1e7c28485051982 0x1bcc52289070e3a))) (q (q (w 0x2e2440d86eb15be 0x35ec3ff825302b6 0x201c0f08cef000a 0x1a2c41784cf1046) (w 0x205c358882b0d76 0x1acc3c5400582ba 0x7862c2800482bb 0x56e0f0815b1035)) (q (w 0x1ffa002c58b0009 0x1472002c00502b6 0xf0c290415b89da 0xecc2ff8a2883c3) (w 0x9cc565466797ea 0x1aee4c684128d63 0x1c52403c00515d9 0x3284541836d065a)))))))) (q (q (q (q (q (q (q (w 0x15cc030881f068e 0x2e240e1881b0ada 0x5641298abd100e 0x204c0aa880302ae) (w 0x5563858adf000a 0x144098449101e 0x35cc0aa87ff0b16 0x55631b8a3c800b)) (q (w 0x8620abca3b1461 0xadc5b34159875a 0x8662208caa8387 0xe7a38ac44b1ab5) (w 0x15bc5da439f8742 0x18ee319863a8fff 0x2eaa2d5c4890b55 0x163c3c748038c66))) (q (q (w 0x201e15b8ca28f1f 0x326a407c24f1895 0x7a41314813958a 0x5406d426184c2) (w 0x1a2c40140d781ae 0x98e1c78bdc81b7 0x29ba401c2b71369 0x11f41bc48178166)) (q (w 0x149451a481b88e2 0x2fb43068cce903f 0xb6425c865d0cc2 0x33cc2124823819e) (w 0x2fb4330860d042a 0x12e406782d912fa 0x20be0bb827e9057 0x283a392c0050e49)))) (q (q (q (w 0xae430f497d8d1a 0x26364c68280936b 0x27be32c846f0826 0x148251ac3a70cc1) (w 0x37c2184a4587e2 0x336429b4a6f87fe 0x172437e4aed84fe 0x9a4133866b0d46)) (q (w 0x1694298827f0c02 0x29ec51b4b67800a 0x29ee30086070c8e 0x185a5c4c8b117f5) (w 0x11c0cf4bab8c66 0x2ed606f842e808f 0x10b406f83391439 0x136250ec00511aa))) (q (q (w 0x14ca26cc6fb0ec6 0x29f420847638b46 0x29f6473893b0912 0x1e025eec6730c2d) (w 0x323465c4a25944a 0x7860f0851c97db 0x23525fdc68b141d 0x312e23f85031256)) (q (w 0x1eaa21fc43f1a65 0x24bc5184c8d8eee 0x16402e843a9937 0x1efe3df86709947) (w 0x34fa655c34714d9 0x1b419a4cc18656 0x134c33543358026 0x1cc419f4ccf8c5e))))) (q (q (q (q (w 0x134c26a897499df 0x1c8417f4d3f800a 0x99c13e4d5b8f76 0xfbc1f480189adb) (w 0x35d63468bd89ae7 0x35f643785b30cb1 0x35fe284838f0a09 0x1f2a2e7c0050b9d)) (q (w 0x1450947cb800a 0x2b660028ad89427 0x1a62008c0050021 0x145904699800a) (w 0x1a9e00286a69643 0x1a8a3a5c0050e95 0x1437e46a3800a 0x1bfe00286fe8dfb))) (q (q (w 0x1a8254ec0051539 0x1437a46a1800a 0x79e00281e68deb 0x1b1a5e9c00517a5) (w 0x144ba46c7800a 0x1600287b292eb 0x1d723d9c5871af5 0x15ec5f94d818e02)) (q (w 0x6a42be856697e7 0xa8c2b54d838a4e 0x15fc5878c01068e 0xabc0d181fa9803) (w 0x2da26c2c60f0c6e 0x361e29285c10ade 0x1ade0358ad90d6d 0x2b6613f882f02de)))) (q (q (q (w 0xac0bd86a30dc5 0x5ee13f8ad9037a 0x6f654e86e7033d 0x1b8e2c584491af5) (w 0x2e5a6c4c44718f5 0x11c45024b97899e 0x133c3384d8b8992 0x6400f87a29b1b)) (q (w 0xde26c7c8a70046 0x2b6c3e04d918d4e 0x3a421b4d9387ee 0xe9451a4d958812) (w 0x365e0b7827e946b 0xcc6ccc3a106d1 0x366e1918ce5197a 0x36760ee803503ad))) (q (q (w 0x159a6cfc60f0cb1 0x6926d0c6130b06 0x1d6c24941a582c2 0x6342a544938dee) (w 0x18a413e885e9b47 0xb726d2c6470c02 0xbb26d3c1e903e6 0xad454842ed83ce)) (q (w 0x13342648aa49b53 0x291e0d18a469b57 0x36b615c82b1055a 0x291e1588a4710f9) (w 0x146a6d7c9a30d11 0xda26d8c3a90746 0x36ce19584270066 0xcfa6dac4cf11a5)))))) (q (q (q (q (q (w 0x23d26dbcaa50e4e 0x9b430b4db98c52 0x36f62e089c29b77 0x25d2613cc270ab1) (w 0x6cc1554dbf8b52 0x323e19b8c8e9b83 0x32961558ca50559 0x37060e1826d1b81)) (q (w 0x216a6e1c4cf18f1 0x1a9c6774dc58156 0xacc19b8af299df 0x15146a5854295e7) (w 0x166c2cb81ef1a97 0x16642ce8af883df 0xf405a831295f3 0x22c44ac8544816b))) (q (q (w 0x166c2cb81f903ea 0x2566228862283f3 0x10da21fc401087d 0x9b415549bb9376) (w 0x9b43b782ae9b8f 0x372e07782b09b93 0x36f24a3c94705fd 0x9a45094dbd8ade)) (q (w 0x3bc21d4dcd84ce 0xb9c06e82b29b9f 0x18ac23b86429ba3 0x2a1a5efcbdf1ba7) (w 0xb9c6e54a8785f2 0x74c0e5854a9b97 0x74e2e289748397 0x37562cd85970a89)))) (q (q (q (w 0x290c1adc35b1691 0x375e4e9885a9487 0x376615c8845124e 0xae46ec81ef1161) (w 0x11444534dd9924e 0x37666ec861e9bb7 0xb9c0d98d8703f1 0x6642068acd0036)) (q (w 0x9b46e486170ede 0x23141c381f50b3a 0x229c0e688b90d16 0x166c2cc8dd90d22) (w 0x3f453b8ad8870f 0x1e2436a86b31282 0x28c443386010f16 0xc7450e476f8ade))) (q (q (w 0x24ec504847d082a 0x1dbc3e087c31b26 0xfdc6c588750b1a 0x358c06f80e101ba) (w 0x1804518476f899e 0x1d0c359890704fe 0xc640b384150e9a 0x1dbc45885431baa)) (q (w 0x22341fb838710b6 0x165c21484cf0c9e 0x166c2cc81cd1172 0x1a44453868b118a) (w 0x32bc44d43879bb2 0x274c4584387870e 0xae442d884503de 0xe1e1c381ef856e))))) (q (q (q (q (w 0x1dbe6ec84ff0d26 0x1ee44a08af91881 0x193c446847f0c96 0x229c1c388c10b42) (w 0x1c62433cdd90d1e 0x94c44683071556 0x150c42283190836 0x185c43388b103f2)) (q (w 0x166c2cb859d04da 0x229c31183871182 0x22320fccdd90d1e 0x7e442d8a9b0c9e) (w 0x1a3c45383871182 0x188c6ed876f1bb2 0xe1e23985ce83f3 0x7e22cdc2531b79))) (q (q (w 0x59c14041ef83de 0x26dc3bc8c6283f3 0x14943d787b50f6e 0x1e0c47387808edf) (w 0x162c42248678c52 0x166452e488d83de 0x30dc18345998b3a 0x166446284cf14bb)) (q (w 0x165c2ce865908de 0x165e44d888d04a6 0x16842cc8dc31189 0x94c2b685971182) (w 0x22c42bf88b9111a 0x165e44d81ef0b0a 0x223443a858d14e9 0x22c42cb868b1182)))) (q (q (q (w 0x25ea2c6c1ef0b0a 0x3704132885b02de 0x7d45a182e7194a 0x22c44468253036a) (w 0x15fc45c85c10b0a 0x163446284cf03de 0x20246e2458d9136 0x223434588c11162)) (q (w 0x347c21481ef0b0a 0x131c5a145978b1a 0x6640778dcb1376 0x22c4055885b1486) (w 0x370442d45998852 0x23142e085988b3b 0x15b42c684490b2e 0x22e42c2888d04a6))) (q (q (w 0x25d22c6c1ef0afe 0x229a2cbc5a50b46 0x229a2ccc58d18fa 0x167242dc58d18f6) (w 0x23046de880905ce 0x6d40fa88b910b6 0x1664462888d04a6 0x114445881ef0afe)) (q (w 0x7bc2c2858d114e 0x16365068a3083eb 0x375a2ccc2b903e9 0x166442281f5056e) (w 0x7d42c288b083eb 0x173433541ef83de 0x284c2ab41f589a2 0x5ac12481c88b33))))))) (q (q (q (q (q (q (w 0x9d407289fa8b3b 0xc7429b45cd880a 0x13541bc484582e2 0x21d61748c0e90b7) (w 0x185a446c4451399 0x94c2fd489b87ea 0x18ac22a8642914f 0x14242398b7e9163)) (q (w 0x38435348b98a0a 0x18b432248c181be 0x23161eb89748c5b 0x14224bdc6291461) (w 0x91c4ba49cd96fe 0x28361c785fa93f7 0x1bf234ac0ef0d29 0x23d2555c2eb05d2))) (q (q (w 0x5a43e54ad99632 0xd642a54af98502 0x6642ac435986c2 0x30de2fe85548ab3) (w 0xf7a631c5c11462 0xf5c40d43df8906 0x894114855498f7 0x31f61ea83688453)) (q (w 0x364e359893b0d2d 0x370603180e101f1 0x370e1df83b50bf1 0x371606580c50e79) (w 0x2de26bac4ed1ae9 0xcec2184dc98d1a 0x10426e5c8c10d4e 0x1e825f8c31b17e2)))) (q (q (q (w 0x7962ca81e504d6 0x2f8a135c4590f41 0x31925f1ca1d0672 0x375626a842d0776) (w 0x1d2c0f28be31549 0x26dc47283f70022 0x1c043ae84968023 0xf34044835083cb)) (q (w 0x125a380c36b014e 0x1a40e4475d86ee 0x375e460881a97c7 0xc2c07080df0e49) (w 0xc243924dd9885a 0xc026eec0df1bb7 0x1c926efc2491556 0xb43924de1872a))) (q (q (w 0x379601680fc9bc7 0x3e41dc802d1445 0xe5446a845b0862 0x379e1fb8413082a) (w 0x2af26f4c93910bd 0x5bc1404abd9426 0x163c2ca86449bd7 0x214c6ba885e9bdb)) (q (w 0x37aa6f8c85d1bdf 0x216c6f84df38d66 0x142242dc8591182 0x5d41404df18766) (w 0x174c17d864c9beb 0x6de0db8b489bef 0xbe40a4823d0d11 0xcfc2a887a09bf3))))) (q (q (q (q (w 0x241c1bb8459199e 0x318c5a68c86867f 0x15460f78b4686ef 0xab23d0c1b10ad1) (w 0x17ca5a3c6271812 0xa025a6c3b30776 0x17243384c0982d2 0x37f6044805e9bf7)) (q (w 0x22d2125c24b0dfd 0x1c8c1904dff9aea 0x11dc5524e01953a 0xdcc3ae4e038912) (w 0x104c6f084148ebb 0x7941cd8a0c9bc3 0xe601c8212941b 0x115450642138a92))) (q (q (w 0x284c2aa4a0d9b86 0x3816302826904ce 0x381e0b181610555 0x642704c60b0a85) (w 0x7bc0fd4e0b8b66 0x28860f78a2083f7 0x28e23d3c1ef0f4d 0x7bc3d44a3983de)) (q (w 0xb4e0f782d28f53 0x2852167c1ef059d 0x7bc4df4a1583de 0x26260f78988937f) (w 0x28624d1c1ef1345 0x7bc1794a1983de 0x2d6e0f78b5a85e7 0x21f25aac1ef16a9)))) (q (q (q (w 0x7bc00c487d83de 0x7e0f7801e8033 0x218a011c1ef0045 0x7bc634486383de) (w 0xfe60f783f898d3 0x3042403c1ef100d 0x7bc6ab4c1183de 0x35560f78d549aaf)) (q (w 0x35426a9c1ef1aa5 0x7bc6b94d5183de 0x36b60f78dac9ae7 0x6926d7c1ef1b5d) (w 0x7bc52341a583de 0x7be0f78d84948f 0xac26c2c0190f49 0xee426c4e0d81d6))) (q (q (w 0x384601187649c1f 0xfac1f28d530032 0xfac1f28bb89c27 0x8c00f87929c2b) (w 0xe8c4374e178032 0x386e19b84309c33 0x288a70ec1991691 0x361270fc309106e)) (q (w 0xa526c2c023003e 0x291a710c16302be 0x1e6c2fa4a4785f2 0x64011873a9c47) (w 0x389e29285349c4b 0x89a714c3a30cb1 0x1242184e2b8096 0x6142c48b309c5b)))))) (q (q (q (q (q (w 0x38be03b836a9663 0x3842687c57d1a1d 0x2342708c019003e 0x3940d18765059e) (w 0x24e470382ab01d6 0x23463fd826d05f2 0x15ac1ea82411731 0x6a42c188dd1b3a)) (q (w 0x2e6612081de91bb 0x24e229cc5a10a71 0x122426c4e3181ba 0x9f2719c45508fe) (w 0xc743a58e3584d2 0x7ea71bc93b082a 0x4c409680810206 0x35d4423413185a6))) (q (q (w 0x38ee0c28da89c73 0xbbe17a82ef03f5 0x31f271ec525044d 0x31f607e850900c2) (w 0x38f271fc2651a5d 0x38f634c87250dca 0x10b2720c17d1b51 0x91c17f4e438eae)) (q (w 0x389600f8e249c8b 0x3642723c4810ff9 0x379450e4e49863a 0x392e2e285f89bcb) (w 0x24fa726c26d1a69 0x393e2c18d350c26 0x39463c98583127d 0x3832729c1a90555)))) (q (q (q (w 0x18dc0fd4e0d834e 0x39407587a29cab 0x394618b8e509caf 0x2fc272cc5c90cd9) (w 0x2fc63bb893b0a4a 0x360a72dc62f1461 0x7ea72ecd4d15ea 0xbfa545c2ef1516)) (q (w 0x8940cf4bd197a2 0xbc2968724833f 0x89620a827f072a 0x2012296c26d1099) (w 0x2f92392c15f152a 0xa4c56282cf05de 0x1d40ea484d84da 0x235c0428129041a))) (q (q (w 0x1e9415582ef027a 0x2d2209ec0eb01ca 0x2b0c42a888110ce 0x4f40cc81a910ae) (w 0x256246bc14f0e4a 0x2bd42b349598b16 0x397e17b8d5697cb 0x1772730c31906d5)) (q (w 0x185c344840d0706 0x1044a58afc9cc7 0x29e40bf80850f6a 0x14a4731862714ca) (w 0xfdc214840f0a56 0x152c0ac804095fb 0x2bf442a832d030e 0x6a43d2858b00ea))))) (q (q (q (q (w 0x37a415580e50346 0x217423f8e0d0e4a 0x214c42f82f919c2 0x82c0fd415992b2) (w 0x1d46ce81db0466 0x1e9413982a70b16 0x2ab42fc4afd84ea 0x95c1f08c889ccb)) (q (w 0x8f41c1810b0f9e 0x24dc4d081a90bba 0x183c34485bf15fa 0x383442e847f02b2) (w 0x217c42982f919c2 0x131c3928959109a 0x566392884c8217 0x3684158823b15e9))) (q (q (w 0x6a4426ce4f1a6a 0x25646af88aa9343 0xaac06e82f7118e 0xa4c16781a31682) (w 0x357e13683f7133e 0x14a430b80bf0629 0x393e1ca81e49b43 0xbd417782cf1c81)) (q (w 0x2b04240893c9c83 0x11fc5cb493d87ee 0x68c72082aa9583 0x1e8a5cbc26d059e) (w 0x20b400e8ac112b2 0xb645cb8e0705ce 0x312a733c0cb018a 0xdac72b83d5099e)))) (q (q (q (w 0xaac0e881cf12b2 0x3ac1778bf90626 0x73e0be826d01ba 0xaac30b81a31ca9) (w 0xbbc18b8765062a 0x31140be81cf01d6 0x3140658e671592 0x39020acc26d02b2)) (q (w 0x56456682af02c2 0x42c6af415984da 0x68c53241cf8e4a 0xc5c18a82ab0c2e) (w 0x5f407582ef0ee2 0x3141368b971592 0xbe47034c4b8196 0x2d52625cc4b1062))) (q (q (w 0xb3c3b88ac902fa 0x2d041578161034e 0x73c06280cb1896 0x15aa0acc26d02b2) (w 0x73e31181dd06be 0x9b45aacac505dd 0x6a44b18da09897 0x70c15589638346)) (q (w 0x2a5414981831896 0xbba625c26d1a72 0x1fca6afc2a91ae2 0x1e626b8c7f515ba) (w 0x167c12085230b82 0x161c2a581df0a8e 0xfdc54f87f51ae2 0x24f44ac88a89ae3)))))))))) (q (q (q (q (q (w 0x28646b88da18ff6 0xaac0cc81a30352 0x60c019803d1abe 0x312c05980d514ce) (w 0x312e0ac826d081e 0x8400b80d51c41 0x312e0ac840f1896 0x2a7c56089590fe1)) (q (w 0x185a6b8cda107ee 0x5f429480b90aa2 0x299c5648e3b01aa 0x58451c8d711432) (w 0x2b345a082af05ce 0x9b42078c4b1c9a 0x162c493455182b2 0x14a430b86511897))) (q (q (w 0x16040e7465184da 0x1dc459e80bf0ca2 0xb044d18a191312 0xa4c69c82ab0a5a) (w 0x2a540c1826d158a 0x9b41498d3912c6 0x7720e7ca950306 0x14416089890b16)) (q (w 0xa4c0e781c3034e 0x73e1368725152a 0x14b60598d5f01a9 0x2b243b8817d1345) (w 0x9b4155852d14ce 0x103c06a452d8166 0x1c9634989b48ca3 0x1b024b1c58b12b2)))) (q (q (q (w 0x142c3258b7f0412 0x1da43dc8111106e 0x1d3449d89a90dbe 0x228c2468a371b16) (w 0x1b061fb88710fea 0x1aac4db852318e1 0x1aae26387431cc6 0x11fc58f8c718826)) (q (w 0xfdc214840f0fe2 0x28dc35589209ae3 0x24c3608d71091a 0x83412f81fb14ca) (w 0x103c2c5895903be 0x31c2049c3f70852 0x120458f81fb14ca 0x25640ef88a9041a))) (q (q (w 0x24c46888bb0b16 0x1944013803312c6 0x9b41fb828f1432 0x68c0cc80b301ba) (w 0x73c29682a90352 0x103c21481590aa2 0x24c53386508127 0x5642a881cf0166)) (q (w 0x14b60598b628127 0x14b4049801701a9 0x56420781cf0166 0x286437840938aa2) (w 0xd940ef41cf8526 0x19462c3854b0c46 0x58450c82f912c5 0x9b45668b41055e))))) (q (w 0x7ec5b087708d57 0x38ec0be8529148e 0x73c3558a671592 0x2d041578161034e) (w 0x15440498e4d159a 0x49c26d02b2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,762603103169222970812621963268),(5,139103792013525),(8,37726170792566875208543278356156506557366801580036),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(24,7674638256168252850309),(28,98967322140813),(35,1324083581899038729),(37,13208337187768711176199),(60,30528771529029999468355589),(72,113260906021007),(73,455616644585834438787806699572),(85,1026920227353051177),(87,1531274456545288211),(90,7342691439533838475398),(107,116560313417877),(109,140204712763580),(122,414377900465373192),(125,3837138962656239206408),(131,9224371956933029240979),(132,122058341245070),(133,30575672019033989449072290238399422516),(152,626464157218677832465591206033),(154,7674638251220450508936),(158,250477733294403253075858820473419166023732),(170,139103389237435),(171,1616862093402497118),(173,9445881507354093748384),(174,2941237),(188,10773132750418941878276),(189,51176616607989859662019131847187963910),(200,810742502202318980),(201,1026919682631073957),(202,1026915284316102788),(203,1026919682362613892),(207,1324092927747874822),(208,1324114368224616454),(210,1040433780048076967),(213,70126220762165797121491079),(217,1035923583082487942),(219,886398317425758372751909134373),(222,32038674249289998237229062),(225,12752167047),(229,8707894634869595381927),(230,1071984270166999137),(233,2251609940426824538008949281472556),(240,9445746396616225054880),(242,2515281263158786803703400460992540),(243,1806001728584532012),(247,76473819184907198273962134),(250,14093884496543895789647),(251,9261292448533922095272),(252,20670881845),(253,102266259734690),(265,71335072983970160288530573),(268,125908847091925),(273,108210667240147478123102255),(274,462835196298502862872817945486608824418310),(275,886453928013460644046087454726),(276,13208337187768711503919),(277,130870278536229392593764366),(286,16040902799),(287,1071953480082833553),(290,38387896264764402096791593),(293,15089914065744040411177),(294,21475205137),(304,11879645328),(305,114861087508177387602452557),(309,15237452008780970213426),(311,8449455565305607004329),(312,70124486754712069675851909),(328,101166815191190),(356,124258908332187),(357,12950091770787864870978),(359,851279847053607069),(361,1139514621251829917),(362,1031425481885720733),(368,138551150149788),(370,38387896273773801046261808),(374,4649056922773817245740),(375,12819202210),(377,9445881505701738938530),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,1459212463857246212),(400,1459221259950268420),(410,564565947730748943468252504199),(414,1468220762757849094),(415,68628007662391953244709155911043006470),(424,1035945575865442438),(428,1062975419496824969),(429,10957861432924002099238),(443,945894395663963468229256208478),(444,15053020595190753755202),(446,923326993851793540),(448,932334193106534532),(450,986377388634980484),(451,21104030009139818081447655068085469228),(452,119860593524899),(463,9445872495206566863053),(484,1035950524204638342),(495,1585335794821341201),(508,9408979013654069706914),(518,981902380739747986),(523,940872212773717115899065573444),(537,272378244514564324466885181462),(543,1139534415213011140),(557,186923352809557),(558,8117553784115428565140),(561,999887088206897294),(563,9371954918370892693659),(585,2150173130585465956269840052797468),(607,8265136760400524206236),(608,1135030266232471708),(610,959375034069352613),(620,311992929976338370547801489474),(621,311992929939422362203222278210),(638,1531277205324840989),(660,15436906723),(662,954848893044170887),(668,13134644787616005259300),(669,633901773121827542679561085076),(684,13208620918393929523270),(686,131407277514926),(687,1148548762434330850),(688,393238),(689,131404995559591),(710,38387896242240905932324934),(715,269902968825080357342314709038),(716,3991977687542609296293890848450006720660520964),(717,4686036001307274756137),(718,10920940921525658525704),(725,1878069770868924493),(726,1711436586065633325),(727,13429788191944442740780),(732,138554371768524),(733,130307430383788),(734,138554371571884),(742,14295474323),(743,314470321470415540720478142508),(748,139654017630414),(749,139654017630382),(750,131407076245678),(751,139654017433774),(757,1071984270167023791),(772,38387896219722907459764274),(790,208915598770235),(797,9408969982265559056532),(799,1144052860663316666),(804,1044961020786016365),(806,1153061709319880894),(807,15571001528),(808,8707894628272458506404),(813,2941249),(818,67627414970435),(819,945892588104301574292467490895),(842,123709958054101),(843,12545173132139743846429),(844,1769950938648330244),(845,436900846606368797),(846,8117414157133615890579),(847,335894),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,7748447747163028619411),(854,8560320698775009263749),(855,12618144956902162473030),(856,1126004373065261213),(857,3547445),(858,7674624750317978394760),(859,19948751844240868136501252),(860,3318025),(861,169880721203282),(863,3318029),(865,3547409),(867,3173137230899041058820),(868,3514653),(871,102768066315863741914849362),(873,3514649),(874,3547417),(875,3318043),(876,3416349),(877,11400574283493642354724),(878,1026906480504545308),(879,3547421),(880,3252517),(881,1761449),(883,3252519),(884,3350823),(887,2892073),(889,3547433),(890,1769972931565568044),(891,14352044320389790793794),(892,27984830514),(893,14499618272979467206722),(894,1819512527466643500),(895,1842030525603495980),(896,4706088545150464891001834642219144),(897,14942340130748496445506),(899,229256563753013),(900,562996686222671901),(903,14056905430107817418788),(906,124809670992077),(912,3547457),(913,3252549),(914,1144052859388297385),(915,3252551),(916,3318085),(918,3252585),(919,3318087),(921,1878068121400131634),(922,3318109),(923,3375145),(924,80273342496875),(925,756685010740740136),(926,1026900988382969956),(930,2941269),(931,231453372358738),(933,1787965337157812228),(935,235303877705781),(937,3221405704),(939,3514711),(942,12839492374438441771036),(943,954843394345042004),(945,13134550210374361784388),(946,1134987379439861884),(949,68727664902185),(951,115154243088435586265817129),(952,1143994578694602878),(955,3416421),(956,3449189),(957,3481957),(958,9335047913923944972316),(960,208915598884965),(962,3449191),(963,3481959),(966,963850593599782998),(967,307042076661112988414421516332),(969,1035908187637710950),(972,33249445004553216239992870),(973,3481969),(974,127008962707640),(976,1044962122311188615),(977,1008886589873487968),(978,810728206269186100),(979,1040435979876663446),(980,9298190461721243885704),(981,107605761626497342771732521),(982,15385052987364913618985),(984,9371909852130196578344),(985,15369699497),(990,3137893),(991,38387453524886736060530736),(997,762603103169222970812622249990),(1001,10957852425724613115940),(1010,115465033918161135642271766),(1020,563017030878797874),(1023,1612358492500041798),(1025,123709488013447),(1027,1148557007965823138),(1028,68726255165481),(1030,176480005619765),(1031,8389361709),(1033,557139516457641665558668968084),(1035,972895730300788883),(1037,123314344747336099095494722),(1039,107598235332395619655786537),(1041,9445872502353392214173),(1042,18790817809),(1044,562996686222655517),(1045,9445872501803636400285),(1047,1387164214124494853),(1051,193520556744781),(1058,107598235323386772274356229),(1062,9371986422124787318934),(1069,245023909164356917651725326419315361243140),(1073,1148541615004549255),(1075,197370861035621),(1077,9445872513899875238061),(1079,9445872513899271258316),(1081,77380587534781988810170516),(1082,210015244632123),(1083,8449437547607555735699),(1084,13208364209916567248966),(1086,9408668237791386419350),(1088,1035926878865449012),(1094,1013430876867526816),(1101,137454121533523),(1107,1657384043480219689),(1112,1711436585126060123),(1116,123323420671528301392281666),(1120,1842020080779714564),(1122,2150175605558518084890695901233196),(1124,12618036870511105556559),(1125,194072191664181),(1126,2892057),(1127,104465954152598),(1129,1720444885033271358),(1130,1540282755446382614),(1131,2509084312567989506673123675516851861387542580),(1132,13208337187768711651407),(1133,1720444882952806462),(1134,7464498722291024585055879457448040),(1135,3023205),(1136,1265563178176659478),(1137,9408812373322977894598),(1138,3383639),(1139,3416445),(1140,563009333559525456),(1141,4612235516962065334364),(1142,4612235513113774637133),(1143,5192923331761314540496532849467602),(1144,131401304367238),(1145,1071984270166614182),(1146,1720444884832018494),(1147,1153061708313116883),(1148,1265559329550417942),(1149,1013432525396541492),(1150,1540282755446104086),(1151,17181769953),(1152,9445881521098660233422),(1153,1153061709319864540),(1154,186923151450197),(1155,3383679),(1156,3137917),(1157,6936791011218812985484),(1158,123709488226454),(1159,9335178522162772680869),(1160,3121521),(1161,37783433363966486458892368),(1162,20670210101),(1163,140204713017564),(1164,8707854093673433104436),(1165,13208364209916567396422),(1166,119309091897396),(1167,17181638825),(1168,423388948346871830),(1169,1535779155818987590),(1170,3121473),(1171,17181769909),(1172,1153061709319733436),(1173,2892119),(1174,4686022494356415168604),(1175,210562987049040),(1176,140204712984792),(1177,3121461),(1178,1044962121573073092),(1179,140200081932438),(1180,140200082030742),(1181,3416405),(1182,572010484829167645),(1183,1044962122311188649),(1184,3514721),(1185,2892097),(1186,176478126587984),(1187,20737146928),(1188,1040450275608510614),(1189,3449173),(1190,123709488251030),(1191,950360688592978068),(1192,1013428677710069965),(1193,140204713017532),(1194,122060287959175),(1195,140202229817479),(1196,15101001897),(1197,3137857),(1198,1148557008301686972),(1199,4612235518061979672614),(1200,34088417624100),(1202,990910679573176468),(1203,7464798320405253933122178593194032),(1204,945882303675396962261567692846),(1205,3137905),(1206,3023207),(1207,14497022121),(1208,959375034605666356),(1209,226505905651792),(1210,262470492037476332793191841836),(1211,846777897163399315),(1212,959370087072440467),(1213,1720444885033345118),(1214,1148557009174143198),(1215,21476401200),(1216,139654017458350),(1217,9335025395928627650708),(1218,3121509),(1219,103366442524820),(1220,105015844151461),(1221,3416373),(1222,22884556836),(1223,3394583760614417907748),(1224,3136315825087020679204),(1225,32644834507279763442909252),(1226,31435797993682746101760036),(1227,436899747094724676),(1228,118761685926023),(1229,3579091736498750930966),(1230,1071984270166769833),(1231,1139511872942481556),(1232,1144041311294529686),(1233,140200551743650),(1234,25703202864),(1235,2531376),(1236,3514709),(1237,140204712984760),(1238,140753059094697),(1239,972895730301034646),(1240,1044936279962443912),(1241,1153060605445120093),(1242,17181769897),(1243,3383655),(1244,1720444883154198590),(1245,8191327264456402321558),(1246,9335052421375286984858),(1247,8301953676907440742550),(1248,229253879201845),(1249,38388006954236044078727216),(1250,1040432680804884615),(1251,572025879065509936),(1252,1279091020159754252),(1253,15532901661179784798246),(1254,123323420585954960468557890),(1255,4612235510911798231069),(1256,3557105700),(1257,6778429481),(1258,229256563826780),(1259,1017935026519163058),(1260,563017029805334613),(1261,972894631258988692),(1262,2621481),(1263,53198639728292136364343429),(1264,137454121820307),(1265,208922041360506),(1266,210564866326636),(1267,9482765988852080984242),(1268,69827377725502),(1269,2793769),(1270,2531625),(1271,633901773896640259145234554916),(1272,46734747664432),(1273,2629929),(1274,1747442840008957956),(1275,628941247698974383220416757902),(1276,1044961022799683748),(1277,262470492037476332793191866412),(1278,15571026101),(1279,15571001525),(1280,1044961022799618212),(1281,8191187626477661372558),(1282,436900847076155474),(1283,972894631594852445),(1284,3449175),(1285,3137879),(1286,61147003087371706902721048117766389788),(1287,1153061709319880926),(1288,8560262142083107954821),(1289,2150190453584585897409895756611588),(1290,9298203974172413624516),(1291,76171071437359852419358856),(1292,1139514621721690274),(1293,3449129),(1294,3813571725788028250200155760373684982306095108),(1295,124825649627337670324174870),(1296,76170886956420413016080517),(1297,262473514794756239832709087236),(1298,114861087508179586827198500),(1299,101167217803412),(1300,12618144956902162448454),(1301,139102919516317),(1302,9335097462319832735940),(1303,1531292598621872157),(1304,1720444884832018526),(1305,4685909894469455069254),(1306,1153060606586691772),(1307,1531292598487629853),(1308,828761848111349908),(1309,3137895),(1310,137454121795771),(1311,563017030140936284),(1312,1139511872942481555),(1313,272378244514577812723161440294),(1314,9445746396616224669841),(1315,9408668234492650209430),(1316,1139511872942481541),(1317,226505905651804),(1318,140752589594808),(1319,3579091739247999860806),(1320,4686035998007800537158),(1321,127008962560166),(1322,563017030140674077),(1323,4161183794),(1324,563017030140936277),(1325,846777897163571333),(1326,53332622934064),(1327,140753059373269),(1328,17181769941),(1329,2293911),(1330,1148555905367113890),(1331,12617949317),(1332,68727664902206),(1333,68727664902192),(1334,1013430327178879174),(1335,188022327394323),(1336,208915598884909),(1337,120411020517526),(1338,4612163455519736479785),(1339,193520556818449),(1340,1711436586065633372),(1341,563000536660860957),(1342,15385147574503101579341),(1343,1711554783766872149),(1344,68725651447861),(1345,118761685827731),(1346,12581251468754743345222),(1347,140754603163873),(1348,29058318344),(1349,67101803230257777208434838),(1350,139650392899636),(1351,126035128849273411945013284),(1352,103366442524836),(1353,8449437547608159789189),(1354,12148048020),(1355,3407913),(1356,6641584539998488272936),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,114861087508179586827198532),(1362,14610298737421724516418),(1363,68726725247024),(1364,14021056788618216644637),(1365,1819524075560099884),(1366,3023201),(1367,486445940870971409),(1368,15369699512),(1369,1157550457016516708),(1370,9224371956933029675165),(1371,1148538865957093533),(1372,2531609),(1373,2531336),(1374,402911936794673563889425295793762731180036),(1375,12545173125541533229092),(1376,4686035998007800537150),(1377,15369773240),(1378,828761849185280148),(1379,272378244514514778272773226518),(1380,12617949348),(1381,9224227824150620029085),(1382,12752167062),(1383,9335097462319832473764),(1384,186930197864530),(1385,102767254987942251570307154),(1386,1720444882952634419),(1387,50583239688214),(1388,945894393560854487196821405758),(1389,229254349103186),(1390,572025879065829414),(1391,3481897),(1392,3407920),(1393,228715465605246),(1394,12581147889262586806310),(1395,436895898602438685),(1396,1135032458745290793),(1397,109413756452999),(1398,31435797993673398306619428),(1399,14646949005897947717636),(1400,42540407589477549259031706479166587036),(1401,103370500236973927715029079),(1402,139654017376430),(1403,140204511707358),(1404,93091199117336788429250566),(1405,238047824592932),(1406,4847951511615472829498664418328628),(1407,33249445004553216240173104),(1408,17114243222),(1409,9335097462319832539309),(1410,2793494),(1411,50583239802902),(1412,2097321),(1413,3449113),(1414,2629913),(1415,15503909048),(1416,15503990968),(1417,69521019982594984262156422),(1418,4612235513112969232461),(1419,1607845547359404080),(1420,13208422760010325221446),(1421,9445746396616225038496),(1422,9445872500154570481824),(1423,3579091739247999860758),(1424,262468981064678267941168398340),(1425,9445746394417134698656),(1426,77379554476576516559077533),(1427,101167015649303),(1428,127005942497455),(1429,8117504253864033755205),(1430,1035944471051493460),(1431,1022420481855627428),(1432,8449491592453157101716),(1433,9408852906269715513494),(1434,8191210148874247389329),(1435,936845490254913671),(1436,1135011021691650204),(1437,101167016493191),(1438,131403989008559),(1439,9445881522744840306863),(1440,101167217893526),(1441,572017632124321840),(1442,572013783833624624),(1443,115461676867482286417764446),(1444,13208364209916567396390),(1445,9408852906269715611798),(1446,1657384043480211527),(1447,3984965147614998274096),(1448,13577375654783514107952),(1449,101167016493119),(1450,7047484998006233907348),(1451,208915733127260),(1452,1071978770998018193),(1453,77380661434328480975593634),(1454,69827176415294),(1455,572025877991956509),(1458,116558702747783),(1459,4259861581899101094426463755760898502819889156),(1460,314470019275912684102266372134),(1461,563005484933038128),(1462,125355601207437),(1463,1769641),(1464,108211847831768195333365839),(1465,2302000),(1466,393224),(1467,130307430383781),(1468,1153061709319749822),(1469,10921224649951651635236),(1470,76472122102460217629556876),(1471,15053020599039849799746),(1472,13577299091390624038989),(1473,1130522268155822230),(1474,3547177),(1475,202317321011248),(1476,1026940575633997924),(1477,3023129),(1478,968371786755506323),(1479,118209647976595),(1480,572010485097603134),(1481,1585336894333083733),(1482,1153061709319692478),(1483,6973698021710791721117),(1484,8560118005452407636017),(1485,3547184),(1486,10921215660898096906281),(1487,1468220762757849127),(1488,122060287959250),(1489,17114521813),(1490,7969930302377627287687),(1491,8117540287063797440669),(1492,9335025395928627847325),(1493,1148557008368713906),(1494,1148536666665402575),(1495,1139529467276443853),(1496,8117540287063797440645),(1497,1612358492567167043),(1498,1540282755446358035),(1499,62870636594536924620849285),(1500,1144034165945630846),(1501,7674638256169058181253),(1502,193520556802125),(1503,1044961021927252132),(1504,968383331761438748),(1505,1585335794821406800),(1506,25503432811),(1507,208915733127269),(1508,208915598762076),(1509,1585326998728441905),(1510,972895730905170070),(1511,208915598639163),(1512,14094753694022032146479),(1513,841831266974935055394060419076),(1514,127008492937429),(1515,122060220833942),(1516,140754603188446),(1517,1603340298196131876),(1518,9482775003198496850098),(1519,940932357460450251106844975108),(1520,18790817797),(1521,10920940892388331913233),(1522,76775349875234925918404774),(1523,1135029716073300092),(1524,13134568226422474448964),(1525,13134550210374026240036),(1526,4612172463818771496996),(1527,210015244607582),(1528,126034354081518715711144013),(1529,130857387729111),(1530,14094897809210108289103),(1531,21475876923),(1532,108312969494662),(1533,140204713033950),(1534,1711543788650594349),(1535,10920940921525859852293),(1536,130857387614421),(1537,2531350),(1538,10367538570177045364744),(1539,468400752277356552),(1540,169328347815977),(1541,118210252128422),(1542,972895727079120967),(1543,1720444884026376251),(1544,8043748802220791185540),(1545,12064648055249806393410),(1546,981902380337037398),(1547,1445725307562344510),(1548,507926),(1549,77077802650529023699435670),(1550,4161085457),(1551,1589840494832894014),(1552,1237040),(1553,29058473989),(1554,1139540462862303419),(1555,7261652348774667755357265938145318),(1556,1026924081281597608),(1557,572025878663118940),(1558,122408425186410819356295234),(1559,119688342092277903713206338),(1560,3547198),(1561,1004420928631717972),(1562,120960709206164),(1563,13208422760010325221414),(1564,140202162454706),(1565,140202162454709),(1566,13577366645385034596400),(1567,69520023831396705119682694),(1568,1585335794821480533),(1569,1585335794821480477),(1570,103366442524835),(1571,53332622835720),(1572,1044953874564259973),(1573,17181352105),(1574,3121200),(1575,118761685926095),(1576,8560262142083242008711),(1577,1044953874766020741),(1578,70126110225840185393381574),(1579,27649359920),(1580,51682885648406),(1581,139102651064525),(1582,9445881522747927675086),(1583,17181638837),(1584,972890232742617221),(1585,115465624213968196417077286),(1586,1720444885033402462),(1587,1148538315999994054),(1588,64382089111547529435299997),(1589,8412683654553561759844),(1590,140202833797304),(1591,1531279404817883141),(1593,981902380739747991),(1594,9445746397715736682656),(1595,1153045214162182304),(1596,38388006945228844958466096),(1597,123314344747336099095519298),(1598,106395803275655029040357470),(1599,127008090284179),(1600,1130525566757953671),(1601,14021128846213060010052),(1602,7342560826347343609896),(1603,1720444883556876350),(1604,4058752123909836505136),(1605,118761685311583),(1606,126041880375620437686001705),(1607,1044942874816946247),(1608,9335178527112722612397),(1609,129757876101316),(1610,92369111253032),(1611,972895731307823254),(1612,6678478045741919027240),(1613,4686022490508124471376),(1614,8117526753722108256404),(1615,7859128219301800099880),(1616,127008962560135),(1617,999917878961823879),(1618,8486358059002610696360),(1619,130857387728993),(1620,140752992379064),(1621,1040455223679320279),(1622,69827377741886),(1623,15571017912),(1624,15369691320),(1625,1031445275444158674),(1626,1031448024491663570),(1627,9445872506202488479932),(1628,1603340847884836900),(1629,1126026915805282482),(1630,990910679573217413),(1631,3547158),(1632,7969952820925654245509),(1633,22884556850),(1634,990910679572783237),(1635,8302034753247350751377),(1636,8302034753247350358161),(1637,1031443076219551892),(1638,70126147096801536703266948),(1639,1720444884026613847),(1640,8560329700476840345736),(1641,9335178530960543547549),(1642,29058572338),(1643,13134550210372281212969),(1644,2924853),(1645,972895731106570390),(1646,27649286194),(1647,549493036112322610),(1648,140204712902846),(1649,17181761752),(1650,972894631594926228),(1651,140203303641304),(1652,17181745368),(1653,2924865),(1654,140752992379096),(1655,30830486412040401280090116),(1656,999917878962176135),(1657,130307430326444),(1658,17181769943),(1659,122060220833927),(1660,33249445004552116728627268),(1661,71637304344289428509073540),(1662,9445746397716005191837),(1663,22817710147),(1664,139645426655299),(1665,9445746396616225063007),(1666,9445746396616225063119),(1667,15101255815),(1668,8302034753247350726816),(1669,1031445275444158612),(1670,990910679572709523),(1671,1040457421158686884),(1672,563017030140936221),(1673,8302025743848535875744),(1674,382851052867067954),(1675,9408852908469007302810),(1676,8302034753247350751389),(1677,8302034751047790600349),(1678,127008090030249),(1679,17181630648),(1680,1657385142991847465),(1681,4685968444013859700798),(1682,108207346826211459544408102),(1683,8560320693277451485382),(1684,1062977070777794597),(1685,999919528296767638),(1686,8560329682881567031432),(1687,140199679279254),(1688,140204712853688),(1689,9335065929974743187652),(1690,1040432680939102358),(1691,20670996533),(1692,125906229469332),(1693,8560118005452542083205),(1694,8523224517305122979973),(1695,2576128491667288936085707345477676),(1696,981901280825409620),(1697,139654017433777),(1698,103367843513969610435764303),(1699,140753059455189),(1700,4686036004055785652309),(1701,71335183677961894102401192),(1702,127008962560169),(1703,4686036005155297280085),(1704,76473265944715673285705885),(1705,123709689569415),(1706,9445881522748464136354),(1707,77380587633858430155210914),(1708,6789194545579406041221),(1709,25568985136),(1710,1468229559052197894),(1711,472950223541155072772687437957),(1712,1720497661725851751),(1713,51682885672982),(1714,140203303641272),(1715,14093884498193632993367),(1716,17114603704),(1717,1531292599292977237),(1718,20670013493),(1719,16980385976),(1721,1013429776952729733),(1722,17114833121),(1723,8744801644812892143752),(1724,8560320698774741164228),(1725,15571026089),(1726,9445872513898734256301),(1727,193520556818509),(1728,12876304794493026664514),(1729,130857387729065),(1730,981897982156111924),(1731,4685936921015491215398),(1732,139103322169528),(1733,436899197473169490),(1734,14093884489946423287870),(1735,1008926177124515936),(1736,262470492037476332790507159556),(1737,15976758422209103831069),(1738,122060287959187),(1739,1387164214124494889),(1740,8154433770812364849288),(1741,7969952822025636069509),(1742,8560118009301034123397),(1743,1153060608667254963),(1745,8707908163811694452869),(1746,14020912744354546688092),(1747,103915929854108),(1748,103366241099940),(1749,119687567288493311217205314),(1750,855778498543108246),(1751,9408965508355497230498),(1752,8744770122914773704864),(1753,8117540287063663362181),(1754,14093884498192760496190),(1755,262474119257666047147430658054),(1756,1720444885033345086),(1757,137454121795765),(1758,4686036001307274756144),(1759,2535571103424878000936832075251758),(1760,153937466695687),(1761,1657381843852976176),(1762,8412530535465772695652),(1763,104465954152614),(1764,1148557008301703358),(1765,1012738319093439253098075930628),(1766,2150190453584401461496005454520324),(1767,122060287959238),(1768,97867675459607),(1769,1711436585126027349),(1770,115465033918169381509677135),(1771,2150175606465433851069546549665796),(1772,6936831700869695224794506349174788),(1773,3689691126247949647876),(1774,30226355566146061204504580),(1775,14906410433264178569257),(1776,841829452995864776645932007428),(1777,30225949706249592599814150),(1778,31242719746572683455536575847804471130921380626438),(1779,6937425968304303876752357196316694),(1780,6789212564924643917876),(1781,169331569106985),(1782,25502392427),(1783,1139509670227738676),(1784,1585320401457242183),(1785,238051045842985),(1786,169331569106989),(1787,1153061709319823535),(1788,9408965503957450621078),(1789,1720444882952634415),(1790,7305658333200229924999),(1791,1139536065150828644),(1792,262473514278206863475046973444),(1793,119688268305299409180672066),(1794,487302628465918862920328353238210247467012),(1795,12752191651),(1796,1130533264413204676),(1797,76473302878739515617616004),(1798,104465954054279),(1799,311992929976338370547667230786),(1800,1135026966690889852),(1801,1135030815786934396),(1802,1144038015041675390),(1803,1035947774888738918),(1804,77380587633867778487451857),(1805,1540340479806816278),(1806,13208620918393929523301),(1807,7139670654000441053934441030262788),(1808,101167217795220),(1809,1914090322020597808),(1810,981897982156013608),(1811,13134568226422474448932),(1812,9445872513898734297293),(1813,886453928013460644046087454743),(1814,12617964804666367746055),(1815,8560226107788530884753),(1816,140200082030615),(1817,311998672742916423160309596226),(1818,20669964307),(1819,8458747822204953894204662205554694),(1820,1148541611312906280),(1821,125906699329705),(1822,487301631484005460806741410000176595124228),(1823,140198873841715),(1824,860287045972803741),(1825,1932095923027591238),(1826,21475344431),(1827,9371648620262064889941),(1828,17614319690375003757757909580850020358),(1829,13577272069241694453807),(1831,2515281263158786803703399991230492),(1832,7305671841799350550630),(1833,1040435979876712617),(1835,123155436830816),(1836,1720444884831682607),(1837,1720444883556876379),(1838,1144041314314469545),(1839,77380661434362018496241826),(1840,1044949476047913029),(1842,1589831148581290032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8340acc58b03ad 0x11fc49041cf8422 0x4f22a8c853099e 0xa941548805026e) (w 0x24ac53b413d8126 0x133c3e782a591aa 0x25646ce885304b2 0x3ac3d286ab8b16)) (q (w 0x374049880503f6 0x73c360c27304ea 0x1542378c13d0556 0xb4c42e855191ae) (w 0x201437881a3054e 0x2c22378c0dd0126 0x9cc0e782df0d16 0x256442941cf8556))) (q (q (w 0x2174490847f05bf 0x217c0e781a305a6 0x201409e86f10216 0x362378c0dd0126) (w 0x201420780b31abe 0x8346ac80d891a3 0x234415586c111af 0x24c37880b3081e)) (q (w 0x161c56187248d83 0x215c42e8add10aa 0x6640d181a905a6 0x24c40286630d82) (w 0x73c46b89a28d83 0x73e0598805081e 0x36bc392c23d028d 0x214c23f8921098e)))) (q (q (q (w 0x83453288051aca 0xcc01d858b03be 0xaa416987a510ba 0x73c0d181a70352) (w 0x47c08b86c110be 0x24c40286f10166 0x162c69d41cf81ba 0x1aac0fd817f0d83)) (q (w 0x9d413980eb0f4a 0x24c402813d0556 0x1a2c494413d81ba 0x214c23f885d0d57) (w 0x217c490846f12b2 0x24c09e86f18216 0x154209ec1cf01ba 0x1f1c631455181ba))) (q (q (w 0x23463aa87570f0e 0x235e42984cf11aa 0x154442e89b50d22 0x215c37880dd0b16) (w 0x4f40cc81a9054e 0x4f60e780dd0126 0x2cc06c803b0d81 0x73e049813d081e)) (q (w 0x154642b895911ad 0x1da42188c8f0a15 0x104c3a1893b11ca 0x1a2c429885d08fe) (w 0x154442f89b51aca 0x1e94019803d0b16 0x73c0cc81a70352 0xfdc06e813d0166))))) (q (q (q (q (w 0x2b0416f413d8126 0x24c09e82b105ce 0xf5471787ce839f 0xc6419b850914ee) (w 0x28244a08415085a 0x1f0c3e3858b1276 0xfdc2678c870f82 0x12cc17a8d568aa3)) (q (w 0x20142a888530d22 0x73c42e46f185ce 0x198c42688570de2 0xac404982af0c1e) (w 0x24dc42f41cf827a 0x73e09e8093039e 0x256442984cf14b1 0x25d2378c0930c52))) (q (q (w 0xba423e8dad03fa 0x2c7c6c582e705d6 0x1a4442984cf0aa2 0x162c56389b50672) (w 0x215c402884b07ee 0x664378885d1102 0x24c0e781a9027a 0x2aac01386a28de3)) (q (w 0x36b413a81fd0f4a 0x3842a882e7055a 0x1bc44ac885301be 0x69c09e88051096) (w 0x24c0e781a910ae 0x53411e80a08aa3 0x1f3c344808500ea 0xbe4307827501b2)))) (q (q (q (w 0x131c08583d507c2 0x1da4282850b1bd2 0x217423f84131276 0x25644da88530d16) (w 0x154442f8a470b16 0x103c09e81cf0352 0x216049880507ee 0xc0a06cc93d05bd)) (q (w 0x25d42f785fd0452 0x2f3c323864b0412 0x444464850b106e 0x23944db87690f72) (w 0x24ec4d487210dbe 0x362c209874d0e86 0x214c345848110ba 0x215c2c58959136a))) (q (q (w 0x36442f884b07ee 0x42e04980850fd2 0x329c1558e0d15f9 0x168442a82f9126e) (w 0x28dc4d487b90c96 0x1a2c429885d0902 0x16040d489b51aca 0x1fa406c885f0216)) (q (w 0x24c40283f7010a 0x2e5c16c882c810b 0x160430f40939c76 0x42e5598c4a81b3) (w 0xdec1f6835106d5 0x2864106825f0b7a 0x68c0d481df0396 0x5c1388075007a)))))) (q (q (q (q (q (w 0x2cc049852d01aa 0x161c69c81851c76 0x74456440938216 0x22cc5598a19124e) (w 0x85c328410b82c2 0x286416782e3041a 0x42c0c28e3b0582 0x2b345a082af02c2)) (q (w 0x2b3a049c26d0126 0xae4042410b8302 0x4f64888780810b 0x2c620e5ca3b1691) (w 0x120458341cf8b82 0x82656781fa83a3 0x6aa11ec25716d5 0x2cbc10441ab8b06))) (q (q (w 0x77c1168a1904de 0xe9c2de420983b6 0x36e2137c5470a8a 0x36aa138c7af120e) (w 0x1c843cf42df8e96 0x1fd449e88a28607 0x6144d882088a5b 0x154654487588413)) (q (w 0x6aa328c1ff0be9 0x1a2c4d641ab80de 0x235e17588d28de3 0x266a490c7511b95) (w 0x24a626683d70672 0x264a495c47f160d 0x89a4b1c31b0736 0x206c1b586e9066e)))) (q (q (q (w 0x14245b8831907aa 0x24ec3c38767082a 0x89e3a8875511ca 0xc424cdc5a71b7d) (w 0x21de7108b3110ee 0x26b625084b10045 0x147a4d8c5d70d11 0x12cc67e4a37829e)) (q (w 0x2a2605c840c94b3 0x2b0624f84af1b09 0x14563c2eb17a1 0x1acc1408df502ee) (w 0x270438c87c10e9a 0x2d347194afd882a 0x23943cd843111aa 0x2cc613e87050e16))) (q (q (w 0x10c446a8b4d09b1 0x1ebc3db88e50f36 0x18045984b6187ee 0x12241fb8b610c8a) (w 0x2cc60428a8108ee 0x91c1bc85cb0be9 0x5dc0ba80051182 0x1edc38786b30f36)) (q (w 0x2f92387c0e10f76 0x2d860d4893f1652 0xdb41b883c106a1 0x2dae0e588f496c7) (w 0x19125cbc8c106f1 0x1eec33682ff0bc6 0x262c35989070e32 0xae44ac45e38e0a))))) (q (q (q (q (w 0x61c196854a97a3 0x23f413e45898b12 0x10c470788d491fb 0x1b4c4d48de69897) (w 0x31c6382870d11ca 0x6f2647c2ef1b59 0x6645724d3985d6 0x34ee5e8869295cb)) (q (w 0x34d4158867b11e5 0x16845984d358352 0x2f444348d3b0cc6 0x173c5b54d5981ba) (w 0x66417382ef03fa 0x99413382af055a 0x18a4451852519be 0x206443488ab1342))) (q (q (w 0x10ac71e4b6b8572 0xc7447289b7143a 0x9f44c988a30e0a 0x24dc30085fd0352) (w 0x37c070870f0f02 0x2dac33185a11662 0x6d41fb82b91ab2 0x2a0423b848910d2)) (q (w 0x2f44450808517a2 0xc4a387c0851536 0x160469a499395d6 0x22ec19d8e3696d7) (w 0xcdc3b2807511ba 0x10c407280eb0632 0x24ec472879b082a 0x1b442668aa51316)))) (q (q (q (w 0x358c23e86cd0d96 0x21ec06e8b0701ee 0x2141fb8d8b1166 0xae45e8870f1152) (w 0x230465f878a91bb 0x1d942df80271692 0x66430782750d12 0xbe449b89391c1a)) (q (w 0x21ec26384cd1036 0x1d41138a1c9a6b 0x383413a8765004e 0x358c07082f91272) (w 0x21ec0da847d1a6a 0x89e29283f71b16 0x14140cc842b0aad 0x24ec4db8769126e))) (q (q (w 0x89c58384130e86 0x2dac45d85250b16 0xfdc15c88dd1a76 0x2f4438788a91166) (w 0x167c2c48e56844f 0x37434986631662 0x1c3e5e88869044e 0xc641578ae50829)) (q (w 0x15142a586130a46 0x151c19687a291bb 0x24e4706861304ea 0x2064523818105f2) (w 0x161c15c870f0d26 0x21454d8bd1044e 0x39407587648e1f 0x232451180270f47))))))) (q (q (q (q (q (q (w 0x3532572c87b07ee 0x105457288bb1c36 0x1b34365893b11ca 0x37458380f708fa) (w 0x1d92572c52b07ee 0x184c13a8547065a 0x60417c89391c1a 0x1a4c523c82d148e)) (q (w 0xfdc15c8d8b15ca 0x1c3c45482270b0e 0x15f4696422797a2 0x122423b89748e1f) (w 0x2cc62c3862295cb 0x18a46b385e11541 0x1da4281847f07ee 0x104c3a1893b120e))) (q (q (w 0x34d6267847f07ee 0xdda69dc3e10a15 0x1d543ab87870f8e 0x357e12b8b749ab3) (w 0x33f26b2c2f50565 0x89c5844cfd89da 0xbc61788988844f 0x75a6b8c6e71b55)) (q (w 0x7726d0c15f02c2 0x36fe0d4893f06be 0x364619d83391b21 0xac251dca3b190d) (w 0x6a46c18e5d0476 0x383e1f085f89bcf 0x262c5f88e371b55 0x392270dc08507ee)))) (q (q (q (w 0x180457e4e2f8636 0x38de1348e2f1c67 0x3e268ace2f1a29 0x38436687511c5a) (w 0x105472784129c5b 0x1a8c5554b05960a 0x378401782809c5f 0xb7a71ec93b082a)) (q (w 0xc746eb42df906e 0x39261fb84150826 0xc1a68ace371a29 0x262c5558719049e) (w 0x1a8c726c27d14ae 0x37c1fb8415063a 0x2146b18cc301c2 0x684123822a9987))) (q (q (w 0x287437e8aab077a 0x28243728df5085a 0x1f0c34c86a30d66 0x38cc335831d0f92) (w 0x171c661860104ce 0x6d41fb8d1506e6 0x358c07080df010a 0x89455586088343)) (q (w 0xc7435184131bea 0xcfc2164225882a 0x1cc4112870511ca 0x1054209831d1182) (w 0x18bc07080df07ee 0x20bc717866e844b 0x1d0c35989071bea 0x38406f82250e9a))))) (q (q (q (q (w 0x17245a142258c5e 0x1bf455582470457 0x5d42d286da867f 0xc74351833f1bea) (w 0x89430282671c66 0x358c06f80e10342 0x14120d0c08507ee 0x1acc3b4882f1bae)) (q (w 0xef6724874d1276 0x1dca304cdf10d5d 0xef41eb850919aa 0xbf655582fc877b) (w 0x3f46fa8111012a 0x1c8436a86b30dbe 0x104c03c874d0d46 0xf5c497866a80f3))) (q (q (w 0xef43008e370b8e 0x358c07083f71b16 0x2e6c3cf4095899e 0x1b964c58e3c8d33) (w 0x1962398c3070e32 0x24be2d883251c12 0x23760c085b311b9 0x345445188a10b0e)) (q (w 0x38421589a1191e 0x20641fb80dd01be 0xae426984d510d2 0x89c348868b1156) (w 0xfdc5824cc3810a 0x22ac26984d510d2 0x89c32086910d16 0x122c69f4b059986)))) (q (q (q (w 0x2c1c17482eb049e 0x330c5828c190ac2 0x1a2c455886907ee 0x2da2582c2270d22) (w 0xab415782e70332 0x170456786130a46 0x268464788a30302 0x22842c38d6301ba)) (q (w 0x21a440c82b90342 0x89c348868b1156 0x182c4b341a1960a 0x8741238b6105a6) (w 0x99c6e58975117a 0xc746fa826504d2 0xae441884c904fa 0x140423e81d10ffa))) (q (q (w 0x133443f8b071036 0x1dcc368879b1316 0x1b2c472858b0daa 0x3dc366893b082a) (w 0x89c345808507ee 0x1b920e8c1a1099e 0x74419080030002 0x24ec6d584150e46)) (q (w 0x3dc58386cd08fa 0x214345887f07ee 0x60d08227099e 0x1e0c71588371ae1) (w 0x6d470d85250ed2 0x22f421580e110fe 0xae400080dd1342 0x89c34581a1099e)))))) (q (q (q (q (q (w 0x74446e8ab283a3 0x268464788bd0b16 0xfdc00080dd0856 0x1a2c15c88310c82) (w 0x611381a1099e 0x29da0e8c2b91341 0x23761f082571cca 0x36dc631819f190d)) (q (w 0x35fc5bf83d70dd2 0x241c3b486af0a12 0x1d0c49d88e5136e 0x3f437286cc833f) (w 0x67c20a8de1005a 0xfdc6c581b5012a 0x46b180df01c2 0x33fa0cfc0850342))) (q (q (w 0xfdc0cf830b1246 0x1ad4647419f8002 0x1841ea83e10fc6 0x3dc07e850901ba) (w 0x1d3449d86d50ed2 0x1dc38046b59062 0xf843f1814d04b6 0x23946f246e987aa)) (q (w 0x14243b987670daa 0x74445e8c8f0dd2 0xfdc2148d6301ba 0xc642c5887f1062) (w 0x1ba40708d628dd3 0x1ad420a841308fa 0x1a2c6c5819f0ffa 0x684000869b044e)))) (q (q (q (w 0x1d145d9400187ee 0x4584419f99fe 0x287c36580f68343 0x1972113c0e10676) (w 0x17445fd46b585a6 0x17cc55685088dd3 0x1ff42c589aa8e03 0x228c65488a09247)) (q (w 0x10bc06e837692cf 0x287e47289b7120e 0x18041348d910b19 0x2c163028552955b) (w 0x18cc34183cf16f1 0x29dc466882496c3 0x3066302899494ef 0x23fa2a8c55111a9))) (q (q (w 0x301407c4cc38afe 0x1acc3bd87aa81f3 0xac23a4c74d0e92 0x2d9c3d54c058472) (w 0x24ec3bb87c7082a 0x1d5c03380630d66 0x10bc2a887590ea2 0x38d46f04cd587ee)) (q (w 0x1d4403380631276 0xfdc217855118e2 0x161447f4c71899e 0x306435d882e91ff) (w 0x382c2a346bb863a 0x63c2a3482f8a86 0x174c2b34d71865a 0xcb40c38d0e9baf))))) (q (q (q (q (w 0x37863b485029a1f 0x318e4db890718c5 0x1ddc20989b30f55 0x15a23d5c98b1276) (w 0xec0cb49b397ca 0x2ae655c828097cb 0x375a6f2c52f0501 0x28b20d2c1fb034a)) (q (w 0x42c0f74a2d864a 0x2b5413f41ef8c16 0x1ac635881fa9baf 0x389a6f8c4511155) (w 0x1c2c2cf877b0ae2 0x38260b7828113de 0x2dc2705c2e712c1 0x2a943b387550f0e))) (q (q (w 0xfdc3a58011143a 0x5c418e89948023 0x38406f847d0022 0xfdc6b18d8b140a) (w 0x2b52008c5250ae2 0x129c32f475592b6 0x99c2cc4ad58c6a 0xba42e7459984d2)) (q (w 0x2be2337c66f0cd6 0x15d43a44af98d66 0x389e1fb84131c37 0xfdc715c4cf1409) (w 0x38ae71588a09c5f 0x2af271acb850e99 0x2af645e887f1186 0x104c6f9cdf30e99)))) (q (q (q (w 0x392627d8bd89c7b 0xfdc71e8b89116a 0x38f44504e4f9c5e 0x129c25d83f71c9e) (w 0xf9c0504e4f88de 0x38ae1fb8e2a9cab 0x37de32e8df705a5 0x274c40e88b50c66)) (q (w 0x38406f87309cc7 0x22841298c711ccf 0x398c4e988af10da 0x2352638ce4f07ee) (w 0x30243e5842d009a 0x1e7c3ca86b311ca 0xbec32685bf0bea 0xdec10e8901098e))) (q (q (w 0x196443782d30b3e 0x94c2b986330cba 0x207443688ad116a 0x1f2e1fb89d3115e) (w 0xb92731c7970be9 0x198432e859f0c4e 0xbc6a28a2285cb 0x1bcc4e088e50392)) (q (w 0x1e7c3cb879500c2 0xeb41d185f50142 0x22bc32c886f0b3e 0x23743ed825310da) (w 0xeb626785730b82 0x16343e4833b15f1 0x11c41d686270cd6 0x8740458e2f08fa)))))))) (q (q (q (q (q (q (q (w 0x1f6c0a682e505a6 0x133c2b985c111ba 0x21b445088ad04a6 0x1f2c4e988af103a) (w 0x87672783f718e2 0x274c45084fd0fe5 0x38aa172c3f71c6a 0x274c45087f30902)) (q (w 0x87610e82e4875b 0x2e22172c14f0a41 0x296463b8b1d09c2 0x8744e98451029e) (w 0x19862ee864c89fb 0x21bc6d382e706f6 0x22f4319895d12c2 0x11e46818a1c8f97))) (q (q (w 0x37c43a88e2d1c2a 0x1eac31a87fd1186 0x13fc1fb865d12ba 0x7f455e47ab88de) (w 0xb7456f826904ce 0x18cc31b870b19be 0x1eac70482810c4e 0x33fc0b787cb0a4a)) (q (w 0x37cc20a831b063a 0x38f4237857504a6 0x1eae6ff83f71986 0x89c38c80df0dc9) (w 0x17041fb83070ac2 0x21b445682530ae6 0x13f43d58cc313a6 0x2c5c65c421d843a)))) (q (q (q (w 0x389426386e889fb 0x11bc25384bb140a 0x1ba640086331bee 0xfdc37480951091) (w 0x38fa374c8351086 0x177406e83bd0472 0x131c27d864d1ac6 0x20d44218bd905f2)) (q (w 0x25441f86e91092 0xef641f88351086 0x2124374c4c717b1 0x1f9c240893d140a) (w 0x38921dec3f7077a 0x296458e81e109c2 0x1eae22884b3029e 0x34523e5c6411c71))) (q (q (w 0x37c1d88907199e 0x104c5838e250e86 0xfdc23784af093e 0x257641e88351086) (w 0xacc12b81990f31 0x54409c82c30f9a 0x2c746ab82dd0a32 0x369c2cf82170746)) (q (w 0x200432e865910de 0x258641f856f0a4a 0x1e250ec3e51a09 0x131c3e68aad08f2) (w 0xfac58e851902a2 0xc7418d8a1d1c4a 0x18d466f8afd04d2 0x89c4ae89610c4e))))) (q (q (q (q (w 0x114441a884307ee 0x21242e0856f0a4a 0x20fc3d587e70f96 0xef441e8cc31082) (w 0x8c412e4079843a 0x2aca10ec0a90142 0x1e9a113c64113a6 0x1ef45ed423185de)) (q (w 0xc3c4ca425d97de 0x15d412e80950612 0x97626783f702de 0x94c12e886d0e61) (w 0x358c06f80e107ee 0x241c5b3425d899e 0x1d343a18e330d66 0x104c713898f0d76))) (q (q (w 0xef62ba816f07ee 0xcfa23cc069180d 0xcfe06f80e10d46 0xc745ff89eb0829) (w 0x1e9e3598df48d77 0x10b41338759067e 0x1d7468a8cef044a 0x37c46083bd0ec2)) (q (w 0x21a43208cd501c2 0x94c2ba86bb114a 0x38b471b422587ee 0xfdc209898f1276) (w 0x2faa19fc4d309aa 0x28340f287970eee 0x190426a84d3067e 0x169455587be83cb)))) (q (q (q (w 0x258c27e875d07c6 0xef435187410ec2 0x37c46085250b82 0x79466a822501c2) (w 0x19041fb84790d76 0x5bc12988a510d2 0x89c12e88a10aea 0x22aa0f2c691021a)) (q (w 0x7941d68e350d9e 0x1e4345869107ee 0x1dcc3d38aaa83cb 0x2dfc2e385091686) (w 0x281446086a31036 0x37c07083f71b16 0xc744f842259ac6 0x252112c3f7044a))) (q (q (w 0x20f441f88351086 0x1a4434581e51092 0x34a44f7407980f2 0x25649785b1074a) (w 0xc1c18489c10e31 0x79607080df0e62 0xb7a113c52b07ee 0x37c36a876917c2)) (q (w 0x2c1c3a6893b01c2 0x158212ec3f70826 0x1e4113c253044e 0xfdc0f2856085bf) (w 0x16cc17786b083cb 0x12ec32c433f8cbe 0x13cc71243ad8b62 0x268c6708b61077b)))))) (q (q (q (q (q (w 0x18cc400846f1afa 0x1ba450246b18d16 0x23fc41e80950d62 0x21242c286330d16) (w 0x25603c83f705be 0xfdc1858a8519fd 0x142417488c48d63 0x93c38c87690602)) (q (w 0x37c0f286e5048e 0x358c6c5847d01c2 0x14ac367c3f7140a 0x89c42186b1099e) (w 0x38403185508e63 0xcec468842c8aa3 0x20f23a0c573033a 0x1cc416f875d91fe))) (q (q (w 0x273216fc09500f2 0x133c36747618dfe 0x89c41e46cf8d62 0x25416f86910e62) (w 0x230463d407980f2 0x3dc5f085050a12 0x1c6c38f8b0b1282 0x216418386e9012b)) (q (w 0x20cc42f82531096 0x89e03c8def00f2 0x212c42c8095060d 0x388a04ac4cf04a6) (w 0xc1c555871d0b4a 0x2c7447d42df9686 0x37c35146e98a3a 0x215435d856105be)))) (q (q (q (w 0x94c425885911fe 0x330c42b87410ae6 0x216a16fc3f71066 0x1584183871917e2) (w 0xfdc47f88550d76 0x15cc129884b0c82 0x134c4198cc310ae 0x1ba216fc85305be)) (q (w 0xb7a374cc771582 0x2544298cc31102 0x89e03c8833044e 0x217c348809510a5) (w 0x1e441982270d16 0x2565b0866080f3 0x1962113c2c105b9 0x6bc6b242df9c32))) (q (q (w 0x198666789748cb3 0x1cc65f7896b170d 0x17aa3a0c1fd1a95 0x170c0e945d38ba6) (w 0xfb404183ae83a7 0x1e9e2d883250976 0xc1a3d5c1ad1a5d 0x1d5452b47bd928a)) (q (w 0x304234840c8eab 0x1f2e3aa82fe88d3 0x9cc51e84690599 0x216e2228caa859b) (w 0x2c8240fc571103d 0xc2c67748d1861a 0x25161858de2925f 0x28e24aec2b916d5))))) (q (q (q (q (w 0x123453d49619c42 0x25ae1848a2292c7 0x36fa4c7c30b1b6d 0x163c4cd45838b06) (w 0x165e2c785969337 0x74a4e6c30b1b21 0xff46c541d38b22 0x27be2b88a4293d7)) (q (w 0x13f24f8c60f168d 0x15cc3b744fd8ade 0x150410a8cf28edf 0x183c32f8615084a) (w 0x33c14c84b90526 0x1a44526442585b2 0x208e411882a8a83 0x2562415c0491289))) (q (q (w 0xb4c19f49458576 0x25662bf89aa867f 0x1dc4506c1b11675 0x2904524826d07f2) (w 0x288e15b82d9188a 0x26ac3b88aeb1941 0x29245208a230af2 0x2812511c26d056e)) (q (w 0x2c44455848104ba 0xfe443f88c30ffa 0x28e615b8a2307ee 0x3540fd80b902a9) (w 0x26ac6f88ca7167a 0x15e4293818b0f3a 0x296c5488c451472 0x9b415b840f0526)))) (q (q (q (w 0x256441841559446 0x15e459e85ea9447 0x9b40aa8a391432 0x21220aac2b71446) (w 0x1e415b815512b2 0x25663488cc282ab 0x1b4c0e1871f12fd 0x292452080f70ee2)) (q (w 0x120440d87fd1182 0x22ac00884cd04ba 0x230c43f82b704f2 0xfdc12985710d76) (w 0xadc6b78849116a 0x1dc417781c28023 0xadc52482d51482 0x2cc156425d9062))) (q (q (w 0xa4c0c580d505de 0x9b415b8a9114ce 0x158406e8b408d77 0x1aee35d897f9432) (w 0x2124008825304ba 0xadc20788bd1062 0x2cfc17c8ca48023 0x4413682b70d16)) (q (w 0xd9a008c15500f2 0x286c0e24155866e 0x288e1fb8a0484bb 0x24ba51cc57f124d) (w 0x2f8435785090766 0x1f1c36a8a091282 0x290e26787c90f86 0x329c237890f1851))))))) (q (q (q (q (q (q (w 0x19c44f885bf140a 0x58450c8a911486 0x2d0446782af05ce 0x15446b180dd01be) (w 0x153413682b707ee 0x1c74182490f899e 0xb9c0cc81c515be 0x59c72b88cf055e)) (q (w 0x2ca450c8a9114ce 0x206445082530aea 0xadc1368a390d22 0x35c472b82309473) (w 0x249c58186911032 0xadc51c85790a4e 0x8c603c8011121e 0x27341ea80a30fbd))) (q (q (w 0x2f843578d7f0a12 0x290c36a8a091282 0x27c43e487c30f8e 0x85456a840d0c2e) (w 0x14a46148b6d0416 0x15c02984cf0852 0x2a4456682e71722 0x6c06a81611432)) (q (w 0x6cc0098961081e 0xadc5a0826d055e 0x15c0c582ee80af 0xb9c50c8c1d1522) (w 0x2d041578acd02c2 0x15446b180dd01be 0x15e267826d056e 0x7122a8cd6f1145)))) (q (q (q (w 0xabc0b3819906b6 0x292416c8e571522 0x6c61f435b84da 0x30a406a8e5703d2) (w 0x9b415b8a670526 0x94c2e0835b12fe 0x35bc40c88a10ae6 0x15c2a8840f056e)) (q (w 0xbbc56640d5856e 0xadc52482d51cae 0x206412986bb1032 0x103c06a8d6f056e) (w 0x1e41188057056e 0x6c464c40578022 0x361c49e88410fce 0xbbc548818b107e))) (q (q (w 0x2b3450c819905ce 0x3745a08961055e 0x35bc41e84cf1ac6 0x15c40082b704da) (w 0x3792008c01100f2 0x1b3449d84151316 0x160a02bc3f701ee 0x360c2938e5d0466)) (q (w 0x406e8057116a 0x3474461885f03a2 0x160415c89ab0c3e 0x7bc0f4833e80af) (w 0x37423787fd191e 0xfdc6b18a050d36 0xf843f140799062 0xd545dc899716b2))))) (q (q (q (q (w 0x2b5423784bb0632 0x16cc2ed833f0a96 0x323c0f781e90302 0x3562c58d7b1062) (w 0x9c49d896b0829 0x2c1c3b886cd08fa 0x37407280eb01ee 0xb6c06a41d19186)) (q (w 0x2b9a06ac831191e 0x152c49183651732 0x323c0c085b301aa 0x1e426384cd03a2) (w 0x35ec2b789eb116a 0x22ac45e80010b16 0x2c2434588311186 0x615c805707ee))) (q (q (w 0x4400086911611 0x19ac300817a8003 0x1b54359890701fa 0x179c28487730ece) (w 0x89412b824f0be2 0x358c07080df0d9e 0x398202bc1a1099e 0x24ec3ef841500ee)) (q (w 0x1f041ea83e1066e 0x22dc5f78c9b0b1a 0x1e626783f70b2a 0x358c06e89a100ae) (w 0x198c2c584cf0d62 0x7ec2ea8d4280af 0xbbc155827311e6 0x395c69e8d9d02fe)))) (q (q (q (w 0x35640c81a91342 0x182c31b810b03f5 0x395c647410b867e 0x1dc0ef81870302) (w 0x79412082570fb2 0x354451856f1142 0x15c45288190342 0x26d202bc6630b16)) (q (w 0x9cc5a9417b8d22 0x9642f281fb0ce2 0x1f1c0ee850904b6 0x23943ab80770ece) (w 0x37415288d50f9e 0x201433181a91342 0x74642c8085099e 0x3943d281870d81))) (q (q (w 0xbd40d18c8f1c1a 0x1fa4402810b03d2 0x281442a846f0902 0x2140e888570ade) (w 0x15c4298859099e 0x162c15c817b07ee 0x34b2000c0010022 0x3d403082ef02fa)) (q (w 0x37472089230902 0x22f40d489a10556 0x214049826d0ade 0x190441888c31156) (w 0x9e41fb8429081e 0x162c15d817b0de2 0x16ec1bf8c7280af 0x11bc31b8d510c2e)))))) (q (q (q (q (q (w 0xabc5028989045e 0x1bc0d381c303ba 0x19c42f280848127 0x1d9c3e3850917de) (w 0xb9c46a88e50eae 0x6a44d082ab01ba 0x1bc4267827904da 0x24c3c940f58576)) (q (w 0x9b41fb8429081e 0xaec6228a411492 0x38ec2948da902fa 0x3ac647409385b2) (w 0x1e404241d19b8a 0x5f404981d10ade 0x267c6d48c451c76 0x133c15d827905b2))) (q (q (w 0x281424087f280f3 0x133c1fb852d0ade 0x7461b2854a8127 0x38ec10481850caa) (w 0x281424087f683cb 0x1e40f28093010a 0x9e41fb89b51af6 0x1e607a84cf0576)) (q (w 0x22842b780d50aa1 0x22946bd808503ca 0x9e402b80791612 0x162c15d817b0de2) (w 0x22d2000c0110002 0x262c14040118b0a 0x1e630782b280af 0x24e1778b351515)))) (q (q (q (w 0x1c64483898b1bad 0x13a463a40d58e2e 0x5ee3aa830081eb 0x796196858506d9) (w 0x7be27d82fb1361 0x157a104c08d1ca9 0x89629385790ba2 0x1bfa118cc3711e9)) (q (w 0x344a119c24f048e 0x184c15642a587ca 0xacc173867085f7 0x15a42b586130b7e) (w 0x28a4217833701ba 0xcfe26788e5120e 0x6921adc0eb0ee1 0x268c155861304e6))) (q (q (w 0x8ec72e41a58352 0x15460b78afa8a5b 0x20e202bc16f00ad 0x4443884f13a6) (w 0x274c45a45d194c2 0x35606a83048bab 0x9a406f8c0304fd 0x2aac4d38c088bb7)) (q (w 0x133c2ed80d50d46 0x1bf206ac06700c6 0x3162115caab0456 0x1f2a2f2c3ff01be) (w 0x3540b486a31556 0x1794129806300ce 0x94c5b940d5899e 0x179c06a80fc8bcf))))) (q (q (q (q (w 0x17544e9886d115e 0x12447080f68bcf 0x5dc002465581c2 0x198234dcdf50502) (w 0xc1c1eb85e9049e 0x250438c8d7f0a12 0x1c14386898b120e 0x5ec17482eb0d36)) (q (w 0x212442188350caa 0x10b232ac4290f62 0x1c0c6ae866188ae 0x38421746b18e5e) (w 0x1ac638186b108ae 0x1ac435dcaab02f5 0x14146bf850907ae 0x262c47287731bea))) (q (q (w 0x3f436686cb0daa 0x20fc42487b10caa 0x1a2c2f388351086 0x32322f3c54d0852) (w 0x24bc33046559316 0x142446083d716fe 0x239450d894117fe 0x1c5c38d871f01c2)) (q (w 0x1794183856114ba 0x15d4129885f099e 0x216442a884b0d16 0x17442a685e71066) (w 0x179e4ac88a08ba3 0x19862ba86551cc5 0x179a358c9591109 0x2c41e45e793a6)))) (q (q (q (w 0x2c42946c19072 0x174436085e7109e 0x21ba2e8c57f0002 0xec64e45e78c6a) (w 0x150c41782150ca6 0x1b0619489f914c2 0x1a2c6a084f317b1 0x15e45168001044a)) (q (w 0x333c3b046cf8a4e 0x262c48387731812 0xbac36686cb0daa 0x3545a180fd05d2) (w 0x1b3c44880d5899e 0x1b04430888b04a6 0x16fc2bc85270002 0x94c06a46cf994e))) (q (q (w 0x149c36086b081ab 0x174400086cf0af2 0x1b3e2bc86c08d63 0x149c00086b11072) (w 0x1b3c42746b18ba2 0x174429380010d62 0x1ac673285088ba3 0x1b3e06384051305)) (q (w 0xd2c075806d1bf9 0x233407b46f18362 0x1d8601d84268eab 0x240a3e5c3330d5a) (w 0x2912435c63310d6 0x2340a448e18896 0x27e2491c4eb121f 0x29a497c5270af6))))))))) (q (q (q (q (q (q (q (q (w 0x24f604681490786 0x278465e80d30841 0x23f24bfc6350806 0x1b34365898b11ca) (w 0x133c06e88fd81ee 0xae44d588911342 0x260e00088850b02 0x21324cfc5811369)) (q (w 0x21360d482b912ba 0x26862c082b90c9d 0x7ea4d3c24705d9 0x26844c149b1845e) (w 0x24746bd49838ba2 0x174400089830b02 0x260c348899e9307 0x374418045d18ba2))) (q (q (w 0x13cc6c2498381ee 0x27c61278aaa9343 0x2bca4c1cd371305 0xb9c2df856b11e6) (w 0xcfc2ff88db0cd6 0xcfe48388e5099e 0x367a296c52d1b05 0x236e307861511de)) (q (w 0x23be18089f1060d 0x1a72479c02d0a6d 0x7fc183469d818e 0x15fc32749f18502) (w 0x4520c8851473 0x29162bf8a609487 0x342a35ac4b90d69 0x8c1884a498896)))) (q (q (q (w 0xccc1978389003e 0xcfe0d4833e94b3 0x29ee185830d0859 0x12e431a84031569) (w 0x160442689b4950b 0x1d4e1298752909b 0x2a2e185830d1451 0xc1a556c46f14b9)) (q (w 0x41c0114ab39bbe 0x2af612b8306956b 0x2b5625184b51b09 0x2b7e26983fd085d) (w 0x1a8a098c14d0261 0x95c3e64ae784d2 0x2240504aeb84a6 0x7244f682808143))) (q (q (w 0x251e4a38d9693db 0x128c579c403083d 0x504233814895f3 0x28a2233c08b127a) (w 0x2ae407e493d8c0e 0x21bc1d384269453 0x107a481c6331206 0x33641404ab98c1a)) (q (w 0x112c1f2851895f7 0x2c0e05980d295fb 0x2c5e22583eb0a31 0x14ea590c60d1a65) (w 0x21ba29dc44d0956 0xd8c5904b35975e 0x12ac58e852110de 0x2c76242850a86c7))))) (q (q (q (q (w 0x90e17582430609 0x287a590cccf0e05 0x197250fca310bfe 0xf7458e4ab99572) (w 0x2eec59b873a963b 0x360424c4b37829a 0x2cee03388c08933 0x2cf62e183391235)) (q (w 0x241c47286670a11 0x2cfe5f788c28ccf 0x230435383ff0861 0x2d9e1248306968f) (w 0x10b4217804d131d 0xfb41f38e24809b 0x141423a8b7e96d7 0x17046674b6d8a12))) (q (q (w 0x2e463088a2c96e7 0x23ca50fc907143d 0xd6a479c0fd02ee 0x6418a435b81ca) (w 0x2eee2018ab69733 0x2f661b8805506cd 0x2ed25f5c0eb0565 0x54c66443ff87fe)) (q (w 0x2fc6302827c976b 0x138470b4c038aaa 0x95612a8be2983b 0x197e32f8b77052d) (w 0xad60d482b51b8d 0x185466983a70cbd 0x186c5d484270c1a 0x12e4067842505b2)))) (q (q (q (w 0x197e3d68ae08c37 0x17722ddca350b75 0x25744da47ad8796 0x1dac45f495d8b02) (w 0x1dae2ca858f0d16 0x19543cb82530be9 0x19562c8858f0aea 0x1954457876b19d9)) (q (w 0x230c4ae88430892 0x28d62238ce692bb 0x2c3a4aec0ef12b9 0x22644ae8859056e) (w 0x19e4522495d916e 0x1912570cbd51802 0x5bc5ed877b0f6e 0x2d2a5d4c5950b1e))) (q (q (w 0x239c3224bd581de 0x94c371884297c7 0x110c69888bf14d6 0x22fa600c5950b1e) (w 0x222c2248d311536 0x2dda600c8c31802 0x2b244a980db0a7a 0x216229ec92716b6)) (q (w 0x31b44528c011876 0x1ce24a9c8c31132 0x2d6e00f80190046 0x24c42c28655115d) (w 0x195654d88bf0892 0x2f6c13285510efd 0x22bc294816f1756 0xadc42c82b91086)))))) (q (q (q (q (q (w 0x15445d488be8aa3 0x297c2b68585115e 0x1dac32a888b0802 0xae415b884310b2) (w 0x257444c88c30a9a 0x6439c455192a6 0x34ac6ab84af003e 0x2de431988271b2a)) (q (w 0x1114452465589ca 0xf2c17b86548ed7 0x13944be868d16f2 0x15b451a46559666) (w 0x19143d789b70aa6 0x2ccc19b8655117e 0x16442ca858f0ed6 0x154407788a50b26))) (q (q (w 0x15464ae88c31132 0x2e1c129858b1085 0x131c33846558ada 0x1dae15889bb05ce) (w 0x254e44c80ef1219 0xcdc1a387ff116d 0x373c5e287af136e 0x2794336495d888e)) (q (w 0x33c430a82b305ce 0x163c39c80f11946 0x27966ca85910b2a 0xea41d186190a31) (w 0xa040b385490a8e 0x1eec35982b710b2 0x2d6c1988ac30c8a 0x3bc4a68d2b0c22)))) (q (q (q (w 0x111c4ae88af13ca 0x154445f85950b1e 0x2d6a2a4c9531132 0x2d6a2cac49f095e) (w 0x257630684071c52 0x18744ae835d0869 0x165422386910a32 0x139c44c89530a92)) (q (w 0x245420945499132 0xa442c3810a8b2b 0x25b432a410b8572 0x32c445786230ffe) (w 0xd1c45b83370892 0x94c2b98afe8523 0xa4415c88430cab 0xcdc2c985910b1e))) (q (q (w 0x373a148c347116e 0x2b4463e4591898e 0x1b541fa84011116 0x25043e0893b0f92) (w 0x298c21c45938f8e 0x2fbc3e486d50b26 0x229422482910b22 0xa4644c85510a92)) (q (w 0x35222a4c57f0ac9 0x2dfc28345518b42 0x164e2cf86448b23 0x254e270849d0a35) (w 0x10b24aec9d50e31 0x275646c83b50c06 0x27962d085750be9 0x17da531c68d18b9))))) (q (q (q (q (w 0x23fc16f4ad18606 0x127c28c8635093e 0x17602e82b285bf 0x2cce427800110a1) (w 0x365a5adc3410869 0x11145ad46db8db6 0x314c18a4b5b89c6 0x2d6c4aa8d9516ef)) (q (w 0x138c22283e50682 0x11142718c7496f3 0x205400088109753 0x30540008d40978b) (w 0x2fbe308843497b7 0xc4421f4c018a8e 0x350400f80230712 0xb7a1c4c3ef1ae6))) (q (q (w 0x171c338443f89ba 0xb420c4c3789a2 0x24ec3b986d501fa 0x12945dd4c3b8ed2) (w 0x3c407483109777 0x2ff45e78a9c987f 0x31662728dc8988b 0x3dc07e804517a5)) (q (w 0x15e42b24bd398de 0x6dc29a4c6f8a4e 0x1f043e187770f0a 0x14944bd85c118f2) (w 0x185467241b78b42 0x11401688d098e3 0x3dc07e84190826 0x126024855698e7)))) (q (q (q (w 0x31d618983150869 0x16be37f87910b5d 0x223a3c8c3dd1701 0x15e42a34b819012) (w 0x31ee12989c698ef 0x2d0a63ec68f150d 0x16046bd4c8d9556 0xae42c08d2c993b)) (q (w 0xde01b8a169947 0x59c30085930a95 0x15a22c9c28104fa 0xd1c655c16102ca) (w 0x36245e24cc9902a 0x1a2c04a4bc58a82 0xb2e16584d699a7 0x192a26bc4e512f9))) (q (q (w 0xc64298842708de 0x25f62588d088a63 0x5241e683d11835 0x2c6e2548b1a9837) (w 0x280266ac571036d 0x15142de816502be 0x5840b18c0a9403 0x7ac500416385ce)) (q (w 0xcf2500c16502be 0x304e413880b1826 0x2e7e2aa8b9f0aa5 0x97a66cc5851401) (w 0x337e0ed8da100ee 0x20440008cf50f19 0x27fc3af49f993f2 0x7401080170002))))))) (q (q (q (q (q (q (w 0x57c0f58cde93ff 0x301a66fc1f102c2 0x17446644cef84a6 0x844fc4cf18afe) (w 0x5940af801d002e 0xae466f49f98b0a 0x29d4400858b19bf 0x1cf441688271016)) (q (w 0x7400b802119b2 0x76403b802499eb 0x5c010824104ae 0x162c0b0815f003a) (w 0x33220ecc2531002 0x27fe2bf8cf113fe 0x27fc0f882f919a5 0xf740278c129993))) (q (q (w 0x36342fc85530aaa 0x30dc47a85c10bfa 0x1e4c66488311372 0x241c4db8cf513fe) (w 0xc1438e879b0e2e 0x7400b802103b2 0x170406a881483b3 0x20c43d2873b02c6)) (q (w 0x381c66982b70572 0x27fc3c981d905ce 0x7400b802119ea 0x356413880b03e2) (w 0x76606a856d19bd 0x208440e89ff1401 0x76439d85730aea 0x15b400e80170042)))) (q (q (q (w 0x12b406940d581aa 0x159c6738af483b3 0xbfa405c57914a6 0x24444f2416382c6) (w 0x160439d82530f02 0x2bd441686291956 0x7c434786911062 0x5c01080d51032)) (q (w 0x1cf466185bf003a 0x7c406a88191016 0x5c010816102ca 0x35440c8451003a) (w 0x7c42bf856683e3 0x17d20b2c16502c2 0x15bc2e08629027a 0x35a440c413d8b42))) (q (q (w 0x94c0ac880083e3 0x7c4418813d0482 0x3540b0815f056e 0x5c01081650f26) (w 0x303a0acc82d003a 0x381c0de890705ce 0x93c02787af0572 0x4f448d8781043e)) (q (w 0x219c2e0862915ba 0x5943c9856f104e 0x5c01088091002 0x684408415f803a) (w 0x209c6368a4d102a 0x1e4c2b782b90d1e 0x20640af883102ca 0x5c404880101aa))))) (q (q (q (q (w 0x5643d28021003a 0x7400b8021105a 0x56466c881c82b3 0x1bb412a802482b3) (w 0x34c02b816f02a6 0x1cf42b788730f4a 0x5c39d81650f26 0x2c1b18021003a)) (q (w 0x11340ac869113f2 0x2ae20afc0d51032 0x5862558cb70b76 0x58414582b902bd) (w 0x7ac22689f910e6 0x20640ac8691178a 0x1c640b1415f81aa 0x43c682811316))) (q (q (w 0x94c0af881102b2 0x8439e87a502de 0x20020b0c01d002e 0x20645e281610572) (w 0x1a444fc815901aa 0x317c0ac80d51032 0x2044000878d088e 0x840ac869102be)) (q (w 0x35440c801d002e 0x761f8888c802f 0x10d206ac0ef0125 0x169c3214159888e) (w 0x5863458b9482bf 0xc4c07784490871 0x23ba0b1c017062a 0x190a0b2c3d70e06)))) (q (q (q (w 0x8e42ef41eb9336 0x2e7a0f8c5690aca 0x562145caa50e4e 0x204094436389ca) (w 0x20462c28a148b77 0x5c1be8311062e 0x209e404873c9043 0x34ca410c6411042)) (q (w 0x20843b28bdb089a 0xe040b183150622 0x223600b838506fa 0x1cf420985a11c35) (w 0xfdc3b2881108fe 0xc5c227875f17b6 0x363c0b18c150622 0xe141be8381111a))) (q (q (w 0x2044413488d802e 0xc4418b8bdb0eca 0xe141be838102c6 0x12e40694827802e) (w 0x108c20f88210eca 0xc54188888d104e 0x107a410c01704f2 0xc541888827889e)) (q (w 0x1dc1f9488d802e 0x162c1f9c36706da 0xdf41c083130622 0x764410873b002e) (w 0x9e418a83110846 0x7662278017111a 0x1d7c2288a9b1b1d 0x58c0ec8bdb0eca)))))) (q (q (q (q (q (w 0x5c1c0837d070a 0x1dc6af802483b3 0x7642c5836d00c2 0xc4c18888210e76) (w 0x25141f94025802e 0xe042c583130622 0x943d2801706fa 0x1cf42b78e5083b3)) (q (w 0x1d7c5ed80851022 0x1ce418b81d9089e 0x58c60a83130622 0x5c1be8381070a) (w 0x2f7430f41d9804a 0x1d7a1f9c5490afe 0x51a39cc44f1542 0x8dc171811f022e))) (q (q (w 0x19dc1558ca503d2 0x18fc1f986210cea 0x764188881103ee 0x1e9415b826d0c2e) (w 0xc541be8385004a 0x45e18b80170626 0x113c39c83f70ebd 0x59c54a8ac9022e)) (q (w 0x18fc1f987931972 0x29e43da877903ee 0xadc13686170c4e 0xc5c408873d0b42) (w 0x305418a83130622 0xdf41c0838502c6 0x76401287a5002e 0x35a431f41178c82)))) (q (q (q (w 0x1a3c67e411f83ee 0x1e9415b811e83ef 0xc5c3208811004a 0xdf41c281d90622) (w 0x11fc6c78dbb002e 0xc4418b88270ebe 0xdf41c08385062a 0x11bc01287a5002e)) (q (w 0x279c62f4117822e 0x2f6c227882704da 0xc4418b81170eca 0xe041c28163062a) (w 0x943d2801706fa 0x45e1f6836a804b 0xd9c08fcd791429 0x64401a836a83b3))) (q (q (w 0x28542a182150746 0xe164cd864486fb 0x88e29282290445 0x8c114c0190049) (w 0x56a1f9c3eb1aa6 0x2820adc4510d1e 0x2e742a5467580da 0x168445a832906e2)) (q (w 0x239c50d864b0b3e 0x15cc4ee87190e36 0x19de424845104a6 0x277232dc65b13b9) (w 0x22f433b801112ba 0x12a470a8bb90686 0x19de424846f093a 0x192c39cc92513b9))))) (q (q (q (q (w 0x15fc1a18c548f27 0x176e0b785da9043 0x14ee226853b10e5 0x25ba439c35b055d) (w 0xd6c647488d8576 0x113c446435b9062 0x28e2418c85f1122 0x19dc1b4488d8512)) (q (w 0x1f8c1f88813098a 0x286c0e4825500c2 0x15cc4ee82530e36 0x59c2268541118e) (w 0x195c34946779092 0xa1433b84c5084e 0x113c1088289051e 0x1882108c88d117a))) (q (q (w 0x8461448211089e 0x972142c4830a15 0xc14439871b0332 0x299c136884904a6) (w 0x1dc40e182e70ada 0x113c0b38a670c46 0x20c41088a8d12f2 0x65a108c89110be)) (q (w 0x65a12ec03f0a7e 0xa3e2138a49007e 0x13161948ccd1969 0xa3c01d81970b0a) (w 0xca40cb428f889a 0xa044c58ae28a7f 0x32f429f462182ce 0x2f94213453f883e)))) (q (q (q (w 0x1d8212ec25d0b0a 0xca4666403f807e 0xfc0cb853f04ba 0x14fe2c58a6084bb) (w 0x9ec33bc6010f01 0x1dfc3bd86b30f6e 0x22d23b0c5a11972 0x347445e87610f66)) (q (w 0x231c15c88ab089a 0x14fc0b388ab0d22 0x36ac391831e8ee3 0x14dc2d185ef0a12) (w 0x14942b78cb911e6 0x21fc46185d1117a 0x1b4c385877b04f2 0x142a18fc70d1282))) (q (q (w 0x14dc2f78319140e 0x1dec292856f1972 0x14de38689410e16 0x110c29b8c9d1179) (w 0xc1c18f889f0802 0x1a4c4c5871902ce 0x188429f877109fe 0x7e445a88910422)) (q (w 0x6041ad41f98422 0x84431081f9030e 0x8462c5864e83f3 0xc7e2b283cf0869) (w 0xd6e1e583cf0875 0x4a229bc52515d9 0x192a05dc0b30176 0x5bc29b46218b52)))))))) (q (q (q (q (q (q (w 0x1c2e26e8d2a8a6f 0x164a391c52718ed 0x1dc6359859391ce 0x10823bfc4f114b1) (w 0x8b46fe4813894a 0x119e04489f708ce 0x20c63b98d930ed1 0x2bc03183991bb5)) (q (w 0x2f8407e81110832 0x1b4c36489a901ee 0x10660ff82808733 0x2a1c223860d17a9) (w 0x161469348738d1e 0x24462678c2a911b 0x249660883410031 0xf1402c80bf16ed))) (q (q (w 0x294c0f8835b063e 0xd1c2248ca70a4e 0xdec1e2882080b3 0x20ca18fc54903e2) (w 0x21542ba854996de 0x11242b6880500b2 0x348c2f88b42928b 0x215c2b985488be3)) (q (w 0x24c43488853128a 0x15b459984490c3a 0xf0c1d08d84928b 0x94c358495d88be) (w 0x279e2bf885692df 0x1ffa4fcc5c715c9 0x33cc41349ff90ce 0x1a2c331891910d6)))) (q (q (q (w 0x2fac3d24a0190ba 0x177411c8da7019a 0x1854319865d0afe 0x19344818a01080a) (w 0x1a2c5b08ad51262 0xbe4207891d10ba 0x1a2c7248ad49207 0x33845b089a09403)) (q (w 0x246443585b11346 0x198c40289031402 0x582481c85d0d16 0x4dc28f416185f2) (w 0xbe45ca491986b6 0x217434589031666 0x23d419b8b189207 0x131c4db89070876))) (q (q (w 0x26861828b430e2e 0x1c9c37d8c2f1cb5 0x16143a046fb8e56 0x148c29288550b5e) (w 0xf5c2cf86fb173e 0x1e6c69085f507ba 0x1c5c38e89b7120e 0x251400088591096)) (q (w 0x21742078253036a 0xaca393c90310be 0x154c0cc8337135e 0x1c9c18347418aaa) (w 0x22044d082e905d6 0x2514224885f10ae 0x2ccc48180ef04a6 0xc7a393c85d081e))))) (q (q (q (q (w 0xd1c4a480590c22 0x201407787270afe 0x103c59989030892 0x2dc4145405990ba) (w 0x1b8c419428b906e 0x21742078b3300b2 0x2b041ae851880b3 0x139c077890d0876)) (q (w 0x16442986910c3a 0x21742078b330892 0xacc00981b280b3 0x4ec09c80d31b4e) (w 0xc8c58b84051572 0x53c4bf8d8512a2 0x1ba429d8a1d11b6 0x213c42e86910956))) (q (q (w 0x4e62948059123a 0x6644ee8c630e2d 0xb9c2b988db0566 0x4ee55682531686) (w 0x4ea1aec253098e 0xd745eb8851099e 0x16448e884f10ba 0x4ee129890310be)) (q (w 0xcdc1ea8cc10f9d 0x133c219896f11ba 0x3ac0728851004a 0xd762b980dd01de) (w 0x4c195807316c5 0x28c40cc81ca8867 0x25fa0e5c62700f2 0xc8c56a8d85029a)))) (q (q (q (w 0xdbc1b8834513ee 0x10cc3d2806d0112 0x25bc46e83d50f9e 0x215c2b9885f1102) (w 0x249421c434590a6 0x100462d8bd709e2 0x72c4f083448867 0x21442678b4305ce)) (q (w 0xd7409d86190866 0x14a4292813910a6 0x213c42e880510aa 0x217c4408059123a) (w 0x20cc2b982531206 0x6c5b1413990ae 0xec60380d300c2 0x12e4219854b02ce))) (q (q (w 0x332c413835d0ca6 0x2c308852310a6 0x161419486c10c3a 0x220412985730272) (w 0x240c42f885d100a 0x20cc02c891d109e 0x3bc219400b90ae 0x2c2e888510273)) (q (w 0x164427891d100a 0xf5c590400b90ba 0x16942fc87c51556 0x1e643ca87870b46) (w 0x133c6318d871692 0xac209dc5250b82 0x2d142e082e706ba 0x2154292813b0332)))))) (q (q (q (q (w 0x94c2b986230b0a 0x20cc48e88591096 0x217c2678a3910ae 0x2c2a088531206) (w 0x2e02c884f10ba 0x2c42888050271 0x16448e884f10ba 0x2e02c891d16de)) (q (w 0x1472009c01301a5 0x5c4603405989ce 0x72e24687928277 0x10044a88b5b1b09) (w 0x2de40f8434588a2 0xd761a3857f0a4e 0x3a42878c530f49 0x18744a4843501e2))) (q (q (w 0xd141ae831f0c22 0x20142bf885b068e 0x18642a240e988a2 0xbbc63a8b13031a) (w 0x26fc6c28611069a 0x1f221aec4370876 0x215c005897b1736 0xd72219c83304a6)) (q (w 0x3bc68d851f08a6 0xf5442a82cb1b2a 0x27946e1859f0b4e 0x1f143cd85f50bf2) (w 0x13fc42c884b100a 0x220422384290016 0x20cc12988570ae6 0x26fa1aec14f0866)))) (q (q (q (w 0xb9c077843b12fa 0xd746dc45a3829e 0x215c223800b0b46 0xb2c23d8b5686bb) (w 0x1e6c2fa8dc30b4e 0xc1c38c871d11ce 0x2164425835d0fd2 0x2204214800b09fe)) (q (w 0x20cc12988570ae6 0xe9c01b42cb8866 0xde0c385450a8e 0x16841aec56f17d1) (w 0x168e23f8a228867 0x2ffa371c8ff10a9 0x10d20b8c1710fa6 0x1a14306861d0aba))) (w 0xabb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,762603103169222970812621963268),(5,12080611380),(8,139653614125156),(9,810733704834072711),(11,163),(12,119860593524869),(14,1013430876867133585),(15,119860593524871),(17,119860593524883),(18,9798992004),(24,7674638256168252850309),(27,76170886956420411069636741),(28,98967322140813),(31,990910679572848773),(35,1324083581899038729),(36,108202698242201282962071559),(37,13208337187768711176199),(38,6936846558568276579038940627583052),(43,229254952820777),(44,9445746396616225120416),(46,896320791397974151),(60,138001461330070),(66,6235476935654773530676),(72,113260906021007),(73,67101729398244386383511697),(74,9445881522747927412910),(80,7674566190327542120583),(85,1026920227353051177),(87,1531274456545288211),(90,7342691439533838475398),(93,6936696433976968110220),(106,67103315863271821391667345),(107,116560313417877),(108,140752992010409),(109,140204712763580),(116,9371986444667862810676),(122,9445881507353825239200),(124,3837138962656104988680),(125,3837138962656239206408),(131,9224371956933029240979),(132,122058341245070),(133,76473007690295891901784214),(139,8560212596989648576648),(143,9298203974172413665476),(152,76472675441733133644497041),(154,7674638251220450508936),(156,1139529467410686114),(157,3837377657284981751813),(158,572025879065829424),(170,1044953874766004295),(171,1616862093402497118),(172,1013431976379171014),(173,140202833838240),(174,2941237),(175,1711436586065559629),(176,17114833111),(177,118207298977924),(178,792320012448562782685475995714),(184,32644834507279760959545349),(188,10773132750418941878276),(189,69825297104949),(200,810742502202318980),(201,1026919682631073957),(202,1026915284316102788),(203,1026919682362613892),(207,572014334193606723),(208,761166618121920597),(210,77077581330115491655917730),(213,1040432680335081607),(217,1035923583082487942),(219,38388006927213896558952489),(222,32038674249289998237229062),(225,12752167047),(229,563009332753801245),(230,1071984270166999137),(231,13208440781555660283974),(232,8707908163813103665289),(233,33551491928950896100589612),(236,76170886956420413217358020),(240,9445746396616225054880),(242,1031443075212312709),(243,1806001728584532012),(245,7707625171273088210691284502265902),(247,140204511453359),(248,9371990951566763475142),(250,14093884496543895789647),(251,1148541614803320989),(252,139649050722388),(253,102266259734690),(260,932333093527847048),(264,14295695529),(265,71335072983970160288530573),(268,125908847091925),(270,62870489056614781230874760),(273,13209309965838315200559),(274,140203236565199),(275,860291444757594268),(276,981897982155833478),(277,122106193731505510311919660),(280,945894393560854487196821340198),(281,224857241894961),(286,563005484933038097),(287,1071953480082833553),(289,175930383654953),(290,38387896264764402096791593),(293,15089914065744040411177),(294,21475205137),(298,1333122667058069521),(302,8117540287061784068261),(304,11879645328),(305,114861087508177387602452557),(309,15237452008780970213426),(311,9298203974172413362340),(312,1715941285405974590),(322,1585335794821365837),(325,3992312526388641358674691958956517101692166210),(327,8302025742197389066405),(328,876630),(338,1013430876934627488),(346,127006345175209),(356,124258908332187),(357,569520428339950990958921769012),(358,75566202618122521378521275),(359,851279847053607069),(361,1139514621251829917),(362,1031425481885720733),(367,9445872500154973249752),(368,138551150149788),(370,9445746396616225063069),(374,4649056922773817245740),(375,12819202210),(376,140200551784613),(377,9445881505701738938530),(381,124807321944214),(382,14906410433264178561068),(385,3023169),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,628943666177933535169052573894),(400,1459221259950268420),(410,564565947730748943468252504199),(414,1468220762757849094),(415,124830151204885094699114583),(418,8302016736099860643892),(424,1035945575865442438),(428,1062975419496824969),(429,1076479072627450006),(430,1603340847884836932),(433,1148541614467727558),(443,945894395663963468229256208478),(444,15053020595190753755202),(446,5111741693517791356361587926827173),(448,932334193106534532),(450,940872213290162886922021060654),(451,21104030009139818081447655068085469228),(452,626465669999504546960073957460),(460,15827756825788771803165),(463,9445872495206566863053),(470,9445872513899338244253),(478,9408843893572164190248),(484,1035950524204638342),(495,1585335794821341201),(505,123709689569486),(508,9408979013654069706914),(511,188022797295635),(518,981902380739747986),(523,940872212773717115899065573444),(524,169328347848749),(530,1139527816062607517),(537,1603350193733673028),(543,9445872500154771898583),(557,186923352809557),(558,8117553784115428565140),(561,999887088206897294),(563,42207532655818064186526375102639046791),(564,117661972979867),(572,468400752277356561),(585,2150173130585465956269840052797468),(588,2515281262251981731506388558430236),(607,8265136760400524206236),(608,1135030266232471708),(610,574473397533615127270834634884),(619,1148557009174143191),(620,311992929976338370547801489474),(621,311992929939422362203222278210),(638,4058770141607484588068),(660,15436906723),(662,1144041314314608809),(664,940899719710127775770143662117),(667,31435871794160492026937385),(668,13134644787616005259300),(669,1153060607929000084),(670,9445881522744840331426),(671,17181614249),(672,139103322153144),(676,118759335821352),(680,4686036000207494955093),(684,13208620918393929523270),(686,633902377953658718470366806190),(687,1148548762434330850),(688,393238),(689,131404995559591),(705,8523413694878959665321),(708,129757741392005),(710,38387896242240905932324934),(712,1010265461440143036158560649282),(713,126041880934135517332611125),(714,1531393204271358005),(715,32946955232168386186657838),(716,3991977687542609296293890848427492571015880708),(717,4686036001307274756137),(718,10920940921525658525704),(721,563003286044205141),(725,1878069770868924493),(726,1711436586065633325),(727,307042076882518952194490089516),(732,138554371768524),(733,56825896815999337094086801),(734,138554371571884),(742,14295474323),(743,314470321470415540720478142508),(744,139103724535895),(745,1148545463832322223),(746,1144039658133823529),(748,139654017630414),(749,454911394677334035),(750,131407076245678),(751,139654017433774),(753,1391682112235454526),(754,6308945939),(755,9445872501804106473676),(757,1071984270167023791),(760,4685968448412107653182),(772,871613155500394659892387553359),(781,9482765989951055503517),(784,208915598639149),(790,208915598770235),(797,9408969982265559056532),(799,1144052860663316666),(804,1044961020786016365),(806,1153061709319880894),(807,15571001528),(808,13577299093589848334373),(810,4058770141607283441705),(812,127005539819670),(813,2940969),(815,3837377668280903663657),(816,4058770140504751734825),(818,67627414970435),(819,124834577955048839111696463),(823,7748194942240954539450896461873196),(826,936836693155217543),(827,208915598712883),(842,123709958054101),(843,12545173132139743846429),(844,3022896),(845,93091199274969922682601478),(846,8117526762517664342163),(847,335894),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,7748447747163028619411),(853,140204712886460),(854,8560320698775009263749),(855,12618144956902162473030),(856,4058752123909970722864),(857,3547445),(858,77380587633854580723564701),(859,19948751844240868136501252),(860,3318025),(861,14905541226990418698284),(863,3318029),(864,76473118411324070309560488),(865,3547409),(867,3173137230899041058820),(868,3514653),(871,1139529467276009619),(873,3514649),(874,3547417),(875,3318043),(876,3416349),(877,267426484283635804529978843172),(878,1026906480504545308),(879,3547421),(880,3252517),(881,1153045211745386548),(882,1032472219045813338982746046470),(883,3252519),(887,2892073),(888,15503335559),(889,3547433),(890,1769972931565568044),(891,14352044320389790793794),(892,27984830514),(893,7748690119767936687079829908586562),(894,1819512527466643500),(895,1842030525603495980),(896,4058770142156972343376),(897,14942340130748496445506),(899,229256563753013),(900,562996686222671901),(901,1013430327178879126),(903,8523427187534893187208),(906,124809670992077),(912,3547457),(913,127008962543780),(914,8818579617206003564698),(916,3318085),(918,3252585),(919,3318087),(920,572015983528230960),(921,1878068121400131634),(922,3318109),(923,3375145),(924,3121193),(925,756685010740740136),(926,1026900988382969956),(928,7261637493191042538686624377397346),(930,2941269),(931,231453372358738),(932,12581165904211053289513),(933,1787965337157812228),(935,235303877705781),(937,2751643656),(938,2891798),(939,3514711),(942,1153047409963302952),(943,954843394345042004),(944,563006585048571940),(945,13134550210374361784388),(946,1134987379439861884),(949,945851479941218425294440882286),(951,14056914439506230026281),(952,130881605602802102713688117),(955,3416421),(956,3449189),(957,3481957),(958,9335047913923944972316),(959,8449613206687674122437),(960,208915598884965),(962,3449191),(963,3481959),(966,963850593599782998),(967,307042076661112988414421516332),(968,13577299091390624178253),(969,68726725247017),(973,3481969),(974,127008962707640),(976,1044962122311188615),(977,138548599619708),(978,810728206269186100),(979,1139536613564719249),(980,9298190461721243885704),(981,1148515773259628679),(982,131407076188334),(984,9371909852130196578344),(985,15369699497),(990,53332622835760),(991,38387453524886736060530736),(997,70126147164368727669645445),(1010,115465033918161135642271766),(1020,563017030878797874),(1023,1612358492500041798),(1025,123709488013447),(1027,1148557007965823138),(1028,68726255165481),(1029,69823915709467819154718886),(1030,176480005619765),(1031,8389361709),(1032,1135033015347019972),(1033,8080646798916378140820),(1035,972895730300788883),(1037,123314344747336099095494722),(1039,13134545706772720951337),(1040,69823878770936528099729612),(1041,1153060607123431581),(1042,18790817809),(1043,120960574963908),(1044,562996686222655517),(1045,3689691127350883926025),(1047,626467786025566774630070681732),(1048,1589824000480419869),(1051,193520556744781),(1058,107598235323386772274356229),(1062,15503532182),(1069,127008694296791),(1073,1148541615004549255),(1075,197370861035621),(1077,1153061709319733421),(1079,9445872513899271258316),(1081,17114603735),(1082,210015244632123),(1083,69217792390001096586739844),(1084,13208364209916567248966),(1086,9408668237791386419350),(1088,1035926878865449012),(1094,1031443076219535558),(1101,137454121533523),(1107,1657384043480219689),(1112,1711436585126060123),(1116,123323420671528301392281666),(1120,1842020080779714564),(1122,2150175605558518084890695901233196),(1124,12618036870511105556559),(1125,194072191664181),(1126,2892057),(1127,104465954152598),(1128,32039670540121858879045636),(1129,1720444885033271358),(1130,1540282755446382614),(1131,1720444885033271343),(1132,13208337187768711651407),(1134,495453140125728785),(1135,3023205),(1136,9445746396616023343249),(1137,9408812373322977894598),(1138,3383639),(1139,3416445),(1140,563009333559525456),(1141,4612235516962065334364),(1142,4612235513113774637133),(1143,222122824687722),(1144,131401304367238),(1145,107604728590813167058591749),(1146,1720444884832018494),(1147,1153061708313116883),(1148,1265559329550417942),(1149,1013432525396541492),(1150,51682885410838),(1151,17181745377),(1152,9445881521098660233422),(1154,186923151450197),(1155,3383679),(1156,3137917),(1157,6936791011218812985484),(1158,123709488226454),(1159,8191286718314249896081),(1160,572025878663102551),(1161,37783433363966486458892368),(1162,20670210101),(1163,140204713017564),(1164,5192888661883874720889247201091775),(1165,13208364209916567396422),(1166,119309091897396),(1167,17181638825),(1168,1030089729150913121985339998212),(1169,8301967182756507205777),(1170,981902929958592674),(1171,17181769909),(1172,463924093772226582),(1173,563003285440184342),(1174,4686022494356415168604),(1175,127008962683044),(1176,140204712984792),(1177,3121461),(1178,1044962121573073092),(1179,140200081932438),(1180,140200082030742),(1181,3416405),(1182,12618144956902162350131),(1183,1044962122311188649),(1184,3514721),(1185,2892097),(1187,3726521555206640369705),(1188,1040450275608510614),(1189,3449173),(1190,123709488251030),(1191,950360688592978068),(1193,8302021240249244057760),(1194,122060287959175),(1195,140202229817479),(1196,16980435169),(1197,3137857),(1198,1004424226965717044),(1199,4612235518061979672614),(1200,101167217688724),(1201,68725181407261),(1202,990910679573176468),(1203,9445741873217737097312),(1204,945882303675396962261567692846),(1205,32040223973969267557703684),(1206,3023207),(1207,4058752123909970722857),(1208,959375034605666356),(1209,226505905651792),(1210,262470492037476332793191841836),(1211,846777897163399315),(1212,959370087072440467),(1213,1720444885033345118),(1214,8302034751047588905117),(1216,139654017458350),(1217,1441321224341078069),(1218,3121509),(1219,103366442524820),(1220,105015844151461),(1221,3416373),(1222,22884556836),(1223,32040297760945562395926534),(1224,3136315825087020679204),(1225,7342632901535245418628),(1226,31435797993682746101760036),(1227,436899747094724676),(1228,118761685926023),(1229,37782953658532082238308398),(1230,1071984270166769833),(1231,17181761705),(1233,140200551743650),(1234,25703202864),(1235,4649056922773817270316),(1236,3514709),(1237,140204712984760),(1238,1013431426018943123),(1240,860289795288826018),(1241,9371990951566763212966),(1242,17181769897),(1243,3383655),(1244,1720444883154198590),(1245,8191327264456402321558),(1246,9335052421375286984858),(1247,8301953676907440742550),(1248,229253879201845),(1249,38388006954236044078727216),(1250,1040432680804884615),(1251,572025879065509936),(1252,1279091020159754252),(1253,15532901661179784798246),(1254,262474421489161483201370275844),(1255,4612235510911798231069),(1256,3557105700),(1257,6778429481),(1258,886468435123296013549608493126),(1259,1017935026519163058),(1260,563017029805334613),(1261,972894631258988692),(1262,2621481),(1263,53198639728292136364343429),(1264,137454121820307),(1265,208922041360506),(1266,13577366648683569217577),(1267,128105185067060),(1268,69827377725502),(1269,53332421566549),(1270,3837161484502868197384),(1271,33249260523574189116170278),(1272,175942530408493),(1273,2629929),(1274,1747442840008957956),(1276,21104030009140724628202379155176013868),(1277,262470492037476332793191866412),(1278,15571026101),(1279,572025879065829446),(1281,8191187626477661372558),(1282,436900847076155474),(1284,3449175),(1285,3137879),(1286,127005942497415),(1287,1153061709319880926),(1288,8560262142083107954821),(1289,2150190453584585897409895756611588),(1290,9298203974172413624516),(1291,76171071437359852419358856),(1292,1139514621721690274),(1293,3449129),(1294,1153045214430691535),(1295,124828379849043921597087831),(1296,76170886956420413016080517),(1298,114861087508179586827198500),(1299,101167217803412),(1300,3557064712),(1301,139102919516317),(1302,1139538264443338957),(1303,1531292598621872157),(1304,1720444884832018526),(1305,4685909894469455069254),(1306,140203303641303),(1307,9445746397715736690845),(1308,15503892664),(1309,1616862092127354942),(1310,137454121795771),(1311,563017030140936284),(1312,1040454671573712980),(1313,9335092955968606830679),(1314,17181761749),(1315,631425590922500337518872019068),(1316,1031448024491663508),(1317,226505905651804),(1319,3579091739247999860806),(1320,4686035998007800537158),(1321,127008962560166),(1322,563017030140674077),(1323,4161183794),(1324,1031444175731146949),(1325,846777897163571333),(1326,53332622934064),(1327,140753059373269),(1328,17181769941),(1329,9408979014756534567118),(1330,1148555905367113890),(1331,12617949317),(1332,68727664902206),(1333,68727664902192),(1334,1013430327178879174),(1335,188022327394323),(1336,208915598884909),(1337,120411020517526),(1338,4612163455519736479785),(1339,53332622516241),(1340,1711436586065633372),(1341,188022797295683),(1342,15385147574503101579341),(1343,1711554783766872149),(1344,68725651447861),(1345,118761685827731),(1346,1139532766214004893),(1348,981902380739747989),(1349,1540300898059345987),(1351,126035128849273411945013284),(1352,103366442524836),(1353,8449437547608159789189),(1354,12148048020),(1355,3407913),(1356,6641584539998488272936),(1357,68725986992181),(1358,1783483730447679532),(1359,572025877857714205),(1360,4612235516961729716306),(1361,114861087508179586827198532),(1362,14610298737421724516418),(1363,68726725247024),(1364,14021056788618216644637),(1365,1819524075560099884),(1367,486445940870971409),(1368,15369699512),(1369,1819630179841818665),(1370,75566055071188231870718099),(1371,1148538865957093533),(1373,2531336),(1374,2621457),(1375,12545173125541533229092),(1377,15369773240),(1378,828761849185280148),(1379,1720550988039798831),(1380,12617949348),(1381,9224227824150620029085),(1382,12752167062),(1383,9335097462319832473764),(1384,1445715960773869616),(1385,102767254987942251570307154),(1387,50583239688214),(1388,945894393560854487196821405758),(1389,229254349103186),(1391,1540300897656692758),(1392,140203236450517),(1394,2535563671855448907461402672087084),(1395,14942159966420623998980),(1396,1135032458745290793),(1397,11275468849),(1398,31435797993673398306619428),(1399,14646949005897947717636),(1400,42540407589477549259031706479166587036),(1401,990912329042010308),(1402,139654017376430),(1403,140204511707358),(1404,1139531116745236676),(1405,23958298660),(1406,9445746397716005167311),(1407,33249445004553216240173104),(1408,17114243222),(1409,810733704968315012),(1410,13208364209916567142451),(1411,50583239802902),(1412,2097321),(1413,3449113),(1414,2629913),(1415,15503909048),(1416,15503990968),(1417,69521019982594984262156422),(1418,4612235513112969232461),(1419,9445746397716005167309),(1421,9445746394417000456352),(1422,193520556679197),(1423,3579091739247999860758),(1425,9445746394417134698656),(1426,77379554476576516559077533),(1427,101167015649303),(1428,127005942497455),(1429,8117504253864033755205),(1430,1035944471051493460),(1431,1022420481855627428),(1432,125908578402473),(1433,1139528367697461300),(1434,633901773896604304574244364498),(1435,62870636630565721706995752),(1436,1135011021691650204),(1437,15089828501748629823497),(1438,13208337187768913027151),(1439,210023767433310),(1440,101167217893526),(1441,572017632124321840),(1443,123625283020393905364451332),(1444,13208364209916567396390),(1445,9408852906269715611798),(1446,1657384043480211527),(1447,3984965147614998274096),(1448,13577375654783514107952),(1449,101167016493119),(1450,7047484998006233907348),(1451,208915733127260),(1452,1071978770998018193),(1454,69827176415294),(1455,572025877991956509),(1456,1153061709319626942),(1458,116558702747783),(1459,21475205161),(1460,314470019275912684102266372134),(1461,981899629007347752),(1462,123323420585954960468361245),(1463,1769641),(1465,1720444883556851799),(1466,393224),(1468,1044958823038181538),(1469,10921224649951651635236),(1470,76472122102460217629556876),(1471,15053020599039849799746),(1472,9298113831801591341097),(1473,1130522268155822230),(1474,3547177),(1475,202317321011248),(1476,1026940575633997924),(1477,3023129),(1478,968371786755506323),(1479,118209647976595),(1480,1139538264443216077),(1481,1585336894333083733),(1483,262470492369526738817313333252),(1484,65894242622850079749456006),(1487,886463599641382996314285588558),(1488,122060287959250),(1489,17114521813),(1490,7969930302377627287687),(1491,8117540287063797440669),(1492,1153045214095073440),(1493,1148557008368713906),(1494,1148536666665402575),(1495,1139529467276443853),(1496,8117540287063797440645),(1497,1612358492567167043),(1498,8302034753247350333585),(1499,62870636594536924620849285),(1501,140202431127709),(1502,193520556802125),(1503,1044961021927252132),(1504,968383331761438748),(1505,1585335794821406800),(1507,208915733127269),(1508,208915598762076),(1509,1585326998728441905),(1510,972895730905170070),(1511,208915598639163),(1512,1843369),(1513,102769025321361849212117070),(1515,122060220833942),(1516,1044953874766004359),(1519,940932357460450251106844975108),(1520,18790817797),(1521,229256563998828),(1523,1135029716073300092),(1524,13134568226422474448964),(1526,4612172463818771496996),(1527,1022439175701061830),(1528,20670341173),(1529,130857387729111),(1530,14094897809210108289103),(1531,21475876923),(1532,108312969494662),(1533,140204713033950),(1534,1711543788650594349),(1535,10920940921525859852293),(1536,574473397422916649530787659940),(1537,108210224545311856748044326),(1538,1076464776895651990),(1539,468400752277356552),(1540,169328347815977),(1541,118210252128422),(1542,972895727079120967),(1547,1445725307562344510),(1548,31435797935134300738838564),(1549,77077212323189069018562710),(1550,8486515706431924699238),(1551,1589840494832894014),(1552,1237040),(1553,29058473989),(1554,1139540462862303419),(1555,7261652348774667755357265938145318),(1556,1026924081281597608),(1557,572025878663118940),(1558,122408425186410819356295234),(1560,3547198),(1561,1004420928631717972),(1562,120960709206164),(1564,140202162454706),(1565,194069977014277),(1566,13577366645385034596400),(1567,968382232652865668),(1568,1585335794821480533),(1569,1585335794821480477),(1570,119697677108564914904727598),(1571,53332622835720),(1572,1044953874564259973),(1573,465527215438950560121555613528082893783062),(1574,3121200),(1575,118761685926095),(1576,8560262142083242008711),(1577,1044953874766020741),(1579,27649359920),(1580,1148557008301646014),(1581,139102651064525),(1582,9445881522747927675086),(1583,17181638837),(1584,972890232742617221),(1585,15237582619218283315238),(1586,1720444885033402462),(1587,1148538315999994054),(1588,64382089111547529435299997),(1589,8412683654553561759844),(1590,140202833797304),(1591,130857387729094),(1592,972894631259168916),(1593,102769025321356900939972684),(1596,38388006945228844958466096),(1597,572025879065509929),(1598,17114808545),(1599,127008090284179),(1600,1130525566757953671),(1601,14021128846213060010052),(1602,7342560826347343609896),(1603,1720444883556876350),(1604,4058752123909836505136),(1605,118761685311583),(1606,122106193749526508307087404),(1607,94569342714006),(1608,9335178527112722612397),(1609,129757876101316),(1610,92369111253032),(1611,972895731307823254),(1612,6678478045741919027240),(1613,4686022490508124471376),(1615,7859128219301800099880),(1616,127008962560135),(1617,127004935749768),(1618,8486358059002610696360),(1619,130857387728993),(1620,140752992379064),(1621,127558852591779),(1622,69827377741886),(1623,15571017912),(1624,15369691320),(1625,1031445275444158674),(1626,1031448024491663570),(1628,1603340847884836900),(1629,1126026915805282482),(1630,990910679573217413),(1631,3547158),(1632,7969952820925654245509),(1634,990910679572783237),(1635,8302034753247350751377),(1637,1031443076219551892),(1638,70126147096801536703266948),(1639,1720444884026613847),(1640,8560329700476840345736),(1641,1148557008636985518),(1642,4686036001307275018281),(1643,13134550210372281212969),(1645,972895731106570390),(1646,27649286194),(1648,140204712902846),(1649,17181761752),(1650,972894631594926228),(1651,140203303641304),(1652,17181745368),(1653,2924865),(1654,140752992379096),(1655,57177356402696),(1657,130307430326444),(1659,122060220833927),(1660,33249445004552116728627268),(1661,71637304344289428509073540),(1664,139645426655299),(1667,15101255815),(1670,990910679572709523),(1671,127008962322565),(1672,563017030140936221),(1675,9408852908469007302810),(1676,8302034753247350751389),(1678,127008090030249),(1679,17181630648),(1680,1657385142991847465),(1681,4685968444013859700798),(1682,108207346826211459544408102),(1685,999919528296767638),(1686,8560329682881567031432),(1687,140199679279254),(1688,140204712853688),(1690,572025878663061589),(1692,314468808837257363755238744070),(1693,193520556802065),(1694,8523224517305122979973),(1695,2576128491667288936085707345477676),(1696,981901280825409620),(1697,139654017433777),(1699,140753059455189),(1701,71335183677961894102401192),(1702,127008962560169),(1703,4686036005155297280085),(1705,123709689569415),(1706,9445881522748464136354),(1707,77380587633858430155210914),(1708,103672178109383346920153182),(1709,25568985136),(1711,139272),(1712,1720497661725851751),(1713,51682885672982),(1715,14093884498193632993367),(1716,17114603704),(1717,1531292599292977237),(1718,20670013493),(1719,16980385976),(1720,1044961022799421573),(1722,17114833121),(1723,8744801644812892143752),(1725,15571026089),(1726,9445872513898734256301),(1727,193520556818509),(1728,12876304794493026664514),(1730,981897982156111924),(1732,139103322169528),(1734,14093884489946423287870),(1735,1008926177124515936),(1738,122060287959187),(1739,1387164214124494889),(1740,8154433770812364849288),(1741,7969952822025636069509),(1742,8560118009301034123397),(1745,8707908163811694452869),(1746,14020912744354546688092),(1747,103915929854108),(1749,119687567288493311217205314),(1750,855778498543108246),(1751,9408965508355497230498),(1752,8744770122914773704864),(1753,8117540287063663362181),(1754,14093884498192760496190),(1756,1720444885033345086),(1758,4686036001307274756144),(1760,153937466695687),(1761,1657381843852976176),(1765,1012738319093439253098075930628),(1766,2150190453584401461496005454520324),(1767,122060287959238),(1769,1711436585126027349),(1770,115465033918169381509677135),(1772,6936831700869695224794506349174788),(1773,3689691126247949647876),(1774,30226355566146061204504580),(1776,1873550777609060432),(1779,9371986446864805601430),(1780,6789212564924643917876),(1781,169331569106985),(1782,25502392427),(1786,169331569106989),(1788,9408965503957450621078),(1789,1720444882952634415),(1792,262473514278206863475046973444),(1793,119688268305299409180672066),(1794,487302628465918862920328353238210247467012),(1797,105006917615652),(1798,104465954054279),(1799,13577299091390355341329),(1800,1135026966690889852),(1801,1135030815786934396),(1803,1035947774888738918),(1806,13208620918393929523301),(1807,7139670654000441053934441030262788),(1809,1914090322020597808),(1810,981897982156013608),(1816,140200082030615),(1821,125906699329705),(1825,1932095923027591238),(1826,21475344431),(1827,9371648620262064889941),(1828,140754603188431),(1829,13577272069241694453807),(1830,1819524075560017970),(1833,1040435979876712617),(1835,123155436830816),(1836,1720444884831682607),(1839,77380661434362018496241826),(1843,247614305129968497151883739159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba647585ff1409 0x241c37dc6fb173d 0x4146c24727936e 0x10dc23286168f33) (w 0x36123e9c0b3016e 0x1c9434448db87ca 0x238e47b88e28e4b 0x213a481c3a111b5)) (q (w 0x11bc481849d13b2 0x1eea481c00b0c52 0x34ac06e8647197e 0x236c005862908de) (w 0xe844ae890310a2 0x8f43e745138a26 0x11bc47f83f110aa 0x118434282e70016))) (q (q (w 0x14544ae851310be 0x214c1d088db10a6 0xf141e088e2847b 0x144e1a3890088c3) (w 0x10d228ac0ef1a55 0x69246dc4430802 0x241448e48e38416 0x11bc28587691276)) (q (w 0x25d2481c23d07aa 0x277441949459192 0x1dcc390890316de 0x8f41ea846f0a16) (w 0x34ec4a18abc9207 0xca430888109287 0x12f24a8c44f1996 0xe841c183c111b6)))) (q (q (q (w 0x3614224851492ff 0x13fc481885112fe 0x25740058641047a 0x241c56c423d8742) (w 0xd9a481c5c1136e 0x110462d8329124a 0x39e073802492bb 0x10f24bfcd0f0049)) (q (w 0x2a153c615054e 0x249421d443d8c82 0x10d419b85529343 0x15a21fac3f50c06) (w 0xd1c293857b0472 0x23ba2ecc5d90bbe 0x59428449af985a 0x27662728a6282cb))) (q (q (w 0xa2a4fbc4f910bd 0xd6c5ac428b9726 0x3560a680d49403 0x17ca503c071176d) (w 0x219c48d496d92da 0x161442b888110aa 0x297c2b6800b148a 0x20ca511c8db066e)) (q (w 0x161429f8855036e 0x131c4f3856d0016 0x1a4a0dbca5f1446 0x2c32081b701d2) (w 0x15bc48d453f8cc6 0x1ecc42a49e790ce 0x564165833713ce 0x19040db86930802))))) (q (q (q (q (w 0x215c44086630016 0x13741a2453f8a7e 0x190433186930a7e 0xc4a0dbc1b70016) (w 0x236c67b8bd70166 0x14fe2548d84868b 0x11b2009c01b0025 0x1e6205ac41f016a)) (q (w 0x1e660a48145011a 0x24020dbc441036d 0x6dc4fb49e78c72 0x355c11d8a0e836f) (w 0x30d24fbc6330d0a 0x10042218cbd068a 0x6dc402846f141f 0x14fe24e853e836f))) (q (q (w 0x288e3bb88e71545 0x1c0a526c23b0bbd 0x191c26a8aab0736 0x333c632866d0c8a) (w 0x1c1435989070f76 0x1443af4a5f8c52 0x2752531c0b30066 0x133c33349d58766)) (q (w 0xb0410689b08ccf 0x19d2543c1d51363 0x84c1d74a8d87da 0xcdc2ac8c0a8427) (w 0x3bc21b843b0c2a 0x54c25688e08ab3 0x104c1ca8dda91c3 0x180c5764aa3882a)))) (q (q (q (w 0x1252556c4150c0e 0x1e8224ac49b06ea 0x102c4eb449b8696 0x268c526856693af) (w 0x9b41668293053e 0xa4c15186a89573 0x8ec15946a984da 0x2ae22f5c1af0bd6)) (q (w 0x15a415983cb0582 0x7b4010826d0a4e 0x2e420484050c1a 0xa7c1494ab9817e) (w 0x9ba560c26d0582 0xb3446782d10512 0x101430681ed0a4e 0x159a144c0bf0812))) (q (q (w 0x2e41448ac11572 0x29944d942898a4e 0x149c13682890c2e 0xb360f681f30042) (w 0x2cc467828d04dd 0xb1416382cd0d52 0xa2430b82c90c6e 0x9be136852703da)) (q (w 0x62c2a282171591 0x8429381af03f6 0x19fc526428984de 0x2cc05c82b30c2e) (w 0x159c2b483cb04da 0xa5a144c5270512 0xa360c58545042e 0xa340fd80e50bd5)))))) (q (q (q (q (q (w 0x149c010826f0512 0x149c24d402184da 0x1d7c000878c84df 0x149c6b8802104de) (w 0xb166b883128513 0x28542a2849b17f1 0x185c206837f0b7a 0x84136852714ca)) (q (w 0x126c18842898512 0x62c1468547007a 0xb26010826d0a4e 0x9bc189838103e1) (w 0xb2414480210a4e 0xb12144c5271ae2 0x6bc2f5856900b6 0x8413685270512))) (q (q (w 0x1ab41884289802e 0xc4c0c782c58a8e 0x149c2b385650362 0xb3614480170042) (w 0xb16162818f0049 0x62c146841d0a8d 0x2bd433f89a30c2e 0x15a402d85eb0566)) (q (w 0x9b429382c50362 0xb3414480170042 0xa361a787a08513 0xa5c2a282d10b79) (w 0xc4401e8bf90662 0x63c0b142978a4e 0xb240fd82970a8e 0x9b42b48cab035e)))) (q (q (q (w 0x149c144828d0042 0x862bd8289068e 0x63e31f83830bbd 0x92144c0ef1075) (w 0x20ea14bc0c50196 0x1c22162c8390002 0x29642a142c992c6 0xb461a58024859b)) (q (w 0x31c420f84b70025 0x33ec39143118c2a 0x15e42938a59059a 0x2bd40f9863e859b) (w 0xd3e3478c5e8663 0xe0624e84a91c49 0x25d220ec2731311 0xc0432582210722))) (q (q (w 0xe465fe8bcf060e 0x18de5f08dc10e95 0x19fe62282471c95 0x1a52354c98d0829) (w 0x544491469589ce 0x1c262548b168d5b 0x14ea00ec1510039 0x113c446453b8d22)) (q (w 0x118627a84608ebf 0x306a29ec68b0a79 0xfa41c447a189f6 0x163e2c785ae8713) (w 0x24a12ec44f04b9 0x149c4054093829a 0x202e1bd88208b5f 0x11e229bc5710a6d))))) (q (q (q (q (w 0x5c085425184a2 0x4ee033813a8217 0xaaa1c8cbc90721 0x14b424d8313017a) (w 0x149c6a68de70352 0x9d44bf40bd802e 0x208659f804c88f3 0xde2446c0171345)) (q (w 0x2ce2467c8c11bda 0x1864591492383d2 0xfac22481511892 0x225400088868c33) (w 0x7cc2ee8dae92c7 0x18a453c497f83da 0x263619685469313 0x20c546457b8af6))) (q (q (w 0x12b422681f69367 0x29660638d0c949b 0x12cc2908b250711 0x307428e438982a6) (w 0x1a4422684b303c2 0x78644b80011112 0xb7c546c3e51c2d 0x1a441cf81e10a22)) (q (w 0x225c0008889089a 0x1134259869105ca 0x78644b80011112 0x1a44259814f00b1) (w 0x139c0f04059888e 0x28ac546851a873f 0x14460f084b3029e 0x144427184dd1c2d)))) (q (q (q (w 0x53c4be44e383c2 0x7821cfc4e3073e 0x57a0f0c39f088a 0x4cc68b415f872a) (w 0x11847088d2b080e 0x1a3c22384e50a32 0x183409b86848267 0x1a3c223843b06c6)) (q (w 0x1a3c289413789ca 0xd8e1bd813709ca 0x157402081e90325 0xa8406b87650d0e) (w 0x12c41d58c5f1b2a 0x384c1ab83610a32 0xdfc34788ff0e12 0x162c3068b4b18da))) (q (q (w 0x13941b18c81146a 0x28da09bc137088e 0x111c2508e1108c2 0x130a0c9c4e50d1e) (w 0xd5e2238bd70e16 0x183431c892502b1 0x1a3c63682a10d0a 0x13940c9835709ca)) (q (w 0x4cc28e4159905a 0x1394347844702b2 0x14741d0851e8267 0x1a3c2728133026e) (w 0x22fc0d04133888e 0x5665e88846826f 0x2b4a0c9cc3f0871 0x301c36681671276))))))) (q (q (q (q (q (q (w 0xadc4b0436181fa 0x365c422859886c7 0x1bac4c58777136e 0x14942b881c90dda) (w 0x22fc19b83471176 0x30644c841c990f6 0xeae4e98158873f 0x22ec2cf857316a1)) (q (w 0xa040b3892f0a96 0x1c6438e898b0f36 0x564194825313ba 0x11442c28ce7118e) (w 0x541bf840c89c7 0x16143088ccd1022 0xfdc73385608a23 0x22cc12984e3111e))) (q (q (w 0x22740ac887b0756 0xabc4db8e1c8757 0x158418380dd0e2e 0x22ec2e0825304da) (w 0x22cc311856d1622 0xd3c46382b71586 0x11441d581590016 0x3bc589894c8757)) (q (w 0x20b415b8b111006 0x1952271c159036a 0x144e19b85230b3e 0xc941b385470a96) (w 0x11440ac8e131c22 0x137428a455d8b0a 0x2fcc45d85c10aba 0x22cc2c28b790bb2)))) (q (q (q (w 0x1144416816702de 0x138c42e8133118e 0xc94508459982b2 0x384c708855d0eca) (w 0x3bc273870b1b2a 0x231c2e084510692 0x20b42c28b790266 0x384419283668abb)) (q (w 0x2de42ae8a6d1c26 0x1576228882d0b0a 0x72430c80690fc1 0x10ec4dd8e110eca) (w 0x223c385890d1b2a 0x1a5468380ef09ce 0x13f44f785a50332 0x11442e0855d1166))) (q (q (w 0x138c42e8133118e 0xeac2cc815904a6 0x314c0c9836682b3 0x2de40f88e130c22) (w 0x20b42bf834710b6 0x22ea099c13308a2 0x4ce1d5813302b2 0x11b20acc2b71621)) (q (w 0x32d20c9c1050942 0x12f20e4c403093a 0xeae097814308be 0x1b2c36a87730ccd) (w 0x1d643b9860888db 0x365c42e44bd899e 0xb455186b7159a 0x363430082e7082a))))) (q (q (q (q (w 0x1abc3ab87c717ea 0xecc1db83d90e86 0xfdc43d85090cce 0xf6625e86b3099e) (w 0x213442e8d97108d 0x180420a882b159a 0x22ec691866b05ce 0x1abc46483b30776)) (q (w 0x1d9c49d88e5120e 0x12f435983d90ed2 0x77a1d9c4cf07ee 0x2f846ee43bb830e) (w 0x2c2c20a80f71b82 0xfdc38c871b1276 0xfdc502847d13ba 0x14042fb43d98a56))) (q (q (w 0x302420988370f1e 0x262c49d879b0ee6 0x94c36686d10daa 0x24ec3b48836897b) (w 0x2304551837909c7 0x3dc6e08be101be 0x27ac1ec84cd097a 0x21ec45f802110ba)) (q (w 0x16fc295884707ee 0xf6609988a9194e 0x22ea25ec84715d2 0x12f642384bd0ae6) (w 0x1d445f089cd0d5d 0x11f407086e50d9a 0x28144f58d630bca 0x22fc42e84cf07ee)))) (q (q (q (w 0x157609988a910f6 0x16664608c230e99 0x179423683b301f9 0x133c6b180e101ba) (w 0x1d621d9c1331152 0xde402688c11846 0x27ac6b1847d0766 0xfdc43d88bf140a)) (q (w 0x13609988a9099e 0x1c9208bc325022d 0x22ca1d9c639020a 0x161442385d993a6) (w 0x1f840a689de8c13 0x299c030806905c6 0x8b411b819901f6 0x3743d181e903e6))) (q (q (w 0xbe449c8ca50556 0x9b415b88c7108e 0x94c25e854d0016 0x22ea11bc609108e) (w 0x323211bc2370afe 0xf741eb8b930e06 0x17d445985a50d62 0x287c3b387950b0a)) (q (w 0xadc2bf88bb0b82 0x12f443d88bf0016 0x22a4267884704a6 0x8de3048133046e) (w 0x249c423852b0ab9 0x4cc11b86630d26 0x249c42e88470bb2 0x8dc09986630d26)))))) (q (q (q (q (q (w 0x157402688468abb 0x94c6108938809b 0x211c136804d118e 0x3ea026c00b056e) (w 0x3ee0ce80e100c6 0x1dcc20a88c91c3d 0x1b2c36a893b11ca 0x33bc07e816d0d9a)) (q (w 0x2e5a2aec9eb07ee 0x3dc4648609906e 0x24ec36a88e50ed2 0x18661fb874d0e86) (w 0x11f406f892912d5 0x186420a84131546 0x274c07d855d00ce 0x21ec45f88bb13d6))) (q (q (w 0x4cc45484bd07ee 0x3ee423804d04a6 0xf64359869b1165 0x25bc28485cb0ee6) (w 0x21ec45f84cd07ae 0x4cc45480fb097a 0xf664238063009a 0x25ac1bc85db0d4d)) (q (w 0x11f41cb8b4e8abb 0x3da2aec9eb0aba 0x24ec36a87690c12 0xf642ae84150e9a) (w 0x21ec45f806300ce 0x211c12984bd07ee 0x13409988a913d6 0x22cc293836087b3)))) (q (q (q (w 0xfdc1ec8cef02de 0x13411b8253097a 0x4dc026c0fb108e 0x17142fb40fb8ada) (w 0x25d43c78577048e 0x36ac4f8872d1ada 0x14044c5879b0e3e 0x1b3436886d308fa)) (q (w 0x21ec45f80f7160e 0x27ac02681b507ee 0x4de09988a9099a 0xbec13a80370ec9) (w 0x383409b80dd055a 0x1a4c15c80fb05f2 0x4cc02688b31612 0x8de06e8a46826f))) (q (q (w 0xae434981371ac6 0x3ec02681331612 0x13445f81a11166 0x99417c8e52826f) (w 0x1054463852f04fe 0x1b2c4c5893b067e 0x213406e80f70d9a 0x6842b788bb0572)) (q (w 0x22a41fb88bf026e 0x3ee07d804d0266 0x2c15d81a903b9 0x13407d80850ada) (w 0xbc46964137917e 0x2142b68137056a 0xaec06c8693117e 0x4cc07d804d0016))))) (q (q (q (q (w 0xad433d899c826f 0x34742b6813706be 0x22fc04280d90d26 0x13407d800b0576) (w 0xdec50b40d98266 0x1e8c263858912fe 0x120411b82fb163e 0x26c410682e30ff6)) (q (w 0x1ea43058b2f059e 0x22a41fb882d0d26 0x77c0ed822d0266 0x15bc45981850576) (w 0x15b400580d91176 0x22fc02680fb010a 0x15b4493800a826f 0x22fc02680fb010a))) (q (q (w 0x1fec24089428343 0x1dc43b82970fc2 0x68409b807500de 0x36445d856f1166) (w 0x4cc45488bf010a 0x13407d800b0576 0x3666d58b6c809b 0x168414a816717d9)) (q (w 0x104c2cc892a81f7 0x132426683f706f2 0xe5c1c688e8826f 0x1341fb84e30822) (w 0x68642788511666 0x8de427890510a1 0x24ec3b481371881 0x2ccc02681a1046e)))) (q (q (q (w 0x21444258859109e 0x3dc59d80fc826f 0xde45bf82848343 0x8de45c84cd0992) (w 0x29c41c28aab1cb1 0x1c5c38c890711ce 0x123c314870311de 0x2efc65a426588f6)) (q (w 0x239c3c088550b0a 0x20cc14789dd0e32 0x2174314844b16de 0x33142624285887a) (w 0x1f3a147c44b095a 0x215c39086f1157a 0x21745e3813d0f76 0x1e941478855087a))) (q (q (w 0x1fa425685cd198a 0x217c5b7883304a6 0x34a147c44b19ce 0x25441e6803b08c6) (w 0x2154194854b0ebe 0x145c3c9859f0b42 0x8f429f84a90a1a 0xa3c086828508de)) (q (w 0x21746a38ce710be 0x112c5b78833087a 0x16b469f8c648077 0xba44738a7d120e) (w 0x270c3cb879505d6 0xfdc314857513ca 0xba46ad862c850b 0x15fc5bd8566851f)))))))) (q (q (q (q (q (q (q (w 0x14d44f285230b7e 0x1bcc3bc879b10ae 0x1eec3da87b7027a 0x16842ba8a7102d6) (w 0x1bdc4fa42b58c52 0x215c2bf803a85c7 0x1a4c52242f1909e 0x213c42b82f10c82)) (q (w 0x237c29942f18016 0x209c2df831913ca 0x6c430885230ad6 0x29643d2834b0936) (w 0x15d42278cc50afe 0x1fa4237884f0b42 0xcfe129800b090e 0xcfc429868f1489))) (q (q (w 0xbc6427885705e2 0x1e4a19fc34b18a1 0xbc600585a105e2 0x214412289f90509) (w 0x146c42f80e9098e 0x15d4425885902b6 0x11bc129800b0b42 0x239c641424588a2)) (q (w 0xd862ba87770016 0x4da1c2c57f1269 0x1d4a1cbc40f08fe 0xf661ed83791182) (w 0xad414782451311 0x26b40ad885f0c52 0xf643e780730f4a 0xdc41a58061029e)))) (q (q (q (w 0x214c228880b06ce 0xc741c28851072e 0x212c42c83610632 0x15fc20782530a56) (w 0x98c2d08dd307aa 0x15d43bb800b11ce 0x93417e885e848b 0x1cfc0a783e302b6)) (q (w 0x122442987030dee 0x2164237847f08ee 0x27941db87191096 0x72c3f482450f2e) (w 0x2c42b82f10b42 0xfdc3a3424d84a6 0x3a44c488510f6a 0x215c178800b10be))) (q (q (w 0x215c2bf845119ce 0xd1c2638bee84c7 0x4dc62081cd0892 0x16fc126826310a6) (w 0x9143b4879713ca 0x2c2d081cb0fd2 0xbc42bf840f04a6 0x2e143cf413790ae)) (q (w 0x94c09b85fb048b 0x4de00585a10aea 0x2c425885914e9 0x25d43948bde849b) (w 0x98e316838d0dfa 0xbc6183871911ce 0xbf62e2819b0aa9 0x216417886990bf5))))) (q (q (q (q (w 0x94c00585a11096 0x149442882fd167a 0x2772178c575026e 0x5ac29a834b99d6) (w 0x934429887305e2 0x1494129817110be 0x15d400585a1026e 0xee40af8702849b)) (q (w 0x33543b78aab1162 0xad43ff88811b7a 0x168442588590c52 0x94c00581370a9a) (w 0x1714131415f849a 0x229c4f2816b0b86 0x1ddc47387951972 0x16842ba8783136e))) (q (q (w 0x94c0b8815f04a6 0x4dc2ba85a10a4a 0x57e42c884b0016 0x15d40af834b17d1) (w 0x4de00581370b42 0x114448e839710a5 0x6dc427415f8892 0x4dc42a417188fe)) (q (w 0xea126c585036f 0x271c42a88570af2 0x2dbc419813704a6 0x1b8a131c44d0016) (w 0x247c15ac833026e 0x98c42f82f18d1e 0x2a7c3f44263889a 0x271c42b434b8016)))) (q (q (q (w 0xbc442f800b04a6 0x131c6d8436188a2 0x7a42168d4b0b7a 0x149c52985af066e) (w 0xc9447d8798870b 0x1a40b387cf0e46 0xa8c14f81c7038a 0x282450d83850332)) (q (w 0x11440da800b0c82 0x7160a78ac30b0a 0xd820e3c71b05fd 0xd2c09b8855038a) (w 0xbc442f81c707ee 0x98c427825308a2 0x26fc4788c6e838b 0x11444be81490f32))) (q (q (w 0xcdc0f84361829e 0xd8426384eb085a 0x126c151829f076f 0x15cc42b8527070a) (w 0x53c0e38a09038a 0x2b0c178885f0696 0x94c42a84510b0a 0x2c32081b5026e)) (q (w 0x716131884f07ee 0x7160e28bd11065 0x2f44419815f0015 0x17d45f1879682bf) (w 0x18a426a84d31336 0xce45728ada838f 0x28c42c685a90f82 0x213c1fb81c718f2)))))) (q (q (q (q (q (w 0xba444085850076 0x212c42c862905d6 0x215412981c50016 0x20cc42b8573026e) (w 0x1a3c47f41c797a2 0x21540e3885f04c7 0x71e5e88833026e 0x143c28683250425)) (q (w 0x190c1b089bf0b3e 0x31bc2b38ae50546 0x212c42c85bf0b8e 0x21542bc85270936) (w 0x18a45388833026e 0x2b940f542138016 0x84c6678c6509aa 0x21643da87c314e2))) (q (q (w 0xbac3148ced1096 0x213c1fb834b05d2 0x1e74673885f0076 0x15e4173800b02be) (w 0x20cc09b8855038e 0xeda0f5c1c517a2 0x7ac50483850546 0x213c1fb834b029e)) (q (w 0xb9c320803b0936 0x217c3ce85270016 0x21540e3857919ce 0x57c5e88833026e) (w 0x111c48f403b838a 0xb2a0afc03b10a2 0x57c15a41c589ce 0xec0e2885082bf)))) (q (q (q (w 0x7160af868f10be 0x3a40e2844716dd 0x57c347803b10a2 0x10d430881d88077) (w 0x214c0b8800a81d3 0x28fc429415f8076 0x18a4263815f0076 0x5c627c800b10be)) (q (w 0x21541968d950f49 0x2dbc4198349026e 0xcb40db41c582e2 0x20140e2843b187e) (w 0x6de0b88b6f1066 0x3a440285151249 0x2dbc419813710aa 0x2c3208171036e))) (q (q (w 0x2f0c3778254838b 0x8642a5884f02ce 0x2154005823d0746 0xec42983e1026e) (w 0xd642cf8aae838f 0x1f3c0e38371006a 0x215c2b981c51892 0xd241a38d950f4a)) (q (w 0x190409b885501d2 0x57c01d88530016 0x6dc5b781711066 0x57e5b78833049a) (w 0xf041f68af31b09 0xdc41b687cf047a 0xe5c427806100d2 0xec429800b02be))))) (q (q (q (q (w 0x9745df4171849a 0x94c5ba41b7904e 0x25c4427417182e2 0x2c1cb813702e2) (w 0x15240af803b10a6 0x92462685ac826f 0x5c64ad824282bf 0x1c5c38f89410ccd)) (q (w 0x29442a78d4e838b 0x168c00541c7899e 0x214448e803b10a6 0x23a20f5c1370892) (w 0x24aa109c3dd0b4e 0x21440f5842b07ee 0x214c09b891d0892 0x24120f5c00b0076))) (q (q (w 0x9363a8823d9276 0x383413a80370f49 0xbe415c8de905f6 0x2154126843101ba) (w 0x71c42f81eb0ade 0x162c1fb847f0c82 0x2c1cb8833010a 0x214448e803b10a6)) (q (w 0xde42c81370892 0x1e94042c17f1a79 0x21340d28e0d01ca 0x201415c82f90352) (w 0x215c1cb88330b16 0xfdc519885f006e 0x1124428891d08fe 0xec429800b026e)))) (q (q (q (w 0x217c2678d4e82ff 0x16fc4da82ab0cf6 0x6a449f899d0c26 0x215c0bf83370572) (w 0xe5c419858b006e 0x4dc224891d10a2 0x2e005803b10a6 0x75c387820f06b1)) (q (w 0x35342be81a50302 0x299451e40378352 0xe44285403b83f6 0x1d41dd4137890e) (w 0x6961c189e682ff 0x29ba018c2410061 0x223a004c009131e 0xb0c06141c78902))) (q (q (w 0x2e240fd873d0806 0x504046808b0112 0x3ac39e41eb903a 0x2e2212ec5cd049b) (w 0x7aa15acbbb09f6 0x20403f812304ba 0x4660418119029a 0x48e27084eb1711)) (q (w 0x2e220f5c0ed18d5 0x462161c4f709e2 0x466040881d05de 0x17c04ec09d07a5) (w 0x5241a682350476 0x1cf408280ed003e 0x1fc0a6869d025a 0x20c161808b0232))))))) (q (q (q (q (q (q (w 0x46c0f5814281db 0x20c0a682c301da 0x50a076c08b00fe 0x97208dc11b04ba) (w 0x15404e41eb80fe 0x17c1e080a680ab 0x8d411d822f00aa 0x41400f81eb0292)) (q (w 0x46c34e812d0e7a 0x46403f8083029a 0x97423340558116 0x17e03f814d045e) (w 0x8fa04ec4a508b9 0x29a04dc09b00a6 0x3b4045809b00be 0xf0c1e78123056a))) (q (q (w 0x53408c809d1712 0x1cf202ac0550106 0x15603f80550b9a 0x50202fc81d05dd) (w 0x40c02f809b84ba 0x20440e805503f6 0x2745c4808d00fe 0x156041814d0232)) (q (w 0x22408a814d0135 0x1fc02a80c70e7a 0x156040881d05de 0x2c58f80dd1599) (w 0x20440e82ef1536 0x22cc23f83f7098e 0x228416188950002 0x15444380830246)))) (q (q (q (w 0x9dc0938aca80ab 0x7ec39e863d020e 0x23404580891712 0x1fc0418081103a) (w 0x404126405f80aa 0x53402f81470292 0x204177805500fe 0x2a6c4594055903a)) (q (w 0x129c04dc8a100bf 0xb04163812f0326 0x1540a6881d03f6 0x26a04ec13f0116) (w 0x31400584a7135a 0x25d2053c0c7110e 0x234c33683bf1cb2 0x13546ec88d481db))) (q (q (w 0xbc4a6889513f6 0x1c844e08a0905fe 0x3b43e487c10f86 0x22bc6b6827d0c0e) (w 0x122454d88a110da 0x189c2f182811502 0x26f455a88b51166 0x2740fe80a7156e)) (q (w 0xb9c0808b8908a6 0x221c05c813f011a 0x276062800b018e 0x7ec10b8365075d) (w 0x146c4d882c10152 0x29e4d683ef025e 0x2df2054ca9b0015 0x228405488b305a6))))) (q (q (q (q (w 0x314443809d014e 0x1540a6881d018e 0x4fc045808d0202 0x241c6da8894813b) (w 0x2d5c13a87af171a 0x2a6c44340a785ce 0x40e45084b701db 0x2eec0764105935a)) (q (w 0x29c45a81051712 0x26b400588b31142 0x4ac16782d308de 0x234045809d0252) (w 0x40402a814d103a 0xe841e18b88813b 0x4ac4d8845f014a 0x2252053c81d0252))) (q (q (w 0x48c16183ab0002 0x221c0a6814300aa 0x228405488b281db 0x49407684b10976) (w 0x53402a8143014e 0xfbc09140ed910e 0x1841ea8c471142 0x4bc4d8809f014a)) (q (w 0x29c06380c501da 0x207404e8143098e 0x3940808055029a 0x26b40818b88813b) (w 0x2c046814508be 0x22c16988b3059e 0x20740a681010282 0x29e6ea8820814b)))) (q (q (q (w 0x3b61fb88e5120e 0x1d0c3228b2b0829 0x6cc2a680ed0f5e 0x11dc15982ad0572) (w 0xfbc1fb86291502 0x48c44a88b50716 0x2a6c45084e709da 0x4ac06380b7110e)) (q (w 0xb4c00588b3014a 0x504263808b059e 0x53440e80e5028a 0x274080801b00aa) (w 0x26b425d809a8037 0x31c0468b89110e 0x5140a0845f0016 0x2ec097890b0252))) (q (q (w 0x534080809d0036 0x5344d9401b80aa 0x27600d873d0137 0x2a8449d85e11bc1) (w 0x22546b3847f0826 0x27409182c31142 0x29645a8629098e 0x11fc28183d50ce9)) (q (w 0x250404e81231142 0x1540a680a50f8e 0x276263801b0e7a 0x2254052c9b30585) (w 0x53404e88b30002 0x29204ec01b0e7a 0x225400d873d029a 0x7a04ec09d07ee)))))) (q (q (q (q (q (w 0x27427d84f31366 0x6e00d873d029a 0x6a415580370a59 0x2760e78a30806f) (w 0x223a052c63b0015 0x69205dc89d009a 0x31c01240ed89de 0x13840c94103819a)) (q (w 0x41e2778d2a820b 0x39a08ac4a912c9 0x14415840e781e2 0x112c08a405380a6) (w 0x456316897481e3 0x46623f84870fd9 0xe1a08dcd7f0931 0xcbc2de41258906))) (q (q (w 0x15e429387230a8a 0xe6438f41278322 0x2b44183412993ba 0x282449e827a8257) (w 0x359c3e487c30d66 0x4be22480ba825b 0x220a09fc44918fd 0x9ba0a1cd9513c2)) (q (w 0xea464941458af2 0x149c3e58a210666 0xcb407441478af2 0x940a38883068e) (w 0x19cc33c8143028a 0x1a4c2bc8527039a 0x2c54d84ff19da 0x85401d40e98042)))) (q (q (q (w 0xcb42bd85111926 0x1ecc00b8527028e 0x13fc67686930ba6 0x3a421480210af2) (w 0x64e0d082368287 0x1c6c38f8b0b1282 0x222c41c81cf93ba 0x840058a9b10c2)) (q (w 0x941688ca083d7 0x3a40a181eb13c2 0x149c0e686730f66 0x13fc67686930af2) (w 0x27840a3802481d3 0xcb40ec41438a4e 0x2ec6ca8163068e 0x19e407481450286))) (q (q (w 0x15e429381cd0ce6 0x3a627f8ced0d26 0x18e411282cd0045 0x7a429389e1031e) (w 0x49e010812703da 0x51631c840b1975 0xec0c880bf1b59 0x324c39185b51346)) (q (w 0x174c0a28023064a 0x842bc8527044a 0x16f46a5414584ea 0xf3c1e88a02828f) (w 0x17ac1aa85df0ad2 0x73405f80c10a22 0x113c13a85790a4e 0x1a4c4cf8ca901d2))))) (q (q (q (q (w 0x51a05fc02109fe 0xcc40f681f106f6 0x8405f86170c7e 0x9d42bc8527039a) (w 0x2fe27f8693133e 0xdfc0f883551429 0x940a280bf0706 0x5c2bc85270936)) (q (w 0x2fe074844901d2 0x2a6c53586291121 0x3042e9803a8183 0x167c054883904a6) (w 0x144405d8c93031a 0x343c224832d0af6 0x5c07480bf089e 0x8400585790a4e))) (q (q (w 0x2fe2248cd08153 0x17da060c3d50255 0x94c1f088251716 0x4ae129812a81d3) (w 0x1c8436a86b31305 0x9fc0318aba82c7 0x1d3420a860711a2 0xf741eb896b02c6)) (q (w 0x158c00c84530256 0x16fc44180270686 0x64060836a8033 0x167c05f82c504a6) (w 0x15ec6498167006a 0x7342df852b065a 0x2a42bc8a2d0ba2 0x66010800b0a4e)))) (q (q (q (w 0x28e05180611451 0x132c4cb839b0f1d 0x1f5c53b83e101d2 0x59c01c820b0146) (w 0x4240fd81fd159e 0x26041d883cf07a2 0x227c07286590bbe 0x14ac162888310ca)) (q (w 0x5c32085bf0a4e 0x9d4010800b0ba2 0x9418c8145027e 0x7340108019105e) (w 0x15e424d80a9002e 0x26ac05e40198a4e 0x15e400c82b91a1e 0x842e882910152))) (q (q (w 0x1ecc36040198152 0x149c0108019089e 0x32ea00cc0a90af2 0xa345fc82750812) (w 0x1a4a01cc5790a4e 0x113c52281430ce6 0x28e2bc85270936 0x2a63488447087d)) (q (w 0x8540c88035017d 0x15e40108c930e46 0x3060f48146817b 0x7a45c1867315e9) (w 0x149c2a28d4b0072 0xe667680210af2 0x2bd2074ca731b1d 0x339c0a381f103d2))))))))) (q (q (q (q (q (q (q (q (w 0xe41d380e90d22 0x2fcc2248ced06b6 0x15e429380bd01de 0x1be201cc0190042) (w 0x2f653587190c02 0x52a074c25313ba 0xf440a1861708d2 0x328414e829f079e)) (q (w 0x2bd42d785df031e 0x51c084c1e903da 0x15e43ce85270d22 0x1a4a095cced0042) (w 0x4aa09fc8930ba2 0x4246a5412b874e 0x149c09f86910256 0x842bc879d19da))) (q (q (w 0x4ae30086448213 0x1ee42a2827d0b3e 0x1d344d481670d66 0x50e1fb84150d52) (w 0x224c0a180a31109 0x424498868f1152 0x8400585790a4e 0x1a4406040a399da)) (q (w 0xc4c0a2813f15ea 0x294c02d8325065a 0x8429380a30546 0x1e746768579002e) (w 0x149c6bb8a148147 0x8540c880350af2 0x30639180211926 0x4262e886911125)))) (q (q (q (w 0x30c28d814f01ad 0x275c65d846b08ca 0xd4c18980230816 0xca4192832d0686) (w 0xa7409f80170a4e 0x15942af81b10546 0x30418c80a30ace 0x149c676879d0212)) (q (w 0x3a2051c0210af2 0x20f41aa8c930b3e 0x8400580a308a2 0x30629385790aca) (w 0x29aa061c1331151 0x2bd40f48d4b0b3e 0x20f412985790a4e 0x3a606188ab0c52))) (q (q (w 0x63c442841b0c2d 0x51c18c81ed0286 0x6bc14e837b142a 0x259c074856903e2) (w 0x153406084510d26 0x28c2bc85270a56 0x306010800b0186 0xcbc51081270049)) (q (w 0x149c18c8143110a 0x30c010800b0af2 0x3a41be872281d3 0x842bc85271942) (w 0x54227840c81d3 0x8540c8837f0076 0x149c6498723142a 0x15e42e980170042))))) (q (q (q (q (w 0x157c05180e906aa 0x11442bc85270182 0x5600c80390146 0x5401dc4511125) (w 0x5600c80390146 0xea060c0011125 0xe405180150ba2 0x191200ac0190042)) (q (w 0x126c23c40199266 0x5415c8017006e 0x328a00ac5270af2 0xf2c1af8d4311c6) (w 0x5c49f85670b06 0x860d482b90b02 0x6ac01bc0e5062d 0xbbc0d480850416))) (q (q (w 0xe63098e53002e 0xe46ce89c5006d 0x35ec010884d0352 0x92010c2b90b02) (w 0x18da01bccc514b2 0x23945858aa50012 0x1c6c0e28475090a 0x133c1838a5d0e2e)) (q (w 0xe61ff86368013 0xee31584c911d5 0x171c2e4815f12e9 0x94c3148285051e) (w 0x13423b84890b42 0x202400540858002 0x181c2ff87f88147 0x426095827c81d3)))) (q (q (q (w 0x2f1c3138c7d1091 0x49e40485a10c8a 0x146c42484c7014d 0x2a04237847703ee) (w 0x2a0c18b831e814f 0x20ec1a38a3518a6 0xfc419f8b15014e 0x9f43e6860102a6)) (q (w 0x1acc4728907157a 0x49c3dd87af0e42 0x103c22880e90afe 0x29e40485a10a9a) (w 0x15fc01b83f1067d 0x1eec3908abd0f9a 0x12b45268849178e 0x20240538839089a))) (q (q (w 0x414152801e814f 0x182c3088715029e 0x11342bf80370936 0x312409140e9895a) (w 0x15fc1f8851b0036 0x6e074888702a6 0x2a02082c0691abd 0x4143ed801b08de)) (q (w 0x20fc22880e9110e 0x6e0108015014e 0x6e00d81590015 0xdc41a183231c49) (w 0x384079806106de 0xfc434d883b12a6 0x1a540a886d50d66 0x29ac3dd8aeb048e)))))) (q (q (q (q (q (w 0x339c4248629178e 0x20d441f85a10afe 0x2252053c44d1086 0x171c63284d50d2a) (w 0x9f46d2826704ca 0x1c64483898b11ce 0x22d412983070e2e 0x21b4457857f19ce)) (q (w 0x3a6226800b1012 0x3a4091c8090fe5 0x8400a80a70016 0x29e0ac800b0036) (w 0x221a074c2c91071 0x3a440482531052 0x3a409187e681d3 0x6c0ac800b014e))) (q (q (w 0x1fba00dc021002a 0x4ca053c7ed0002 0x9200dc01b12b2 0xb3c5338977141a) (w 0x9b415b80171652 0x49e61c869281d3 0x99c53489a714d5 0x168413e8df50c02)) (q (w 0xc1c31682328257 0x250438c87bb046e 0x4ac386898b0d66 0x291434986630257) (w 0x211c54d85a11072 0x20d441f883b0ba2 0x6c01080151086 0x21ea09fc2b70016)))) (q (q (q (w 0x21b443288090ba2 0x17442ec41438016 0x73a0a2c2b70016 0x2c0a28809115e) (w 0x22520a1c2b70286 0x540a1814593a6 0x4fe09f82b70016 0xc7a0a1c4b91869)) (q (w 0x51e2bf8449068e 0x184422480ef1291 0x11246714147828e 0x51c09f868b02a7) (w 0x4e20a3c13f002a 0x4fc0a38443002e 0x2a6c57088388273 0x2b8409f4147908e))) (q (q (w 0x58e5c0888682b3 0x1845568319017d 0x15d454b8c071276 0x58c54d88b302de) (w 0x51c0ac857f04a6 0xadc0058021002a 0x4fa05fc139027e 0x6c05f869302a6)) (q (w 0x4e658780bf8272 0x251a09fc0ab0015 0x22720a3c26705d2 0x402f41539012) (w 0x274c44a8a39110e 0x17e09c80bf002a 0x28e20acc5d11075 0x9e454c4163817e))))) (q (q (q (q (w 0x58c41c847f031b 0x9e402f8159108e 0x211a02fc1390042 0x28e416288390aa2) (w 0x56641f87b11092 0xfdc23f8e31160d 0x28e441c416384da 0x5641fc884702c6)) (q (w 0x29a0acc0171076 0x218444582d90012 0x18c460b40098002 0x1a8c555822b060a) (w 0x59c603806700c6 0x246148ac903fa 0x15d412984cf0bca 0x221c44588611122))) (q (q (w 0x15fc49386930002 0x56451c80ab0a9a 0x218453a40098016 0x132053c8871116) (w 0x121c3c9416382c6 0x58c51c80a6831f 0x29e0ac801707f2 0xfe40538a390175)) (q (w 0x56400480ab002e 0x2fc09c805f0016 0x2600d8021002a 0x16843bb88e71449) (w 0x72c07487f080bf 0x168441e8a39110a 0x290c45440a79142 0x28c5878893014e)))) (q (q (q (w 0x224a051c83d1142 0x28c4548001161e 0x6c00a80211482 0x202445040a38012) (w 0xadc4e9800a814f 0x24450883d0146 0x2600a80210036 0x6e25384bb1a81)) (q (w 0x1c345598ae71b2d 0x2a6c09f40218e3e 0xb9c0778acc8147 0x133c65640ab93d2) (w 0x3a612989e4817f 0x4e60008d6b0099 0x5662008443083d 0x920b1c2570f79))) (q (q (w 0x50e0a186cf019a 0x204a060c0c11109 0x14c402f41a98806 0x6ae47385a11446) (w 0x8a20d7c68b13ed 0x354c5cc401f803e 0xbca0d8c3eb07ca 0xfc4a741cd8436)) (q (w 0x7a01fcbb101a2 0x76625889ad0942 0x20ea00fc023003d 0x112444140238892) (w 0x307c28241eb889e 0x4be227812e83db 0x36c32e845f003d 0x7a0f8c6330d16))))))) (q (q (q (q (q (q (w 0x7a0fec4a70976 0x220a105c4a3096a 0x363a112c8931536 0x1d545e1422989e2) (w 0x20944668d3a8457 0x8d626f801e845f 0x1a3c0ad80f503b1 0x118448c423788a2)) (q (w 0x8ee27289d909ae 0x1a041bd83c515e1 0x2a11fc1a51202 0x24245e3424d8576) (w 0x87c0de425d92f6 0x2d3448d421f809e 0x374c2448ae503a6 0x15bc2d0864b0c5a))) (q (q (w 0x17ec1c781d284df 0x18a453542778bea 0x1cbc0ff8aaa84f7 0x2e7c6dc8cb90bea) (w 0x236448387790f36 0x244c3d787b50f6e 0x170443385251312 0x7fe314856f0b42)) (q (w 0x1be2142c69105bd 0x1872146c8e70cee 0x10140d8428f8d22 0xca40e48cb506e2) (w 0x1c2457e801e853b 0xa1634884ab050a 0x244c3d783dd0e4d 0x17042d0856f14f2)))) (q (q (q (w 0x1bea14fc6290a4a 0xa7c241850112da 0x15bc292897b03ea 0x7d62e085a10c52) (w 0x93c2d2817509f9 0x249427b8a00853f 0x339c42442a3803e 0x3d41c042b5907a)) (q (w 0x6ca07ac68f02b6 0x9d415682af05ea 0x33120adcc950e76 0x83c6d142bb8972) (w 0xfac26e8e248583 0x2ea422285210a3a 0x128c05a84208587 0xdfc2f340b58c6a))) (q (q (w 0x2426f81a4858f 0xb36674883e8597 0x7d60fa89091311 0x1b544db87730515) (w 0xb1a168c5c10d96 0x32cc43742d38946 0xb7e2ff892c85b3 0x2a178c4fb0779)) (q (w 0x13ec48742f394b6 0xc5e306842285eb 0xc7e2d286510a69 0x3212197c0091081) (w 0x18441b383710f96 0xcc6194841f080a 0x38942c6832502a9 0xa9415a84e10c52))))) (q (q (q (q (w 0x5562c284ff0a36 0x33946cd88170e75 0x1446cc43338802 0x325c1918333083e) (w 0x10042208bad1c4a 0x2a199c44118ce 0x2bbc547433f819e 0x32c42b6883f0cfe)) (q (w 0x210442182b713fa 0x203c54c8a9b0012 0x239c3b987211876 0x142c3b6879b0ed2) (w 0x211c41c844908fe 0x1040c4821c8687 0x20c39d832700e6 0x1065c78c99029a))) (q (q (w 0x2b402280290d6d 0x272408780f701fa 0x2aa2056c6d50dbe 0x1f9c056874d0f76) (w 0x626423847f106a 0x10210ec45b09b5 0xf843e6818912ae 0x1124424834307aa)) (q (w 0x20e4423847f1532 0x1a4c0fa82cc8083 0x210c41a80410cc6 0x10a427f80091082) (w 0x211c224883908fe 0x273c48389688083 0x192c389862b0f5e 0x17bc2f481e712ea)))) (q (q (q (w 0xc0418382bf048e 0x131c28383d7101e 0x1afc03d8027068a 0xc1c15f82470dfa) (w 0x1c1c38c8301157a 0x1b244a089c9021e 0x12dc3a7880f0fce 0x20d4191815908de)) (q (w 0x33941c588011086 0x70a0c4c4430802 0xcca0f3c30105ce 0x241c4bd88490692) (w 0xd1426381e70e2e 0x62400580d1193e 0x104221840119ca 0x2442088471002))) (q (q (w 0x37458087b08083 0x250407b8c430313 0x79c38d871f1616 0x2c0678c9f0fce) (w 0x79e22789da819f 0xb360678c430fce 0xb32193c0dd06c5 0x2c06783270eaa)) (q (w 0x17744918986859b 0x18ec18082e70d12 0x1ec41bd81e70012 0x211c06782cd098e) (w 0x2c15b80410016 0x2c2c19380f6859b 0x2c06782cd0e36 0x1d2a166c041108e)))))) (q (q (q (q (q (w 0x38406f8dab0052 0x3dc07e8c431392 0x1d3c36687690d92 0x2cda014c4870e0e) (w 0x1d2c03287cd16d6 0x5340504333906a 0xf5404b87cd0106 0x9041998dab0a12)) (q (w 0xdfc1c58843106a 0x25e03080df0086 0x181c01588c9119d 0x1c1c13e828108e6) (w 0x1c64472898b11ce 0x99c54e43438e2e 0x1dcc359827d0832 0x90411080970666))) (q (q (w 0x21041a18301060e 0xa43f3837f0012 0x10c41a88430716 0x8844a2409781be) (w 0xc04183860704ce 0x1c7c13e89f108e6 0x1b4c4c5870711ca 0x3f2199c6cd0d96)) (q (w 0x1cec19980f7012e 0x1f9c0f380cd018e 0x210442188350052 0x211c166838b0012) (w 0x310204bc0411076 0x1b5454c80f70312 0x4e449d87690e9a 0x20e40c4c83b08fe)))) (q (q (q (w 0x1064238041012e 0x25e66d84f11c49 0x2682055c47f0155 0x20040838e2509ea) (w 0x14141da821c820f 0x1b541c6893b0ee6 0x2b5c07b822b0d9a 0x20d4331810701ba)) (q (w 0x41e23f84291086 0x2c08380ab1091 0x2ae02088471536 0x3bc200809717ad) (w 0x25e05588390082 0x20e2055cacd0015 0x1eea083c189019e 0x1da409b83df015a))) (q (q (w 0x1c1c1b980ad8e32 0x1f9c24381070052 0x210c41a84531776 0x41e0c488391076) (w 0xa438383750159 0x44c0a44029890e 0x1cec04782f90296 0xa43f380cd018e)) (q (w 0x13ec1d88843106a 0x20ec0838e25019e 0x1c1a047c1891072 0x2b636683330906) (w 0x21044218835019e 0x62441c883b0012 0x80c00c89f0820f 0xce4015812c8033))))) (q (q (q (q (w 0x2aac4ba81250d46 0x120c1a183070032 0x244417482eb08e6 0x212431480cf017e) (w 0x37407080df011e 0x20e408380f701fa 0x210c41a883b0312 0x25a00cc0091082)) (q (w 0x64047c4290046 0x2f3200cc041108e 0x20045398e25124a 0x389205fc0ef012f) (w 0xccc07e40cf89ee 0x1edc1278114820f 0x1e0c3bd83070446 0x16840d58be90e32))) (q (q (w 0x20fc1d881138ade 0x6a418c83291c4a 0x210c41a844f084e 0x6400488410082) (w 0x1f9c241847308de 0x211c23f8839090e 0x56c549883e822b 0xadc13681c301f6)) (q (w 0xbe407dc0091082 0xc9c58f87b11532 0x45441d83f71532 0x4964238019011e) (w 0x254441f85a10255 0x244441c8843106a 0x20ec00c8041024a 0x1064238115011e)))) (q (q (q (w 0xadc1368b5501f5 0x454020800b1002 0x310a020c019108e 0x1f9c08a87070ed2) (w 0xa207dc8470082 0x210c41a80fb099a 0x23c02087e71076 0x2f2c3254029908e)) (q (w 0x1b3436a88e70ee6 0x2c193856101ee 0x211c00c81150052 0xa6533800a8033) (w 0x3bc53981b1086d 0x11bc28d883b1b2a 0x25ec5ab84c71a7e 0x1c5c38c890711ce))) (q (q (w 0x29ac18385a90b4e 0x18a44008843106a 0x21044e382eb05d2 0x29543008a568083) (w 0x4560de8c0281f7 0x4963a687bb14fd 0x123409286df0221 0x4ae0be800a824b)) (q (w 0x2a096c2950015 0xadc00541378526 0x56e14c800a8297 0x2a069c27901a5) (w 0x31400540cb8196 0x326064800a818b 0x2a068c0d10015 0x9b4005417d8306)))))))) (q (q (q (q (q (q (w 0x62613c82dc8307 0x2a0d4c2830015 0x61400541ab850e 0x62e0c5800a830b) (w 0x65a0c8c2790321 0x9e4170419784f2 0x80e16b800a83cf 0x2a10eca910015)) (q (w 0x2584005422b9592 0xa0e167800a84db 0x2a143ca950015 0x2b140054293924e) (w 0xa6650c800a852b 0x2a15bcb410015 0x31a400542cd965e 0x70e0e1800a859f))) (q (q (w 0x2a16bc3f90015 0xb5400542dd900e 0xb8613c8ccc85ab 0x2a193ca270015) (w 0x9e406b43339046 0xd0e13c8da681af 0x2a1a2c9770015 0x109400543479c76)) (q (w 0x89e13c82268697 0x2a1a6c53d0015 0x9e4581435398be 0xd6630d800a86ab) (w 0x2a1afc9790015 0x9e4188434f869e 0xa5e14b800a8623 0x6da009c2790025)))) (q (q (q (w 0x253c00541b784f2 0xd864fe800a84f3 0x2a01fc03f0015 0xac55f400b974e) (w 0x24444402d805a 0x14942e08b9e86c7 0x20c19283ae86cb 0x3ac072878c8107)) (q (w 0x129425b801e86db 0xdce39089ae86df 0x31644ec82a11219 0xd8c000889686eb) (w 0xdfe6ba813286fb 0x316434684450475 0xdfc32089508477 0x1c6455e438381e2))) (q (q (w 0x123c23d8112870b 0xd743bd87b70c96 0x1b401241138b42 0x23dc1e58cc106d2) (w 0x21c0cb81cc86bb 0xc5c343832b0bae 0x5c1308c7d05f2 0x13a457e84ad17a2)) (q (w 0xd4c07882cb003e 0x1f9a043c68f0896 0x20d4420883f0226 0x20344ee41139086) (w 0x11bc18c8113032f 0x108c202835c8227 0xd4c0f380870226 0x13a41f28afd095a))))) (q (q (q (q (w 0x2f44165801f0762 0xe0c2dc80090d1e 0xdfc320844b01e2 0x3c61f283f2810f) (w 0x18407987070d99 0x374075835106d2 0x177411c8c0b1a5e 0xdec1d282f90d0e)) (q (w 0x183c28c846f0986 0x3c40048641047e 0x1a3c22883530596 0xdfc043811389da) (w 0x7340a78236839b 0x95c05e8abc839b 0x9f4499826e817b 0x1e0c3b081750c02))) (q (q (w 0x1220f3c28d0f2e 0x12c37380f3008e 0x1acc6b6869b153a 0x91c0f386450f76) (w 0x5d429285a1060e 0x1e0c36687190ec2 0x692023c56f051a 0x139428f80f110b6)) (q (w 0x12e2678c628093 0x105a079c4830425 0xe20bacbe9130a 0x1c5c38d88e51616) (w 0x133c3818aa51566 0x1d2a01cc48508ea 0xba454e8dc10bca 0xc045b3824317c2)))) (q (q (q (w 0x133c01c81c508da 0x79e2ff8d108073 0x4264c588e70211 0xd9c00980330625) (w 0xa7452484050362 0x6c60e48cb50652 0x84e24f84af1249 0x1652026c0010099)) (q (w 0x4c211fc98b1276 0x27c1e3808b03fa 0x53403f8a0700e2 0x323c16d85ba80e3) (w 0x1c43c6836d0202 0x2742038c14d102a 0x227204fc83b02ce 0x16142a58653032e))) (q (q (w 0x27c441846f0652 0x6dc0f5861d1076 0x27e44185850652 0xac417382710c89) (w 0x18a44338b490332 0x7d2098c5a10b82 0x121c38341f588fe 0x9be1f38ba484c3)) (q (w 0x1a0a02dc05b00b9 0x1b4137405d9346 0x239448387e484df 0xa763c785fa84e3) (w 0xada189c57319dd 0xd7614c856101ba 0x6861bc8b0b0341 0x23944db88790859)))))) (q (q (q (w 0xda626685c30672 0x28a21bfc98b0b25 0x12621c1c06702da 0x1d5c6bf87c7199e) (w 0x9c42178b1f0ece 0xe1e49484cf0b82 0xe2e26785c104e1 0xe36319867d1cbd)) (q (w 0xe2c06e827d0155 0x1d9c17386010d66 0x14140f6892d0ee6 0x52c1a641ed8b82) (w 0x36c0c482dc869b 0xbc40f481f3096a 0x20041628ce119a6 0x331a06dc00905f2))) (q (w 0x146a0c4c7cd07aa 0x13c406741f381e2 0x7c05a8434819f 0x2ebc6278999019e) (w 0x33e22184011002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,762603103169222970812621963268),(4,231),(5,8117540287063797243956),(8,139653614125156),(9,85771907293237),(10,1892581),(11,163),(12,138549740183592),(13,9335047913376740253780),(14,123709823836305),(15,14631420108),(16,8681185779173154187396525603209220),(17,119308286607400),(18,9798992004),(20,12617556020),(22,12545173125540526235653),(24,7674566190327676313649),(27,990910679572783238),(28,314468810091793610395691065373),(29,4612172460519632625751),(31,8117540287062052216884),(32,4665511347145755704476082001805352),(35,309517050156049045878116622376),(36,9445881507353825304736),(37,124826276816636177120157734),(38,8322211925),(41,104465953792135),(42,1026907036435193956),(43,229254952820777),(44,139103322169501),(45,109414159106183),(46,9445881521099196694690),(47,1878069771070382116),(56,5131979521259658529703424005554262),(60,138001461330070),(65,71335072956955161271705745),(66,314468810239367562986642751529),(67,140202833780884),(71,1135025314872434728),(72,113260906021007),(73,8191129076933927813265),(74,9445881522747927412910),(75,7969961825923872505896),(77,112710479126663),(78,115465624213968196417077318),(79,8449572648443980709941),(80,7674566190327542120583),(81,8412278300897062854697),(82,9408969982263881269300),(83,8412724172654006149161),(84,139103322202327),(85,12751913012),(86,695760084921420339375214444597),(87,1531274456545288211),(90,5131999341297973902823682334802054),(93,138552828133500),(94,68726724927505),(95,972895730703597608),(96,1139533865390080096),(97,16912449632),(98,86321663205428),(100,117107988783156),(101,86321663090740),(103,1139528917520285736),(104,117107988668468),(105,702643465285042229),(106,8191322737215798485137),(107,116558702747701),(108,8276203673190378826876190141726749),(109,9408979005956615798824),(115,14429642884),(116,1657393389731881001),(118,1153061707776221399),(120,15101280465),(121,8389402701),(122,77077323008160407961731112),(124,3837138962656104988680),(125,563003283896442909),(129,117108525670534),(130,335889),(131,2535563674878206218893639379492872),(132,229256563884085),(133,9335083946569322700950),(137,1148541614265958525),(138,3992252636692063273505120929087900638043766790),(139,8560320687229130383496),(140,954848891298914397),(141,479138177808791629520348145696749822427164),(143,9298203974172413665476),(145,8412417927876459175964),(146,68725181227020),(147,9482761484152539119794),(148,450410545976516637),(149,95119098552372),(150,828760198978109492),(151,16913211516),(152,55616122297520934034923621),(153,16913277052),(154,7674638251220450508936),(155,846777896961998900),(156,186923486994517),(157,468429889805295621),(158,572025879065829424),(159,1026874047126208553),(161,9335025397028340605062),(162,1026938368556441641),(163,4685927890723740713001),(165,1515572),(169,9298122839000980299817),(170,20920251317617758977362896287287801469511806894120),(171,1616862093402497118),(172,120960709206212),(173,846777896022474804),(174,2941237),(175,563017030408970281),(176,17114833111),(177,53332622835729),(178,7140200500497836552014317555908674),(184,210564999929897),(186,309517654655861357337215934532),(188,10773132750418941878276),(189,69825297104949),(190,92919806599220),(191,8560320675682782093445),(193,1466420),(194,125905424130100),(196,557140121178949997939929710608),(197,125905692565556),(198,6198669009303070220328),(199,563009333559107613),(200,774711505958502453),(201,871594417076444190891255021609),(202,1026915284316102788),(203,68725651185705),(207,572014334193606723),(208,1042377552933315768459547131945),(210,1153061707776245979),(212,101716839276596),(213,103915862532148),(215,1148557008100360354),(216,4706086072595375136131617750482997),(217,1035923583082487942),(219,70126147137343280272179253),(222,32038674249289998237229062),(225,12751790132),(226,1445725305884565583),(227,9298113844446847803421),(228,125909182669013),(229,563009332753801245),(230,17114603668),(231,4612163453320042135593),(232,8707908163813103665289),(233,33551491928950896100589612),(236,123709890871453),(240,1139537164662710374),(242,1031443075212312709),(243,563003286044172317),(245,14563328084),(246,4685936918816468205655),(247,140204511453359),(248,1148557008167354556),(249,8302034753247485034656),(250,2576175536713918192893777442152514),(251,1148541614803320989),(252,139649050722388),(253,102266259734690),(254,139103053660317),(255,38388006936221095813677142),(257,139100905906228),(260,932333093527847048),(261,139103053717710),(264,14295695529),(265,9335065932723656384674),(268,125908847091925),(270,103366442385460),(271,32039153918681859261530151),(273,13209309965838315200559),(274,8265105231898758266933),(275,860291444220592181),(276,8265145765950108827744),(277,12617809972),(279,53332488298513),(280,945894393560854487196821340198),(281,224857241894961),(282,1148541615004565708),(283,140202833346717),(285,1148557008637272279),(286,229254349119573),(287,229254349103157),(289,175930383654953),(290,3022889),(293,15089914065744040411177),(294,12416524340),(296,57177356402705),(298,1333122667058069521),(302,572025879065829470),(304,1878069770600226845),(305,17114636513),(306,314474552821478168263240663069),(309,15237452008780970213426),(310,101165137297460),(311,972891332120027271),(312,15237582622516214161430),(315,61146678563865985976694842920517632044),(316,950360687451996212),(317,69827377856560),(321,851275997957562420),(322,1139534415682797781),(323,11007066164),(324,92369110876200),(325,3992312529213331984308115368627175835696799810),(326,229256563826741),(327,139103792013528),(328,876630),(329,17181769780),(330,828760199582089268),(331,86321663098932),(332,1139514621251829812),(334,500916249251174298405531002997997876674604),(335,495452590638014509),(337,65894427130823213491339409),(338,1013430876934627488),(339,999917328065257639),(346,8560262120088177213480),(347,101166815035444),(349,1139529467276009605),(352,8560320682279919001733),(353,77379554481079563276517416),(354,1139528367697362984),(355,1153060608130384091),(356,68725181423645),(357,140754602959067),(358,1022420481855488052),(359,64382089098034530724585524),(360,46691709480439557998171348210153070658),(361,1153060608130375893),(362,1031425481348718644),(363,9408979013653197242420),(364,633901773896568273578000793804),(367,4685968444013859799123),(368,70126147096801535897665589),(369,262470492258846274375257702404),(370,9445746396616225063069),(374,4649056922773817245740),(375,12819202210),(377,846777896961876020),(378,9408771827179080302737),(381,124807321944214),(382,13208337187768711372841),(385,3023169),(392,65289853495511063467188277),(393,56627600588808),(394,950348591616016516),(395,1130522268021588116),(399,111234309981779505667915821),(400,1459221259950268420),(403,101166076821556),(407,11275124776),(408,574473397349129672137108684840),(409,1153060607123234868),(410,564565947730748943468252504199),(414,1468220762757849094),(415,117108525670452),(417,103915594154037),(418,846777895552704564),(419,125906699231284),(421,1139527816062410804),(422,140204712411188),(423,140202833805364),(424,1035945575865442438),(425,17181638708),(426,702644564997996597),(427,623989790068534763896117100694),(428,9482765989951055306804),(429,1076479072627450006),(430,9334903782792547958832),(431,959370087072161844),(432,15571025972),(433,14227914836),(434,886463600268572294820611670094),(436,15237479035876695269455),(438,117657878691926),(439,121510330744989),(441,130870905923713223579238466),(442,9408979014756534509753),(443,945894395663963468229256208478),(444,15053020595190753755202),(446,1139537163924963430),(447,15385629518494551744565),(448,8302030245798761267240),(449,3557105669),(450,3407889),(451,172884047579961868590255400330846506549270),(452,633901772974213054940499288148),(453,15237582618668124790806),(454,9408979010907908071586),(463,31435797935134300738854948),(470,9445872513899338244253),(473,77077507502626042832748701),(484,1035950524204638342),(495,1585335794821341201),(506,886432171481282662989499785299),(511,188022797295635),(526,105015374389413),(537,1603350193733673028),(557,186923352809557),(561,999887088206897294),(585,2150173130585465956269840052797468),(586,12839492374438441811996),(607,8265136760400524206236),(608,1135030266232471708),(620,311992929976338370547801489474),(621,311992929939422362203222278210),(638,4058770141607484588068),(649,8744779117462530351145),(660,15436906723),(667,3800484180133484576809),(668,13134644787616005259300),(669,139103322153108),(672,139103322153144),(684,886432171481282706970367557735),(688,393238),(710,38387896242240905932324934),(711,37480722248663321169739820),(712,1010265461440143036158560649282),(715,32946955232168386186657838),(717,4686036001307274756137),(718,10920940921525658525704),(725,1878069770868924493),(734,138554371571884),(743,314470321470415540720478142508),(746,1144039658133823529),(754,6308945939),(760,4685968448412107653182),(784,208915598639149),(790,208915598770235),(795,14647975850254233051154),(804,1044961020786016365),(806,1153061709319880894),(807,15571001528),(813,2940969),(815,3837377668280903663657),(816,4058770140504751734825),(818,67627414970435),(823,7748194942240954539450896461873196),(842,15101255893),(843,12545173132139743846429),(847,335894),(848,1751958533056086060),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(853,140204712886460),(854,1013423728363749521),(856,4058752123909970722864),(857,3547445),(858,77380587633854580723564701),(859,19948751844240868136501252),(860,3318025),(861,14905541226990418698284),(863,3318029),(865,3547409),(867,3173137230899041058820),(868,3514653),(873,3514649),(874,3547417),(875,3318043),(876,3416349),(877,267426484283635804529978843172),(878,1026906480504545308),(880,3252517),(884,4612172460519766851669),(889,3547433),(890,1769972931565568044),(891,14352044320389790793794),(894,1819512527466643500),(895,1842030525603495980),(896,4058770142156972343376),(897,14942340130748496445506),(899,229256563753013),(901,1013430327178879126),(912,3547457),(916,3318085),(920,572015983528230960),(921,1878068121400131634),(922,3318109),(923,3375145),(924,3121193),(925,756685010740740136),(928,7261637493191042538686624377397346),(930,2941269),(932,12581165904211053289513),(933,1787965337157812228),(935,235303877705781),(939,3514711),(942,1153047409963302952),(943,125908377272518),(944,563006585048571940),(945,13134550210374361784388),(949,945851479941218425294440882286),(952,130881605602802102713688117),(955,3416421),(956,3449189),(958,9335047913923944972316),(959,8449613206687674122437),(960,208915598884965),(962,3449191),(963,3481959),(968,13577299091390624178253),(969,68726725247017),(973,3481969),(976,9408807865323961450646),(979,1139536613564719249),(981,1148515773259628679),(982,131407076188334),(984,9371909852130196578344),(991,38387453524886736060530736),(1001,68312389455026564260602003),(1023,1612358492500041798),(1028,68726255165481),(1031,8389361709),(1035,972895730300788883),(1037,123314344747336099095494722),(1039,13134545706772720951337),(1042,18790817809),(1043,120960574963908),(1044,562996686222655517),(1048,1589824000480419869),(1051,193520556744781),(1069,127008694296791),(1073,1148541615004549255),(1075,197370861035621),(1077,1153061709319733421),(1079,9445872513899271258316),(1082,210015244632123),(1086,9408668237791386419350),(1094,17114325164),(1101,137454121533523),(1120,1842020080779714564),(1122,2150175605558518084890695901233196),(1124,12618036870511105556559),(1125,194072191664181),(1131,1720444885033271343),(1132,13208337187768711651407),(1133,122060220833990),(1134,495453140125728785),(1136,1153045213960446097),(1138,3383639),(1139,3416445),(1140,563009333559525456),(1142,4612235513113774637133),(1143,222122824687722),(1145,107604728590813167058591749),(1146,1720444884832018494),(1148,1265559329550417942),(1150,51682885410838),(1151,17181745377),(1153,15237582619218283118654),(1155,3383679),(1158,123709488226454),(1160,572025878663102551),(1162,20670210101),(1163,140204713017564),(1168,1030089729150913121985339998212),(1169,138551150108828),(1170,981902929958592674),(1172,463924093772226582),(1176,140204712984792),(1179,140200081932438),(1180,140200082030742),(1181,3416405),(1184,3514721),(1189,3449173),(1192,1135033014474604692),(1194,122060287959175),(1198,626467786025530756280627101858),(1199,4612235518061979672614),(1201,1139536064413335652),(1204,945882303675396962261567692846),(1205,32040223973969267557703684),(1209,226505905651792),(1210,262470492037476332793191841836),(1213,1720444885033345118),(1214,8302034751047588905117),(1218,3121509),(1220,1711437685778587740),(1221,3416373),(1222,1044961022799282309),(1223,32040297760945562395926534),(1224,3136315825087020679204),(1225,7342632901535245418628),(1226,31435797993682746101760036),(1228,118761685926023),(1229,37782953658532082238308398),(1232,67103426741923787264245910),(1233,140200551743650),(1234,25703202864),(1236,3514709),(1237,140204712984760),(1239,96718751519599949393788994),(1240,105016045478050),(1243,3383655),(1244,1720444883154198590),(1248,229253879201845),(1251,572025879065509936),(1252,1279091020159754252),(1253,15532901661179784798246),(1254,262474421489161483201370275844),(1257,6778429481),(1258,108211478896886720404004943),(1262,2621481),(1264,137454121820307),(1265,208922041360506),(1268,69827377725502),(1269,53332421566549),(1270,3837161484502868197384),(1271,33249260523574189116170278),(1272,175942530408493),(1273,2629929),(1279,572025879065829446),(1282,436900847076155474),(1284,3449175),(1285,3137879),(1287,999920077985456290),(1289,2150190453584585897409895756611588),(1293,3449129),(1294,1153045214430691535),(1295,124828379849043921597087831),(1300,3557064712),(1301,139102919516317),(1302,1139538264443338957),(1303,1531292598621872157),(1304,1720444884832018526),(1309,1616862092127354942),(1317,226505905651804),(1319,3579091739247999860806),(1326,53332622934064),(1327,765085332285319247030309634092),(1328,17181769941),(1329,954846144130785364),(1332,68727664902206),(1333,68727664902192),(1336,208915598884909),(1337,120411020517526),(1339,53332622516241),(1341,188022797295683),(1344,68725651447861),(1346,1139532766214004893),(1347,472950223541155074972583215240),(1348,981902380739747989),(1349,1540300898059345987),(1355,3407913),(1357,68725986992181),(1358,1783483730447679532),(1360,4612235516961729716306),(1361,102762384398909271271587844),(1362,14610298737421724516418),(1363,68726725247024),(1364,14021056788618216644637),(1365,1819524075560099884),(1368,15369699512),(1369,1819630179841818665),(1374,2621457),(1377,15369773240),(1379,1720550988039798831),(1391,1540300897656692758),(1397,11275468849),(1403,140204511707358),(1404,1139531116745236676),(1405,23958298660),(1407,33249445004553216240173104),(1410,13208364209916567142451),(1412,2097321),(1413,3449113),(1414,2629913),(1421,9445746394417000456352),(1422,193520556679197),(1427,101167015649303),(1430,1035944471051493460),(1432,125908578402473),(1434,633901773896604304574244364498),(1438,13208337187768913027151),(1441,572017632124321840),(1443,123625283020393905364451332),(1444,13208364209916567396390),(1449,101167016493119),(1451,208915733127260),(1454,69827176415294),(1455,572025877991956509),(1456,1153061709319626942),(1458,116558702747783),(1460,314470019275912684102266372134),(1461,981899629007347752),(1462,123323420585954960468361245),(1463,1769641),(1465,1720444883556851799),(1471,15053020599039849799746),(1475,202317321011248),(1480,1139538264443216077),(1481,1585336894333083733),(1488,122060287959250),(1489,17114521813),(1493,1148557008368713906),(1495,1139529467276443853),(1497,1612358492567167043),(1498,8302034753247350333585),(1502,193520556802125),(1504,968383331761438748),(1505,1585335794821406800),(1507,208915733127269),(1511,208915598639163),(1512,1843369),(1513,102769025321361849212117070),(1515,122060220833942),(1516,1044953874766004359),(1520,18790817797),(1523,1135029716073300092),(1528,20670341173),(1531,21475876923),(1533,140204713033950),(1535,10920940921525859852293),(1536,574473397422916649530787659940),(1538,1076464776895651990),(1540,169328347815977),(1542,972895727079120967),(1552,1237040),(1554,1139540462862303419),(1555,7261652348774667755357265938145318),(1557,572025878663118940),(1558,122408425186410819356295234),(1560,3547198),(1561,1004420928631717972),(1562,120960709206164),(1564,140202162454706),(1566,13577366645385034596400),(1572,1044953874564259973),(1573,465527215438950560121555613528082893783062),(1574,3121200),(1575,118761685926095),(1577,1044953874766020741),(1579,27649359920),(1581,139102651064525),(1582,9445881522747927675086),(1584,972890232742617221),(1585,15237582619218283315238),(1593,102769025321356900939972684),(1596,38388006945228844958466096),(1597,572025879065509929),(1603,1720444883556876350),(1604,4058752123909836505136),(1605,118761685311583),(1608,9335178527112722612397),(1610,92369111253032),(1611,972895731307823254),(1613,4686022490508124471376),(1623,15571017912),(1624,15369691320),(1628,1603340847884836900),(1630,990910679573217413),(1634,990910679572783237),(1641,1148557008636985518),(1643,13134550210372281212969),(1645,972895731106570390),(1646,27649286194),(1648,140204712902846),(1651,140203303641304),(1652,17181745368),(1655,57177356402696),(1657,130307430326444),(1660,33249445004552116728627268),(1664,139645426655299),(1676,8302034753247350751389),(1679,17181630648),(1680,1657385142991847465),(1681,4685968444013859700798),(1682,108207346826211459544408102),(1687,140199679279254),(1688,140204712853688),(1690,572025878663061589),(1692,314468808837257363755238744070),(1693,193520556802065),(1695,2576128491667288936085707345477676),(1706,9445881522748464136354),(1708,103672178109383346920153182),(1712,1720497661725851751),(1716,17114603704),(1718,20670013493),(1719,16980385976),(1723,8744801644812892143752),(1726,9445872513898734256301),(1727,193520556818509),(1728,12876304794493026664514),(1732,139103322169528),(1738,122060287959187),(1739,1387164214124494889),(1749,119687567288493311217205314),(1751,9408965508355497230498),(1753,8117540287063663362181),(1756,1720444885033345086),(1760,153937466695687),(1761,1657381843852976176),(1765,1012738319093439253098075930628),(1766,2150190453584401461496005454520324),(1767,122060287959238),(1769,1711436585126027349),(1781,169331569106985),(1782,25502392427),(1786,169331569106989),(1788,9408965503957450621078),(1789,1720444882952634415),(1792,262473514278206863475046973444),(1793,119688268305299409180672066),(1794,487302628465918862920328353238210247467012),(1797,105006917615652),(1798,104465954054279),(1799,13577299091390355341329),(1809,1914090322020597808),(1810,981897982156013608),(1825,1932095923027591238),(1826,21475344431),(1827,9371648620262064889941),(1828,140754603188431),(1830,1819524075560017970),(1835,123155436830816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c04786951079 0x33e273883c811f 0x1b5c13e80b101fd 0x297c1748b73021e) (w 0x27a43e086c91556 0x210c383874f101e 0x1704047883b106a 0x2c63f380091082)) (q (w 0xc1c13e85ed1609 0x1c8435981090f0a 0x28c43e487c10f86 0x170431484d50672) (w 0x99c52f827c81ff 0x2c407f826503c6 0x20d442187e706c2 0x21042e0808f1076))) (q (q (w 0xcec08a40b18012 0xc1c2f6855305d6 0x1c8408487850602 0x17043e487c10f86) (w 0x45613e82670c0a 0x11345358bb515d5 0x124a0f1c4ad0c52 0x16a42d3811516e6)) (q (w 0x103c41a884303c6 0x20ec07f810d09fe 0x4560048841011e 0x1acc52f87bb14e1) (w 0x2dcc4cd42658c52 0x99c3e082eb03c6 0x45413e870713d2 0x21042e0826501fe)))) (q (q (q (w 0x20d4047883b0012 0x113405883611086 0x2e256800a8163 0x325207fc585107d) (w 0xfa435685f50062 0xb9c4cd8151011a 0x21d43368b730f9a 0x241c3cd8abd158e)) (q (w 0x1eec3d787b70e42 0x11bc1c086470762 0x18a4047883b106a 0xc600488410b82) (w 0x1e6c55e81890be5 0x19143dd87b70e42 0x2dcc26a82eb1336 0x20d451888750cda))) (q (q (w 0x18a4226808f1076 0xc400488410b82 0x3fa018c0b10ada 0xc43e088e7178e) (w 0x69407840318162 0x1a3c046c0090a32 0x2c60188849089a 0x2bac55385a101fd)) (q (w 0x113427f82b502a2 0x2124058846f01ea 0x1462018c44d0062 0xa1409940b181e2) (w 0x36a018c44d0062 0x20f40478019021a 0x1d9c0b240f58062 0x1c0c72640ff8e2e))))) (q (q (q (q (w 0x17fc17388c90156 0x28c433880dd0c02 0x3fc472890704e2 0x17040f6848508ea) (w 0x2442088351086 0x1ec407fc08f1076 0x2124018883d011e 0x20405040f581ea)) (q (w 0x1b40a68b6b0126 0x2a1464a88dd0f9a 0x17043d8883f0ade 0x210422780370576) (w 0x6bc424808f0012 0x6407a87e70972 0x24e4008031107a 0xca41b082e1104d))) (q (q (w 0x113c15d80930b0a 0x6407a87e70972 0x1df2018c031107a 0xd8441e81b701fe) (w 0xca401884c7051e 0x113c2c289311092 0x3fc06d88488127 0x1f9c01884c7011e)) (q (w 0x23bc47986a281b7 0x3d638b86cb0eea 0x12c33888751a71 0x170414f80f5120e) (w 0xaca025c56f0a4a 0x33cc0d68311192a 0x245c43586b510de 0x2124319868b071a)))) (q (q (q (w 0xdc02185e50096 0x210c06d84b90576 0x23c41d88351002 0xc426380091082) (w 0x10e049883f089e 0xd2c42480ff0fcd 0x2004021814b05ae 0x10e0498031098e)) (q (w 0xf242028db30629 0x53c7128013175e 0x23c0048801143a 0x113c34885210062) (w 0x52c16980f10956 0x20f42a086910a76 0xc2021c0930086 0x10c00c883d09da))) (q (q (w 0x23e12e88488097 0x24420883f0096 0x10c4238031098e 0x10c00c875c8097) (w 0x1614198404b8096 0x12c286850f089a 0xc40218019107a 0x12c347808e8127)) (q (w 0xc42638019107a 0x244208043108e 0xc4049883e8063 0x20ec1fb81548063) (w 0x1f340a8801d07e2 0x11443e48721157a 0x239c5ab847f107a 0xc441c897b0f82)))))) (q (q (q (q (q (w 0x10e2c28360803b 0x17f44db80230e81 0x19c407782e71462 0x3374025c83b0b82) (w 0x180417380ef0156 0x20ec2e08a310ce2 0x23e0188839009a 0x13441d8bf10e81)) (q (w 0x8c05580311072 0x1e143e486b30b82 0x20e4026808f0f86 0xa22049c01d0062) (w 0x36e0188839009a 0x154c027c04f0379 0x52c65840f596d2 0x1acc41d8bf101ff))) (q (q (w 0x1f0c3c280f50f92 0x13442185c1011e 0x8aa07ac0311072 0xadc14c81fb0316) (w 0x200415e8d6d0296 0x45472280f4822b 0x1c8406d809305ce 0x211c04787c90d66)) (q (w 0xa040554093803a 0x81c17f82e701de 0x1704049824f0bea 0x1f2435987211076) (w 0x13404787c50f36 0x23e00e80311072 0x156a049c69111fd 0x66419b828102ba)))) (q (q (q (w 0x152c159843902ce 0xc9430986110a46 0x3bc04b8a2d0b62 0x17042f882e706c2) (w 0x211c224828f107a 0x20e400e804d1076 0x76047856d0062 0x13d427785b11c49)) (q (w 0x640d782c5122e 0x7442480311002 0x25e131883c811f 0x7600e8849011e) (w 0x20ea047c2eb1bf5 0x7419740db89ce 0x3d61738558803b 0x26dc07a8c310f3d))) (q (q (w 0x3d622385c10f2a 0x2d5a08ac2470bf1 0x18445d0415191ce 0x10a4011801d098e) (w 0x742638ba082ab 0x30020aec4290046 0xcb42c281e5006a 0x249401a8d7682cb)) (q (w 0xcb42a181650a8e 0x10242038c8b062a 0x8c2c2815502ba 0x10a400e84c71002) (w 0xb1400c809682ab 0x10204bc03102aa 0x11445da87cd04ae 0x57626380418012))))) (q (q (q (q (w 0x20f40a78839009a 0x212401882c50032 0x740aa883b012e 0x1ed44a58a2e803b) (w 0x1f9c246864702cb 0x25c4248629003a 0x20e40aa883b009a 0x1c644d7401d8062)) (q (w 0x8fc2828837012f 0x161401183611062 0x1f9c23788351086 0x7426088390002) (w 0x2fa0aac03109fe 0x416284bb0046 0xc441c81550032 0x8c67440bf803a))) (q (q (w 0x212400c868b0002 0x2fe0188839017e 0x11bc51881510f81 0x18a40048841003a) (w 0x20f42288585056a 0xc441c804d017e 0xbac4cd8aa082a3 0x8f43e088f510ea)) (q (w 0xfdc00e846f106a 0x21042e0804d0c52 0x54426a84d30012 0x20e42288585056a) (w 0x54605f883d0062 0x3fe0a880ff1075 0x20e4259818d108d 0x20f400e846f0062)))) (q (q (q (w 0x1cea0aac0ff017e 0x365457583571892 0x143441480ef12aa 0x16140498ce9108e) (w 0x20e407f81550fce 0x20ec222801d0062 0x7605f883d02a2 0x73205fc4f9035d)) (q (w 0x111468c82370242 0x1a3c0d240ff89ca 0x139407f80f110b6 0x3174150835a81ff) (w 0x347c27c8ce117f6 0x2400c80230d16 0x8e07f883d0852 0x3fe4db89410515))) (q (q (w 0xa2c28283730f15 0x15bc29285c1106e 0x1e4418f897482a3 0x88c43a84cb09a2) (w 0x26dc483804b0f36 0x1dcc3b3876d0e42 0x15bc29288351086 0x12e2e0801d107e)) (q (w 0x1344280811512e9 0x23c4628508822b 0x1f1418f8875022a 0x5444db87870f2a) (w 0x12c5c988370516 0x20e441a88430eee 0x20fc2b785250062 0xa2a08ac5c1003a))))))) (q (q (q (q (q (q (w 0x170408a87690f06 0x2442085250ade 0x7441f88351086 0x20e401188490852) (w 0x15bc19741158062 0x9da0a8c01d107e 0x20d4004884101ea 0x18b40678bb515d6)) (q (w 0x20e44c48a711ba6 0x45441e84450062 0x7441f85a102a2 0x33e01188490c52) (w 0x24420815d12f5 0x33c3d78907029e 0x21244238115107a 0x7fc19740cf8046))) (q (q (w 0x210c42380cf08de 0x2124214801d107e 0x53c16140238046 0x20f401184b30d22) (w 0x1ddc0254023822a 0x484046404b8ed2 0x2360e682370d1e 0x53c550846f0081)) (q (w 0x131c04688490c52 0x20fc2d0845107ee 0x8c41d804d003a 0x132020c0311072) (w 0x11c1a940cf84ba 0x10406788490d1e 0x7441f88351086 0x20e40048841009a)))) (q (q (q (w 0x8c41d84510062 0x10400c883c8083 0x8e0188023058a 0x12342d081650c95) (w 0x20e400e883f009a 0x10601187e70062 0x12340ff81131091 0x20e400e883f1086)) (q (w 0x10401187e70062 0x36a067c0091082 0x84c6e740db8082 0x2a407880db0a32) (w 0x200406788470d22 0x33e020883b0892 0x3b462e84bf035d 0x2f4a06dc0090d16))) (q (q (w 0xb443c184d11276 0x1704025828b0a0a 0x20d442181611092 0x210429280411076) (w 0x54400e883f0012 0xc441c84810032 0x8c3f380cf107a 0x762b6861c8033)) (q (w 0x1972011c3031a41 0xc631980950686 0x2aca020c1570ffd 0xaaa025cbe10d46) (w 0x241c1184095950e 0x62067c5c1136e 0x71c3fd40ed868e 0x444f40f58232))))) (q (q (q (q (w 0xbbc15640019122 0x874014818b06da 0xd740a588150306 0x44e40a814b04a6) (w 0x28a208acbd10031 0x2d24190411980ce 0x1ca423e89910b9e 0xba412481c10376)) (q (w 0x2e4c13480af07f6 0x12c18083071566 0x26dc51480630232 0x1c644a089a90e0a) (w 0x1c3436980f71316 0x274c09f41198502 0x26aa0a8c019112a 0x1e7a0aac1510b0a))) (q (q (w 0x94c69086b106e6 0x2aac0b4811882af 0xf5c28087031686 0x15cc23e847102ae) (w 0x281208cc5c104a6 0x2c2c639415d85be 0x26bc38c871b1276 0xf741eb816582ba)) (q (w 0x44c08c81699912 0x227c2e08ab103d6 0x219444c815102aa 0x94c00488970ae6) (w 0x132c52e41138032 0x27bc14f819b12ea 0x59404f8895028e 0x226464483dd07ae)))) (q (q (q (w 0x64129857310ca 0x54600488970b82 0x1cac22c833d0081 0xa7c0ce86f512ea) (w 0xf5c04f889513de 0x1ac417482eb07ba 0x170412985731686 0x2444b80190232)) (q (w 0x22520aac89910ca 0xe543bb881f013e 0x140469081570f2e 0x22640a8811902aa) (w 0x170400c857310ca 0x5120a8c009112e 0x44c0a58019013e 0x5161228018813f))) (q (q (w 0x11bc4ee823f0e31 0x226c5024155922e 0x131c14d852908de 0x19342db85b31afa) (w 0x17d42df805d17f6 0x27c0a281550b3e 0x54444f86330d16 0x15cc40a81130296)) (q (w 0x641298009112e 0x274c47f8894813f 0x27c44986910032 0x1a4422883528227) (w 0x27e089809f1126 0x27a089ca890c2d 0x920a2c68b1612 0x5460e180ab01ca)))))) (q (q (q (q (q (w 0xa4095815585de 0x55e04f88150456 0x5f4126836d056d 0x554019809482cb) (w 0x59414381ab0346 0x9340ab82030532 0x25a04ac09f102a 0x20c411f815d163a)) (q (w 0x226410888830902 0x2444b85c110ca 0x3fc38f40978572 0x15bc29285c10e2e) (w 0x38c001806a81ff 0x23bc35c86a5157a 0x3dc07e804501fe 0xe292856f05a2))) (q (q (w 0x9403880b70559 0x1f5c0bf8e0d06da 0x2af417382410fde 0x162c1808307012e) (w 0x7ac00188950572 0x2545e8889316de 0x27c0da8145113e 0x22644328009112e)) (q (w 0x1b1c23780ae80d7 0x374022802d0216 0x1a5c07b80fd0fde 0x1c6c4c5893b1616) (w 0xc44a806b0e32 0x2f444498b6f03d6 0x2444b88651132 0x51444f809f036a)))) (q (q (q (w 0x77c00c4003812a 0x1160c28018805b 0x62035c59f075d 0x76c00c40719662) (w 0x25e27b8228812b 0x100462d80b51249 0xba4125409f8692 0x2be1218301060e)) (q (w 0x7a05ac009112d 0x6a07fc4ef09ea 0x1a3c165401b8972 0x516077836c8217) (w 0x25a0aaca2f0099 0x15bc59e409789ce 0x5760048cd282af 0x2c6a0b2cd350099))) (q (q (w 0x1114024417f8896 0x6165af804c8093 0xbf20c4c3590665 0x110c0a1418b8ae6) (w 0x63605c87d28287 0xb8a0d2c01712b9 0x13cc1d941ab8612 0xee239803a835b)) (q (w 0x6c20b1c3e102c5 0x15bc1b241b18896 0x4c62b78130836f 0x620ddc25b0031) (w 0x161c00c412b8256 0x71e2c580188383 0x620edc2b90031 0x1dc00c41df84b2))))) (q (q (q (q (w 0x1be037801880ef 0x620bec17d0031 0x68c00c41e3849a 0x6060c080188347) (w 0x620c3c1870031 0x69c00c407580ea 0x75e0eb8018834f 0x620eac1d50031)) (q (w 0x6d40d9401983ba 0x6560da81948367 0xe1a0c8c1b50321 0x8540c841b5809a) (w 0x920c8c5430a8e 0x2445b41dd834e 0x1424268881a83cb 0x180c36d41ed8a16))) (q (q (w 0x5bc3a484130c0e 0x1f1c3c4809c840f 0x30246f58e008423 0x8c627388828453) (w 0x9fa044c0890365 0xe143ec423784d2 0x19842df805c847b 0xccc2cf82531142)) (q (w 0x21ac48b81c70b0a 0x24c4319868b0972 0x188a02ec8190186 0x202411fc1c703b6) (w 0x1c1c137823c8483 0x184420f846f06de 0x16141948bd9023e 0x31c01282411142)))) (q (q (q (w 0x31e320833f019a 0x16144ee837f0e31 0x8fc40488a10652 0x71c4e988a0819b) (w 0x22a4345893119d2 0x5ac13b411f819a 0x17c3c9862d0c56 0x94c2b985a10f02)) (q (w 0x1c743cd871911ce 0x382c0ae416b93ba 0x7c4450834302de 0x36c34584f519d2) (w 0x206412988291152 0x36e11f87f1110a 0x309a023c809008d 0xddc3b584c70332))) (q (q (w 0x5762e089b7120e 0x241c6438c0d1205 0x131c51d87fe83e3 0x8f664b8bd7066e) (w 0x2ac0ae82e718ad 0xd842b6814b01de 0x9064d2866c82bb 0x39c04b8a731341)) (q (w 0x1c5a122c325065a 0x15c376424783e2 0x646308819080af 0x151c2a585131801) (w 0x107400c424b8b0a 0x7ea126c2b1055e 0x268c13982b10346 0x9d40ee424f90fa)))))))) (q (q (q (q (q (q (q (w 0x9920eec939126e 0x11419342598b82 0x944d181c284b7 0x193a12ec17d0256) (w 0x9c621480c1038e 0x75a126c24d0129 0x8fa13bc2ab1362 0x76c138427f889e)) (q (w 0xcec47c8dc084e3 0x5b44f6428581c2 0x21d4509428980ce 0xbfc38b8907019e) (w 0x17042b982531556 0x1b4c38c804a8517 0xa2c604870d1316 0x94c2b982890d46))) (q (q (w 0xca40c888268097 0x63449241918b0a 0x316c61a8025102e 0x113c40c84011332) (w 0x222145c0090a52 0x127407840898116 0xa6e225851f0a3a 0x5fc14d84e90469)) (q (w 0x2040dd821a82ff 0x6042a240818302 0x854016421b8b66 0x4ac10e420f841e) (w 0x8d627c8df8842b 0x80e0f182030429 0x9aa10ac23306f1 0x95c707423388ae)))) (q (q (q (w 0x2bdc3ea85bf04af 0x9ae3318c33029a 0x20214dca9b1175 0xc6c3b140818b66) (w 0xae62468aa8856b 0x75615489b103a9 0x1be03780750049 0x7a417b8c051b5d)) (q (w 0x1a243d682a683d3 0x183c0f482b1055a 0x22e04581b283d3 0x52403c80890121) (w 0xbe407782350f42 0xacc11c81b280f3 0x183430a805b0d12 0x13e40a6807880b7))) (q (q (w 0x2462418bbc8113 0x404697808b0281 0xd44630802504ea 0x6b417a801f0136) (w 0x7c1a88c608117 0x94039807f0412 0x6b404580eb01ca 0x2dfc4c78b468117)) (q (w 0x10d2080c3d707ba 0x100462d80ff013e 0xab204fc441002e 0xb20a0c01703d2) (w 0x1d603a81c1030e 0x5020a4c3b1003d 0x391c448414181de 0x6060c0802c83d3))))) (q (q (q (q (w 0x8260e381db195d 0x25aa05fc017017d 0x1acc4f84235805e 0x37d411a42398e42) (w 0x8d64c589c10502 0x1c0c4ba88ef0e32 0x6ba13ac47d08e2 0xa9e00b88911866)) (q (w 0x3fc01885b7044d 0x245c0d786ab0d16 0x632018c0170012 0x8640c6c01f0a52) (w 0xd540698cdb18b6 0x110c61a8cbd0802 0x3fc34942278802 0xaa60e38a610646))) (q (q (w 0x240ed82f90281 0xace0e0861e8283 0xbbc0fd82730559 0x2bec40f4273802e) (w 0x13c400f42ad82de 0x283c0ac8323189e 0xaf600b84490802 0x1e421b860d04d5)) (q (w 0x15cc38e879b01de 0x13e4224800913ba 0x2024674888684d7 0xd8c13586410d26) (w 0x13fc22482bd01ea 0x11bc104847f0c82 0xaf627b877e84d7 0x262c3cd8c090539)))) (q (q (q (w 0xa7612987190e3a 0xa743cd85c31a41 0x3fa14ec5730e3a 0x18cc0d7868b075a) (w 0x15d432f40ff802e 0x56410c8319115a 0x7b20d7c00904a6 0x1a9c0108b7f1282)) (q (w 0x33bc4c58063046e 0x5bc2ba8a970276 0x1e9c0a4402184a6 0xba417587dd04ea) (w 0x12043fa817b14ee 0x21c42388021115a 0x2e444924063916e 0x18c263843b086e))) (q (q (w 0x3bc01088ad0b0a 0x11c42248871116e 0x2424087f51456 0xd8c05f88bd002e) (w 0x22ec104846f035e 0x27ba010c00904d6 0x94c0a3829f1426 0x1e9c15140638b82)) (q (w 0x40a09dc0171456 0x10042218c351332 0x2cd20a4c88f0207 0x1004319868b01fe) (w 0x40c153417b8886 0x40e2378102835f 0x1afc0b6839d00f9 0x8e447782550132)))))) (q (q (q (q (q (w 0x1e7c39086f30d86 0x1f5403483e104ae 0x7ac4e988870276 0x2cb4129857301de) (w 0x5240d781031116 0x242378429021a 0x274c19488b280fb 0x266237888f02b2)) (q (w 0x5644e983291169 0x89a081c46f03d2 0x5b623781498012 0x23c43a8c0912e9) (w 0x241c4c583d70a02 0x274c38b8719053a 0x94c2428475060e 0x222c4308b2d0fda))) (q (q (w 0x264018810302da 0x9ac104846f00fa 0x22d203ec0210012 0x16c21b408f817e) (w 0x2f9c17c80ef0876 0x16e4638009025e 0x1b4426d879b1b85 0x4ec3f1882502c6)) (q (w 0x112404780ff01de 0x10a4148857304a6 0x21fc07f886c811f 0x11bc4e9805b011e) (w 0x365a02dc47d08e2 0x1e54359890712d2 0x2dfc3df8d210f3e 0x2652047c253185a)))) (q (q (q (w 0x1c44047830d0612 0x66c37e86ff0dea 0x14940a3829f13de 0x94c2e0857302de) (w 0x10a41488118811f 0x1d14551409980b6 0x1c006800f1766 0xa440478099061a)) (q (w 0x11f423884290ae6 0x112409d400780b6 0xc408c87fc801b 0x1c07a87eb0fee) (w 0x11bc03e840f0902 0x1e010826b0412 0x5bc29b8607073d 0x784451400f8ae2))) (q (q (w 0x16e15e88a08043 0x32f434a82190515 0x221a03ec4430802 0x23e03e88850126) (w 0x95444889f311dd 0x1a441c487d506ea 0x222c44284471b12 0x23c0b7857100fa)) (q (w 0x228203ec0090042 0x39c11e408f8d2a 0x22942e0829f1556 0xaf434a808f1156) (w 0x5642218cbd02f6 0x240108401141e 0x71c147408f802e 0x1f40478885088e))))) (q (q (q (q (w 0x11bc32084950e6a 0x16a03ec10d000e 0x139c18c88a3055a 0x5c0ac8a0f0012) (w 0x16c27382a880b7 0x16e00b8a0f02b2 0x23e0778a7303e5 0x111c2148231029e)) (q (w 0x42c27280b08133 0x26444240bf8d1e 0x1c237807d00b6 0x1f62248ce880b7) (w 0x10dc16d860d1921 0x26600b80ef01aa 0x1f642a5816704a1 0x25c122800d0b62))) (q (q (w 0x24010857301de 0x1f6204bc0170b0a 0x92c0b382510132 0x36544aa8025065a) (w 0x17042b9846f012e 0x112445080090042 0x1c1411984968133 0x37343508d970eb6)) (q (w 0x27bc1ca831d0336 0x14940078147053e 0x190408685c10132 0x21a445280090042) (w 0x2bec65c400f84a6 0x3fc2cf88a102de 0x8400788ab122e 0x202007c46f0012)))) (q (q (q (w 0x1f041bb402185b6 0x3c10440818f06 0x3e02c800700b6 0x16e331869300f9) (w 0x16c45584f900f1 0x22843ec8009029a 0x16e0618809020a 0x3bc09882b31141)) (q (w 0x30c331869303b6 0x50203cc0091146 0x16c03c88ab09f2 0x23a007c007001e) (w 0x16e0a784e7088e 0x16a03cc1d31c09 0x2632007c00f08de 0x2fa02dc1c1030e))) (q (q (w 0x8c4058407d888e 0x52405486910852 0x30c0a48885088e 0x864191818c811f) (w 0x32f41aa80d319b6 0x10040ac8443186a 0x8c42ac40998012 0x1c5c59682e7136e)) (q (w 0x94c4ee8891138e 0x24214807d0ae6 0x4c444340bf888e 0x22440ed80ef00e2) (w 0x221422380bf00fa 0x23e04c808f06c6 0x21d411482eb03e1 0x241c4c589c10892))))))) (q (q (q (q (q (q (w 0x158438b871901ba 0x94c4ee85c10512 0x228c45588a50ae6 0x68c13940bf8012) (w 0x35617d82b10436 0x30c01880bf0411 0x11bc3f8848b091a 0x111c27380b08063)) (q (w 0x30c054c0a90d22 0x1562058c03108de 0x170417384e70cb6 0x1fd4223857318f6) (w 0x12343fe848d0012 0x11bc018807d0162 0x1c409887f2817f 0x1fd43fe81db01de))) (q (q (w 0x1f405f80b1091a 0x11bc0478031088e 0x1e0078009000e 0x3e631804f0421) (w 0xc622481c70c49 0x18c42d28221001d 0x1ac469187671282 0x17042848c9b0e02)) (q (w 0x148c57f400f8ade 0xd42a585470b3e 0xcb46298371066e 0x20dc6168504806b) (w 0x1b5438f877311de 0x274c094404f8da6 0x2c62cf8206811f 0x1114486870b003d)))) (q (q (q (w 0x152c16085bc817f 0x7ea03ac1c100ea 0x5c14140e7802e 0x40e00b829881ff) (w 0x249208cc017059d 0x5c6aa4129802e 0x4ee00b82ee8263 0xd320a0c0170d69)) (q (w 0x5c4d84149802e 0x5b600b899282b3 0x84a0bdc0170361 0x5c12e418d802e) (w 0x6c600b81d4835f 0x93a0eac01704ed 0x7040c04017802e 0x5a612981688303))) (q (q (w 0x228a0f0c73916ad 0x76c03841e98d2a 0x18140c5858e80e3 0x302469085f50726) (w 0x1e6c43a811104fa 0x26dc48386d91316 0x277438b87190e3a 0xc12088c2530b82)) (q (w 0xf0c46d418b848e 0x2be410581a50252 0x10045d783290432 0x82c04c41298892) (w 0x11244cc8c4f0286 0x76c01840998802 0x3dc06e800c8063 0x23c02787dd0fea))))) (q (q (q (q (w 0x244388889045e 0x241c6b08558809f 0x163a0a1c5c1136e 0x27c469085f507ba) (w 0x50c38b87050f2a 0x90417382e905d6 0x6962e0857304a6 0x1c844a080af0b21)) (q (w 0x19a43a0878b0f12 0x17f4317818b05ce 0x15cc43080ef034a 0x5a2057c2530b82) (w 0x5a62e08573033e 0x13c3208449015e 0x33a42c286930252 0x10a414884490a56))) (q (q (w 0x274c456404f89fe 0x22ca0c5c009015f 0x5a44e988870132 0xa44027818b03c2) (w 0x13e10480070852 0x1f8c3fe80ef0019 0x4a4448822f011e 0x112467485850d26)) (q (w 0x1c02785d509fe 0xfd4209400d8412 0x1e5c3ca893b136e 0x9401a83d51a42) (w 0x1fc404b89551b2a 0x22142b985c10222 0x190434881291146 0x33a429582530012)))) (q (q (q (w 0x2d5a027c5850892 0x94c02780c3189a 0x44402c87f2809f 0x15cc32080071142) (w 0x348202cc009015e 0x1e0c3cb81b711b2 0x25e29285c10ae6 0x18c03380e301f1)) (q (w 0x262c3bb823719ae 0x1bd4362872b012e 0xa7c4f7819b033a 0x170402c816f028e) (w 0xa4400480af0ae6 0x3402782530852 0x50a02cc0070412 0x31ec2b987af05ce))) (q (q (w 0x202431488ad16ae 0x1c02780590186 0x3410484490012 0x3bc0c6843a809f) (w 0x16622484e70152 0x19e0498197118d 0x22d440480590185 0x3402788ab00ce)) (q (w 0x35a006c209000e 0x1f434780490242 0x2243f04049839a 0x223c047822f0ff6) (w 0x1a2c5d18197009f 0x166224800919d2 0x19e40480a3110d 0x13d45b082a10875)))))) (q (q (q (q (q (w 0x19c027407d8682 0x10a402c8ba302c2 0x1a54053404f8012 0x1a2c0cb80c280b3) (w 0x19e027844919d2 0x22140fe80b1122d 0xdd403e88a101b6 0x27c3458d31003a)) (q (w 0x19c02784490012 0x202402488a0803b 0x13c00e80c300b2 0x1c104800d00ce) (w 0x3614d8888800f 0x7619c84d50b19 0x1261ca838f19f1 0x18a419c84d50081))) (q (q (w 0x1666c08490809f 0x162024c39b0091 0x1660268455099e 0x19e02487030d75) (w 0x99c5a482230379 0xcec39087330f0a 0x1043e487c10f86 0x19c317845716e6)) (q (w 0x1494024829f00b2 0x17fc72140498b82 0x1354020c0410422 0x5cc49040598672) (w 0x9a44e38aab046a 0x35b413e8281042a 0xde438183f704b2 0xbe01781aa80cf)))) (q (q (q (w 0x25ca03ec0ad01ed 0x2b7a044c36907ae 0x232c1ef408f9416 0x1943a58dab0906) (w 0x121c0f38a4e80cb 0x122423b8c4a8127 0xfdc0848a810ea2 0x167c0844097809a)) (q (w 0x287c0248a4a8133 0xac6e540498112 0xa0448a80fd16da 0x287c4c586cb0ece) (w 0x37c06e80811ab2 0x220a040c4cf11fa 0x227454d819704fe 0x227424380070006))) (q (q (w 0x1b2a044c0070006 0xb6204fc0f70716 0x35444340a3975e 0x17c42b780dd05ce) (w 0x21842678081013e 0x22244478b2d1116 0x71c0ed827f1122 0x362040c04d0012)) (q (w 0x38406f88c10e96 0x2a2c43f40a7963a 0x3f40df8b87014e 0x2c2c3cd89410502) (w 0x1c7438f88e51316 0x158438b87190e36 0x2041c1825313ba 0x9fc4d5888e8103))))) (q (q (q (q (w 0x3492054c1c703b6 0x2e1c053830b061e 0xa0407e81b9037e 0x262c585879b1282) (w 0x1c6c38e871f136e 0x27742b087170e32 0x24053c38304a6 0x22402680810152)) (q (w 0x29c13f888a8103 0x88410082bf05da 0x1b2418389c9021e 0x9843a780fb0e32) (w 0x121c00489111536 0x12a040c0810112 0x27c2f2804b81c2 0x1fdc3f58089899e))) (q (q (w 0x1fd402687ed04fe 0x33a436e409f8012 0x113c04f87fd0d16 0x1343fd87ed04fe) (w 0x1fb40e7827e813f 0x1fdc3f5809f1536 0x20604080070fde 0x158445580df0095)) (q (w 0x9c42278253023e 0x21a402680c3110a 0x224c00488a3114a 0x113c066404b800e) (w 0x1fc402582c9110a 0x35b403c404b8102 0x27203ccc0904fa 0x169c4db89071a7e)))) (q (q (q (w 0x277453587170b52 0xbac174862904a6 0x28c4008408198f6 0x2e44f08bab0c4e) (w 0x22b40698907016e 0x27744e98db30e2e 0x3c428c84c70792 0x12ac29d82d30026)) (q (w 0x23fc294828f000e 0x114411f80090d22 0x274c4b140138096 0x114447f823f0026) (w 0x13fc0618691000e 0x161467340138096 0x27e1648886813b 0x225444f848d03fd))) (q (q (w 0x29e44c88971106 0x2b644481851179 0x27fc09e8d6d043d 0x221c14f826512be) (w 0x18a4596888b10c2 0x230c02340b1830a 0x2c443f88b51122 0x2400380a7015a)) (q (w 0x1894347807104fe 0x12c22881c703b6 0x20a444140478026 0x11bc0bd40a7800e) (w 0x2254056c585032e 0x22b2058c809000e 0x2b64048009015a 0x155c2a98d011b99))))))))) (q (q (q (q (q (q (q (q (w 0x37b43028269139a 0x262c473827d1812 0x1c6423d848f136e 0xc1c14481970e2e) (w 0x2b405bc57304a6 0x11ec24780788173 0x1c640cb89b71316 0x21b44ee82890e2e)) (q (w 0x2e434788ff115e 0x12c05880ad0ae6 0x11c009880904a6 0x24164888880f3) (w 0x27c13180b6815b 0x1e405380ad1012 0x12c023801304a6 0xcc23180d2808f))) (q (q (w 0xdc44a8801f079a 0x143428b84a90ebe 0xca447f817b01e2 0xce22885850392) (w 0x13c244847700cd 0x1fcc34787fd1502 0x11440e38ab10c4a 0x1fbc13f87ed03b6)) (q (w 0x1fac00487f5000e 0x11c02580130fee 0x48c3208032809f 0x11c02780130096) (w 0xa1460480048067 0x96463d82eb0512 0x11442c28ce70ffa 0x15cc01987ed07ee)))) (q (q (q (w 0x4c027812304a6 0x1fbc3fa87eb0fee 0x24003804b008e 0x4e001889c800b) (w 0xce57c826f003d 0x11e267856f0091 0x113c15d8191015d 0x842024c4b90012)) (q (w 0x2241858a8b0eae 0x15cc12984cf0e62 0x13e0b783128097 0xab404d83190065) (w 0x22d402780690fc6 0x18543d540338096 0x18cc34580a30282 0xaec01b81910066))) (q (q (w 0x12434f80dd089e 0x1c00980050972 0x534045403384fe 0x14004800705f2) (w 0x1e666281908093 0x22cc03c846f045d 0x1243f08069009e 0x22ec097804b118e)) (q (w 0x4c00280090066 0x2dca019c27f000e 0x13f40cd8597011e 0x5bc0a3805913de) (w 0x1e445588a10b82 0x21a4129844f00ba 0x2445185730026 0x12606184b9000e))))) (q (q (q (q (w 0x2284031805717fd 0x113c02e80791156 0x15cc25c804901be 0x228c43488a50186) (w 0x4c00280090066 0xce13f8253000e 0x1d9c1fe811b0a09 0x4267838b036a)) (q (w 0x1408689290152 0x241be88611116 0x1c009804d111e 0x354010813a8093) (w 0x11c0b189630faa 0x71c0548001099e 0x1402480dd03b6 0x222c447800906fa))) (q (q (w 0x134019888510c2 0x388a010c0070026 0x2774098871d0b7e 0x1aac48b82db0b3e) (w 0x6a023c68b04a6 0x434580471c92 0x1401085730096 0x2214447800906fa)) (q (w 0x1c009804d0066 0xb1c07882e48037 0x14259845111fe 0x6e00d81330d22) (w 0x92010c02703b9 0x11bc0cb403381d6 0x54c44a8079008f 0x19040028007089e)))) (q (q (q (w 0x68438d40498036 0x132426689dd01e6 0x12e00488b710e2 0x2974456846f00f1) (w 0x2402582531012 0x19944f1404b889e 0x21b453d855300f2 0x37b40c9830b061e)) (q (w 0x26dc4738b0b1282 0x1c6438d871f11ca 0x15cc40489dd0e2e 0x14024844f0096) (w 0x2542024c27f0036 0x228403c84b7018e 0x12422786411012 0x126002801b04fe))) (q (q (w 0xce44cd890716e5 0x2af4040827b0e2e 0xba4175857304a6 0x154050404b98f6) (w 0x12c3ed83f100da 0x202443688af029e 0xc8c03580bc809f 0x3c4431811d0fb6)) (q (w 0x2340bf808711c2 0x13c45a868f0216 0x1e44048895115a 0x6c004800704fe) (w 0x124256844d006e 0x344514037800a 0xbec02d81dc801b 0x224401086b68093)))))) (q (q (q (q (q (w 0x218444584cf00ca 0x8601b801b03b6 0xac0c08761110d 0x58c3ea86b70376) (w 0x9340d182730042 0x37c070806103b6 0x222c03e810701ba 0x3cc01b8a9b10c2)) (q (w 0x190400681c70036 0xdc00382250012 0x222c43081cf0036 0x6c01b82251536) (w 0x76c0244021800e 0xcb4324402b85f2 0x37472b8097030e 0x71c45288690056))) (q (q (w 0x74033402b9156 0x11dc24483f70c52 0x55c1bc401d9502 0x1e0c0bb80df1b96) (w 0xa343b080970ea2 0x11dc24483f70b42 0xc943b840499502 0x7c3cf8797009f)) (q (w 0x15626c83b11b86 0x1d2c4e0875107fd 0x11dc2448e0312d6 0x1d4404c808280af) (w 0xce400f842d07da 0x6b402a80570762 0xa1414487d9029a 0xac1298573020a)))) (q (q (q (w 0xbe402488a10b0a 0x122423b801d1156 0x22141fb8a8108de 0x340108869114a) (w 0x140048007044a 0x3600d80370c82 0x8c55e4021822a 0x2ed428d87d707aa)) (q (w 0x1f2402787c08047 0x131c270897b003e 0x202444a82a50046 0x11c0a785c10ae6) (w 0x1c44b88950b0a 0x11440108809000a 0x8e004801b001a 0xc9404d83c906cd))) (q (q (w 0xfc45da84e1003e 0x41415287dd0057 0x2a042c2814f08de 0x240038889115a) (w 0x11444048037000a 0x11e00d8021001a 0x31e400f859f0105 0xa945da84c709c2)) (q (w 0xca00fc3f1029e 0x7c0ec86ad01ca 0x16143ea83f1006a 0x222c43088870096) (w 0x17042b984511012 0xce12989c705ce 0xd6436801f0fa1 0x74457801f0fbd))))) (q (q (q (q (w 0x2a042378105006a 0x8c02385730066 0x20241298037000a 0x34228801b0042) (w 0x221c04e8890803b 0xac3f1401f88a2 0x7dc15288b50022 0x4142288009029e)) (q (w 0x7400f8a8108de 0x202401b8005000e 0x16006801b0042 0x1b341808b2701ed) (w 0x9fc44840078e32 0x460d182aa801b 0x6e26689d50a11 0x7644b81e91111))) (q (q (w 0x7e077897d017d 0x10a00dc01b12e9 0xb342a24021889e 0x2540ac80528047) (w 0x140d381e303ae 0x2e002800a8057 0x24e407281c30049 0x140a5818305f2)) (q (w 0x8600280208067 0x39a01ac19916a5 0x83c0114037984a 0x14022802d041a) (w 0x10e02680128047 0x239c1828bcf05d9 0x1dcc3b485c50e42 0x15cc1298bc31912)))) (q (q (q (w 0x4b2023c47f101e 0x1409b4049800a 0x13e002815a8097 0x322029c005067d) (w 0x140684055800a 0x166002817880af 0x6a202dc0050305 0x1410e405d800a)) (q (w 0x18e002822a80c3 0x9b2032c0050155 0x1407f4067800a 0x1b6002828680d7) (w 0xa4a014c0050051 0x1414a4079800a 0x206002810280fb 0x292041c005056d))) (q (q (w 0x1409f4087800a 0x22e00281188113 0xbca046c0050385 0x1416a408f800a) (w 0x25e0028344812b 0xd4a04cc0050291 0x140c4409d800a 0x286002835e813f)) (q (w 0x9e2051c005069d 0x1406240a5800a 0x2a6002814a814f 0xa5a01fc005007d) (w 0x1406540ab800a 0x1160028044815b 0x5f2057c00502a1 0x1409540b1800a))))))) (q (q (q (q (q (q (w 0x2e600280ec816f 0x80a05ec00504b5 0x140d740bf800a 0x16002815c818b) (w 0x49a063c44700e1 0x1e40ea81a30102 0x239c15c40c98382 0x16c06440cb9276)) (q (w 0x3260ed80b9008a 0x20c1558a630361 0x11402d80210346 0x3360ed80bd0172) (w 0x202063c0c70191 0x742064c0b9019a 0x76c0228023042e 0xd4408b40238172))) (q (q (w 0xf412f807506f6 0x298c057802d805a 0x1a4c0118017111a 0x1c40e0807916ca) (w 0x2f402280cd00d6 0x5406380b903b6 0x76c56180210192 0xf40638042807b)) (q (w 0x2bc037802c807b 0x8c00b888d0166 0x31c05e80150d26 0x1e4038803d0c82) (w 0x7040ea81a30056 0x16c05c81db008a 0x2d9200bc1db1586 0x20c09d81b3012a)))) (q (q (q (w 0x8403282af00ce 0x2a400b801500b6 0x8649181b2802b 0x5c1298c210029) (w 0x2840478024802b 0x15402b8024802f 0x15c05880488047 0x15c058804e8057)) (q (w 0x8a016c0a1004a 0x51403382af034e 0x7d4441805b0056 0x4c05a88951132) (w 0x540ed803110ca 0x347a018c6630d26 0x198c01888930d26 0x824001403183b6))) (q (q (w 0x37404140038062 0x5404480028063 0x94c2248004807b 0xf44518003008b) (w 0x224449403d8012 0xe00a8003007a 0x68c0d380810059 0x4ec155402d83b6)) (q (w 0x221a016c02d017e 0x2a9201ec0151a6a 0x2972027cd7f0c6e 0xe626782490072) (w 0x13a02ac63116b9 0x241c58589411372 0x1c5c38d871f038a 0x179402a8a9d0486))))) (q (q (q (q (w 0x235a01cc039099e 0x1f40ca404f82e2 0x65432b803e80ab 0x16c036807d0096) (w 0xfe00a809d0152 0x198c22786930139 0x2fdc00d404b8c82 0x1c8450487851282)) (q (w 0x19bc3e487c30f8e 0xd8c2b88c2b08e6 0x13c0b2888b10c2 0x133c01e88ed02be) (w 0x27200dc6290006 0x10201ec693025e 0x16c01640418ade 0xb6331803d03b6))) (q (q (w 0x2d0c02b82e7015d 0x133c2e08253007e 0xc145868636809f 0x15c05782e70072) (w 0x1fd4129803f0bca 0x133c02788b710e2 0x113c00a809f0012 0xc331803d005a)) (q (w 0x20401b402d8096 0x68c0ef8018806f 0xdac2378cf3006e 0x1f543b380770a0a) (w 0x237450f83d5066e 0x71c05f800f0082 0x222c05d84cf03b6 0x221c2b78009165a)))) (q (q (q (w 0xc214804306c6 0x1cda007c015005a 0x15bc00780a9143e 0x10a4021888706c6) (w 0x540168003099e 0x76c0e3861e801f 0x198c00786410d26 0x3e016800f0036)) (q (w 0xc140cc80cf0e2d 0x2bc72b82e7055e 0x94c054805b00ae 0x24451856f04e2) (w 0x3c00188a11152 0x113c01f4019802a 0xc45482710032 0xd46dc4019801e))) (q (q (w 0x644db89071692 0x24451856f0b82 0x3c054805b1142 0x1ebc5e3401b802a) (w 0x3c45080190036 0xb9c2cd4019802a 0x2a403c82ab038e 0x219c5a4819900b6)) (q (w 0x10a406086630d26 0x228c2b785c1009a 0xc00c88850012 0xe00a800f1142) (w 0x53c2738445003d 0x5402a8048801f 0xaac01080168033 0x2a402d8009011a)))))) (q (q (q (q (q (w 0x4cc348809c802f 0x22b200dc003088e 0xc2238009000a 0x1600a820904a6) (w 0x10ea00fc0450411 0x3bc00781cb1782 0x168400f801d09ce 0x111c00d8209000a)) (q (w 0x1600184ff0012 0xb9c534400f8026 0x2d240cc82ab0027 0x2d42e0856f10ce) (w 0x76c00786290b42 0x5402d8005112a 0x3c09e80b48037 0x1444a801b04a6))) (q (q (w 0x26145e34005802a 0x188c0b3856d0a72 0x2c21380a50632 0xc22684ad00a6) (w 0x3e04287928017 0xc27f8d6f0185 0x454001401b8152 0x1c6c4e5806c8007)) (q (w 0xa449189dd0156 0x6640d980e5004a 0xb9c032808d0556 0x2402d8573138e) (w 0xc12986410152 0x4c00b401d8036 0x18a432080a90016 0x7445685a10006)))) (q (q (q (w 0x2e00a801b0012 0x1684005800f1111 0x740f28871115a 0xc00d8009000a) (w 0xce40494003802a 0x21c4f04005899a 0xbdc008400b804a 0x2a007c1db00b6)) (q (w 0x6c4030400b8046 0xaac028888d016e 0x22c00581a7055e 0x3c0ed805b0056) (w 0x20dc2d587688017 0x109c0f7836e8023 0xc0064013862e 0x18c04b80c4801b))) (q (q (w 0x3e00781db00d6 0x1de4219802f0a69 0x14079864b0f6a 0xec00787ed01ea) (w 0x15bc2d082091106 0x222444588870a4a 0x3404c800b111e 0x6e00a80090a52)) (q (w 0x71c000869300f1 0x162000c0030412 0x14d455282050dc2 0xc744a5877908b6) (w 0x4940ba83d70f6a 0x15bc474864b0dd2 0x1fbc2d080110a4a 0x219444a8899112e))))) (q (q (q (q (w 0x26407a82090086 0x13fc2078001001e 0x4600a80090036 0x188435e802700f5) (w 0x1ee437b80331a76 0x27ac09280f30ed2 0x554002893b1352 0x21b445788ad0fe6)) (q (w 0x103c04c80f50012 0x192a002c0150086 0x168409c89a90f72 0x10c0088005003b) (w 0x26400780f50412 0x6c20784ff0002 0x2c6b488848003 0x2429481db001a))) (q (q (w 0x22aa005c0150002 0x360018001022a 0x35a43f880cb000d 0x3c005805b03b6) (w 0x400680990186 0x55c0178cb88003 0x4a003c5a10866 0x14c04580190656)) (q (w 0x2a5a005c00100b6 0x24456400d80be 0x5400085750ae6 0x2040188560801f) (w 0x2a404e80630d26 0xc12981f9089e 0xbe400b40118002 0x4422780a90016)))) (q (q (q (w 0x2e00880990002 0x30f404880070201 0x1e6c4a08bff1b82 0x26dc3bb8a1b1616) (w 0x1c6c38e871f11ca 0xec00787170e32 0x5400085a10112 0x2a42a0400793ba)) (q (w 0x22d2008c00b0266 0x28c45e887f02d6 0x44005844b0012 0x2e00a80010006) (w 0xc00580991121 0x44003888e8023 0x221c4458253110a 0x54000800b10c2))) (q (q (w 0x8ec3198112800f 0x223a008c0150a52 0x35a402e801102d6 0x2400381cd0216) (w 0x22441b1888710c2 0xc00a80010016 0x3a2005c40f000f 0x18b46e9859d03a6)) (q (w 0x239c50d879b056a 0x1c6438d871d0eee 0x429285a1001e 0x403489dd000e) (w 0x10a404488aa8023 0x4e00180150002 0x403681670019 0x36240b58132801b)))))))) (q (q (q (q (w 0x22d445e80130152 0x54000800910fe 0x2a461c40138006 0x4d2009c01300b6) (w 0x1cc155806b045a 0x24e43ed802900fe 0xf541f0803305f2 0x16c0548047000a)) (q (w 0x22bc45a88a1112a 0x1c00a80130086 0x222002c0030002 0x11fc00e8001002a) (w 0x5e00380130086 0x5aa00cc0ad0065 0x10c002801710d2 0x1600380010026))) (q (q (w 0x63c00680190fe9 0x22b445e800f0b42 0x10c00480051146 0xc00380010026) (w 0x28c45a4005802a 0x3e00a8003000a 0x400981cb0085 0x26c19a4017800e)) (q (w 0x5b400887e307e2 0x1ff405380ad0156 0x16c054800d002e 0x4c021887f0b42) (w 0x14228800f0ae2 0x400180150016 0x1422880a3000e 0x22f40548d688003)))) (w 0xc00280090002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h30 h32 h44 h56 h58 h59 h64 h79 h91 h100 h120 h122 h123 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3982,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1079 21),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2342,(R Z3258 u123 123)⟩,⟨(R u79 Z645 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2437,Z3543⟩,⟨Z922,(R u101 Z1894 101),(R u124 Z2682 124),Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),(R Z2166 u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,(R u91 Z1373 91),Z2359,Z3323⟩,⟨Z710,(R Z1735 u36 36),Z2487,Z3619⟩,⟨(R Z960 u27 27),(R u101 Z1933 101),(R u56 Z2764 56),Z3833⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,Z1182,(R u100 Z2251 100),Z3158⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),Z2378,Z3380⟩,⟨(R u79 Z771 79),(R u100 Z1796 100),Z2586,Z3696⟩,⟨Z1008,(R u101 Z1985 101),(R u56 Z2811 56),Z3882⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R (R Z1233 u96 96) u120 120),(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨(R u12 Z521 12),(R Z1549 u96 96),(R u79 Z2412 79),Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),Z2636,Z3749⟩,⟨(R u21 Z1045 21),(R u56 Z2031 56),(R u56 Z2862 56),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1086 21),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1325,Z2346,(R Z3263 u123 123)⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3566⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u100 Z2689 100),Z3791⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1144 21),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R u91 Z1384 91),Z2366,Z3328⟩,⟨Z718,(R u100 Z1752 100),Z2537,Z3639⟩,⟨(R u91 Z971 91),(R u101 Z1939 101),(R u56 Z2768 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1193 32),(R u124 (R u100 Z2257 100) 124),(R (R Z3183 u30 30) u58 58)⟩,⟨Z495,(R u85 Z1490 85),Z2383,Z3428⟩,⟨(R u79 Z775 79),(R u100 Z1800 100),(R Z2592 u122 122),Z3712⟩,⟨(R Z1015 u28 28),(R u101 Z1995 101),(R u56 Z2815 56),Z3886⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4085,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3227⟩,⟨(R u91 Z554 91),(R u32 Z1557 32),Z2416,Z3506⟩,⟨Z894,(R u100 Z1866 100),(R Z2644 u123 123),Z3759⟩,⟨(R u85 Z1060 85),Z2046,(R u56 Z2869 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4123,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1336 u122 122),Z2350,(R u124 Z3302 124)⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R u101 (R u65 Z1692 65) 101),Z2470,Z3608⟩,⟨Z930,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R u91 Z1392 91) u123 123),Z2370,Z3337⟩,⟨Z723,Z1757,Z2560,Z3651⟩,⟨(R u91 Z982 91),Z1958,Z2796,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1199 32),(R u124 (R u100 Z2266 100) 124),Z3188⟩,⟨Z505,Z1533,Z2390,Z3436⟩,⟨(R u79 Z812 79),Z1817,Z2606,Z3718⟩,⟨Z1019,(R u101 Z2000 101),Z2849,Z3904⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,(R u121 Z1271 121),Z2330,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u91 Z558 91),(R u91 Z1592 91),(R u79 Z2421 79),Z3512⟩,⟨Z899,(R u100 Z1870 100),Z2651,Z3763⟩,⟨(R u85 Z1065 85),(R u100 Z2055 100),(R u56 Z2878 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u124 Z3096 124)⟩,⟨⟨(R Z379 u16 16),Z4127,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1340 u122 122),Z2354,Z3319⟩,⟨Z705,Z1712,Z2482,Z3615⟩,⟨Z936,(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 (R u91 Z1429 91) 124),Z2374,Z3357⟩,⟨(R u79 Z757 79),Z1782,(R Z2567 u58 58),Z3666⟩,⟨Z992,(R u37 Z1969 37),(R Z2800 u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u37 Z2284 37),(R Z3205 u122 122)⟩,⟨(R Z509 u76 76),Z1545,(R Z2406 u15 15),Z3452⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1848 100),(R Z2619 u59 59),Z3724⟩,⟨Z1038,Z2020,(R Z2853 u120 120),Z3909⟩⟩,⟨⟨⟨Z258,Z4094,Z258,Z258⟩,Z1288,Z2336,Z3245⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u91 (R u79 Z1598 79) 91),(R u79 Z2427 79),Z3521⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u124 Z2675 124),Z3778⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),(R (R u56 Z2884 56) u64 64),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,Z1317,Z2343,(R Z3259 u123 123)⟩,⟨(R u79 Z647 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3559⟩,⟨Z923,(R u101 Z1895 101),(R u100 Z2683 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R Z2167 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R u91 Z1375 91),Z2361,Z3325⟩,⟨Z714,(R u100 Z1749 100),Z2488,Z3620⟩,⟨(R u91 Z967 91),(R u101 Z1934 101),(R u56 Z2765 56),Z3835⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u32 Z1187 32),(R u124 Z2252 124),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R u85 Z1478 85),Z2380,Z3399⟩,⟨(R u79 Z772 79),(R u100 Z1797 100),(R Z2588 u122 122),Z3707⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),(R u56 Z2812 56),Z3883⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4082,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2313 101),Z3211⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1550 u96 96),Z2413,Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1856 100),Z2639,Z3752⟩,⟨(R u21 Z1046 21),(R Z2033 u36 36),(R u56 Z2863 56),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3991,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z334 79),Z4118,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1326,Z2347,(R u124 Z3291 124)⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3568⟩,⟨Z927,Z1905,(R u124 (R u100 Z2693 100) 124),Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1154,Z2188,(R u57 Z3111 57)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,(R (R u91 Z1389 91) u123 123),Z2367,Z3331⟩,⟨Z719,(R u100 Z1753 100),Z2541,Z3644⟩,⟨Z972,(R u101 Z1940 101),Z2770,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1195 56),(R u100 Z2260 100),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z502,(R u85 Z1493 85),Z2385,Z3432⟩,⟨(R u79 Z776 79),(R u100 Z1801 100),(R Z2593 u122 122),Z3713⟩,⟨Z1016,(R u101 Z1996 101),(R u56 Z2816 56),Z3899⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4086,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1256 u27 27),(R u101 Z2322 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1562 32),(R u79 Z2417 79),Z3508⟩,⟨Z896,(R u100 Z1867 100),(R Z2645 u123 123),Z3760⟩,⟨(R u85 Z1061 85),(R u100 Z2048 100),(R u56 Z2871 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R Z1337 u122 122),Z2351,(R (R Z3314 u96 96) u120 120)⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),Z2472,Z3610⟩,⟨Z931,(R u37 Z1909 37),(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u91 Z1393 91) u123 123),Z2371,Z3339⟩,⟨(R u79 Z751 79),Z1758,(R Z2562 u58 58),Z3661⟩,⟨Z985,(R u37 Z1959 37),Z2797,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2276,Z3198⟩,⟨(R Z506 u76 76),Z1536,Z2394,Z3437⟩,⟨Z818,(R u100 Z1845 100),(R Z2615 u59 59),Z3719⟩,⟨Z1022,Z2009,Z2850,Z3905⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4090,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2332,Z3239⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R u79 Z1595 79),(R u79 Z2424 79),Z3515⟩,⟨Z900,(R u37 Z1873 37),(R u56 Z2654 56),Z3764⟩,⟨(R u85 Z1066 85),(R Z2061 u120 120),(R (R u56 Z2880 56) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,Z2145,(R u124 Z3097 124)⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u91 Z1368 91),Z2355,Z3320⟩,⟨Z706,Z1729,Z2483,Z3616⟩,⟨Z943,(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101),Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u124 Z1435 124),Z2375,Z3359⟩,⟨(R u79 Z760 79),Z1785,Z2579,Z3668⟩,⟨Z995,(R u37 Z1970 37),(R Z2802 u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨(R Z511 u76 76),Z1546,(R Z2408 u15 15),Z3454⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1849 100),(R Z2620 u59 59),Z3742⟩,⟨Z1039,(R u56 Z2021 56),(R Z2854 u120 120),Z3910⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4099,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3246⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u79 Z1599 79),(R u79 Z2428 79),Z3522⟩,⟨Z906,(R u101 Z1889 101),(R u100 Z2676 100),Z3780⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R (R u56 Z2885 56) u64 64),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1082 21),(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,Z1319,Z2344,(R Z3260 u123 123)⟩,⟨(R u79 Z648 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3563⟩,⟨Z924,(R u101 Z1898 101),(R u124 (R u100 Z2687 100) 124),Z3787⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),(R Z2168 u122 122),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u91 Z1379 91),Z2362,Z3326⟩,⟨Z716,(R u100 Z1750 100),(R u57 Z2490 57),Z3632⟩,⟨Z969,(R u101 Z1936 101),(R u56 Z2766 56),Z3837⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1189 56),(R u100 Z2254 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z491,Z4161,Z491,Z491⟩,(R u85 Z1482 85),Z2381,Z3424⟩,⟨(R u79 Z773 79),(R u100 Z1798 100),(R Z2589 u122 122),Z3708⟩,⟨(R Z1011 u28 28),(R u101 Z1987 101),(R u56 Z2813 56),Z3884⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4083,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1235,(R u101 Z2316 101),Z3225⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1552 u96 96),Z2414,Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1859 100),(R Z2641 u123 123),Z3756⟩,⟨(R u21 Z1057 21),(R u100 Z2042 100),(R u56 Z2865 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3992,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1104 85),Z2112,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z335 79),Z4119,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1328,Z2348,Z3293⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z2464,Z3569⟩,⟨Z928,(R u37 Z1906 37),Z2700,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u91 Z1390 91) u123 123),Z2368,Z3333⟩,⟨Z720,(R u100 Z1754 100),Z2551,Z3645⟩,⟨(R u91 Z979 91),(R u101 Z1941 101),Z2771,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),(R u124 Z2261 124),Z3186⟩,⟨Z503,Z1496,Z2387,Z3433⟩,⟨(R u79 Z805 79),Z1809,Z2594,Z3715⟩,⟨Z1017,(R u101 Z1997 101),Z2823,Z3900⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4087,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 (R u91 Z1265 91) 121),Z2325,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z556 79),(R (R Z1579 u15 15) u27 27),(R u79 Z2418 79),Z3509⟩,⟨Z897,(R u100 Z1868 100),Z2647,Z3761⟩,⟨(R u85 Z1062 85),(R u100 Z2050 100),(R u56 Z2872 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z365,Z4125,Z365,Z365⟩,(R Z1338 u122 122),Z2352,Z3317⟩,⟨Z702,(R u101 (R u65 Z1703 65) 101),Z2475,Z3613⟩,⟨Z932,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R Z2217 u123 123),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1422 91),Z2372,Z3341⟩,⟨(R u79 Z755 79),Z1763,(R Z2563 u58 58),Z3663⟩,⟨Z989,(R u37 Z1960 37),Z2798,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1201 56),(R u37 Z2278 37),Z3199⟩,⟨(R Z507 u76 76),Z1543,Z2399,Z3439⟩,⟨Z830,(R u100 Z1846 100),(R Z2616 u59 59),Z3721⟩,⟨Z1036,Z2011,Z2851,Z3907⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4092,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 (R u91 Z1277 91) 121),Z2333,Z3240⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u91 (R u79 Z1596 79) 91),Z2425,Z3517⟩,⟨Z901,(R u37 Z1875 37),(R u56 Z2660 56),Z3775⟩,⟨(R u85 Z1068 85),Z2064,(R (R u56 Z2881 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2152,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z392,Z4131,Z392,Z392⟩,(R u91 Z1369 91),Z2356,Z3321⟩,⟨Z708,Z1732,Z2484,Z3617⟩,⟨Z946,(R u37 Z1914 37),(R u101 (R u85 Z2746 85) 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R Z2222 u123 123),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z2376,Z3372⟩,⟨(R u79 Z762 79),(R Z1787 u36 36),Z2580,Z3670⟩,⟨Z1001,(R u37 Z1971 37),(R Z2803 u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2291 37),(R Z3207 u122 122)⟩,⟨Z512,(R Z1547 u96 96),Z2409,Z3456⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1850 100),Z2626,Z3746⟩,⟨Z1040,(R u56 Z2025 56),(R Z2855 u120 120),Z3911⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4100,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2340,Z3247⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2429,Z3524⟩,⟨Z920,(R u101 Z1890 101),Z2677,Z3782⟩,⟨Z1076,(R u57 Z2076 57),(R u57 Z2923 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3989,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1083 21),(R u121 Z2102 121),(R u57 Z2928 57)⟩,⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1320,Z2345,(R Z3262 u123 123)⟩,⟨Z651,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3564⟩,⟨Z925,(R u101 Z1901 101),(R u124 Z2688 124),Z3789⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u21 Z1142 21),(R Z2169 u122 122),Z3105⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R u91 Z1381 91),Z2365,Z3327⟩,⟨Z717,(R u100 Z1751 100),(R u121 Z2516 121),Z3635⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),(R u56 Z2767 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u124 Z2255 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,(R u85 Z1488 85),Z2382,Z3427⟩,⟨(R u79 Z774 79),(R u100 Z1799 100),(R Z2591 u122 122),Z3710⟩,⟨(R Z1014 u28 28),(R u101 Z1988 101),(R u56 Z2814 56),Z3885⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4084,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3226⟩,⟨(R u79 Z551 79),Z1553,(R u79 Z2415 79),Z3501⟩,⟨Z883,(R u100 Z1865 100),(R Z2642 u123 123),Z3758⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),(R u56 Z2866 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3995,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1106 85),Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z344 79),Z4122,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1331,Z2349,(R u124 Z3296 124)⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R u37 (R u1 Z1678 1) 37),Z2469,Z3570⟩,⟨Z929,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R (R Z2193 u44 44) u59 59),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u91 Z1391 91) u123 123),Z2369,Z3335⟩,⟨Z721,Z1755,Z2557,Z3649⟩,⟨(R u91 Z980 91),Z1957,Z2778,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u124 (R u100 Z2263 100) 124),Z3187⟩,⟨Z504,Z1532,Z2388,Z3434⟩,⟨(R u79 Z807 79),Z1811,Z2600,Z3716⟩,⟨Z1018,(R u101 Z1998 101),Z2824,Z3901⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4088,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1268 121),Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z1591 79) 91),Z2420,Z3510⟩,⟨Z898,(R u100 Z1869 100),(R u56 Z2648 56),Z3762⟩,⟨(R u85 Z1064 85),Z2052,(R u56 Z2875 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R (R Z2142 u10 10) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R Z1339 u122 122),Z2353,Z3318⟩,⟨Z703,(R u101 (R u65 Z1704 65) 101),Z2477,Z3614⟩,⟨Z933,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4021,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R Z2219 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 (R u91 Z1424 91) 124),Z2373,Z3351⟩,⟨(R u79 Z756 79),Z1765,(R Z2565 u58 58),Z3665⟩,⟨Z990,(R u37 Z1961 37),Z2799,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2281 37),Z3200⟩,⟨(R Z508 u76 76),Z1544,(R Z2404 u15 15),Z3447⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1847 100),(R Z2618 u59 59),Z3722⟩,⟨Z1037,(R u56 Z2019 56),Z2852,Z3908⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4093,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 Z1280 121),Z2335,Z3241⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u91 Z1597 91),(R u79 Z2426 79),Z3519⟩,⟨Z903,(R u37 Z1879 37),(R (R Z2671 u36 36) u60 60),Z3776⟩,⟨(R u85 Z1069 85),(R u57 Z2067 57),(R (R u56 Z2883 56) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R Z2164 u122 122),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R u91 Z1372 91),Z2358,Z3322⟩,⟨Z709,(R Z1734 u36 36),Z2486,Z3618⟩,⟨(R Z957 u27 27),(R u101 Z1932 101),Z2753,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,Z2250,Z3155⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1461 21),Z2377,Z3378⟩,⟨(R u79 Z770 79),(R Z1788 u36 36),Z2583,Z3689⟩,⟨Z1005,(R u37 Z1972 37),Z2806,Z3881⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨(R u12 Z516 12),(R Z1548 u96 96),Z2411,Z3458⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1853 100),Z2630,Z3747⟩,⟨Z1041,Z2026,(R Z2856 u120 120),Z3912⟩⟩,⟨⟨⟨Z284,Z4101,Z284,Z284⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2341,Z3252⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2435,Z3525⟩,⟨Z921,(R u101 Z1891 101),(R u124 (R u100 Z2681 100) 124),Z3783⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R u57 Z2924 57),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
