import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2743594 : Store4 := (node (node (node (node (node (lf 155653) (lf 1532067) (lf 13893165199) (lf 141304224719069)) (node (lf 95117487743109) (lf 12550840499) (lf 14832853147) (lf 3326251)) (node (lf 14563860617) (lf 1564735) (lf 141302345474257) (lf 15302156388)) (node (lf 125905424130181) (lf 15503843527) (lf 16980484301) (lf 14362173526))) (node (node (lf 1409359877) (lf 12684992653) (lf 14027432081) (lf 9445881521099197104318)) (node (lf 114908697043081) (lf 9002857885867424645268) (lf 14832853205) (lf 3342667)) (node (lf 14698111123) (lf 1144019871287689390) (lf 9003074085041039229124) (lf 123156577386536)) (node (lf 6912532487) (lf 14564335813) (lf 17114718383) (lf 15772467302))) (node (node (lf 1543577607) (lf 12819226791) (lf 121510330671253) (lf 3195139)) (node (lf 46732801122309) (lf 12819325107) (lf 53332690001999) (lf 3252619)) (node (lf 14966841495) (lf 141300197728433) (lf 9076843046387410583718) (lf 138550545711156)) (node (lf 468400752277372964) (lf 1794243) (lf 2023669) (lf 468400752277372964))) (node (node (lf 22541129293829) (lf 97318524493969) (lf 1108007568553853078) (lf 3293463)) (node (lf 12147925125) (lf 12953559227) (lf 140202699612375) (lf 139647641436176)) (node (lf 1351717) (lf 14295867589) (lf 1908905) (lf 15436636262)) (node (lf 6789194545579406164104) (lf 14832738445) (lf 16443416757) (lf 6789194545579406164104)))) (node (node (node (lf 286739) (lf 3288703013) (lf 8781650092566125265038) (lf 9445872513899808129212)) (node (lf 11610988677) (lf 33538661720085) (lf 53332555817045) (lf 3244351)) (node (lf 118757323341960) (lf 8523358271) (lf 1153045214564942032) (lf 1925155)) (node (lf 125906229436549) (lf 127008023109831) (lf 130307497500845) (lf 125359358771296))) (node (node (lf 4630683653) (lf 3288719399) (lf 15101206673) (lf 141304359002337)) (node (lf 936845489248256136) (lf 311318) (lf 15101305045) (lf 3277139)) (node (lf 14832328845) (lf 35738356162593) (lf 9003074083391570215076) (lf 15771959336)) (node (lf 127004935774343) (lf 1044949476048404616) (lf 9372022478413690945710) (lf 16913358972))) (node (node (lf 4765048839) (lf 16040583343) (lf 1098997070629994644) (lf 3293443)) (node (lf 1220755) (lf 1548349) (lf 69825364418639) (lf 10939924496)) (node (lf 122058542629006) (lf 1153027620231151800) (lf 7047274597) (lf 117660629778496)) (node (lf 97318121824421) (lf 6241787981) (lf 2056439) (lf 97318121824421))) (node (node (lf 11342520455) (lf 11879702673) (lf 15101272279) (lf 3326241)) (node (lf 1237015) (lf 16980091067) (lf 14967038159) (lf 12080930868)) (node (lf 29139809902597) (lf 14295801989) (lf 1941739) (lf 17047249022)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 17114833147) (lf 8560118009301034123400)))) (node (node (node (lf 1335429) (lf 7315234853) (lf 1513254010252525584) (lf 69826438225983)) (node (lf 9731956871) (lf 99517816152213) (lf 68725987057749) (lf 3293509)) (node (lf 118759605043336) (lf 11732696719620923932718) (lf 1876069) (lf 16912769148)) (node (lf 8412526040113556504708) (lf 14027382981) (lf 69826438291535) (lf 138553498501216))) (node (node (lf 13221568645) (lf 3154436111) (lf 745557) (lf 141304358772929)) (node (lf 172051) (lf 12416622761) (lf 139103053717709) (lf 3342687)) (node (lf 103364428988556) (lf 292768064666468384) (lf 60480119693382) (lf 13087703092)) (node (lf 1035923583015338118) (lf 1486246157188972620) (lf 17248886961) (lf 1035923583015338118))) (node (node (lf 13355786375) (lf 35737416622121) (lf 52232641372183) (lf 3178761)) (node (lf 14295408787) (lf 35738221977645) (lf 140202833862875) (lf 13087408144)) (node (lf 158336117121040) (lf 1614019) (lf 15638257893) (lf 12885778496)) (node (lf 97318121824393) (lf 7315628109) (lf 2056371) (lf 97318121824393))) (node (node (lf 9731907717) (lf 106114751766673) (lf 15101272277) (lf 3211559)) (node (lf 1237139) (lf 12953559213) (lf 1843297) (lf 1597603)) (node (lf 55528894275589) (lf 125908377182341) (lf 1941613) (lf 126458065109076)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 17114816699) (lf 10994736881380318609442)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 15101206735) (lf 69826371108926)) (node (lf 13892968591) (lf 9002857885867424759972) (lf 123709890978005) (lf 3195211)) (node (lf 12550627475) (lf 140200686117039) (lf 57181383196708) (lf 105564391079976)) (node (lf 2751782919) (lf 15638077639) (lf 17114718439) (lf 15772450916))) (node (node (lf 13221666949) (lf 4058562945784431820814) (lf 1522266157846528018) (lf 17248821441)) (node (lf 10403111059) (lf 4228358203) (lf 9298167940976811344076) (lf 3211631)) (node (lf 120958896734348) (lf 106115691389105) (lf 135805189808295) (lf 125356405981236)) (node (lf 57727112241189) (lf 1925325) (lf 1071986469257216176) (lf 57727112241189))) (node (node (lf 13355901063) (lf 35737416605713) (lf 999917878962077846) (lf 3277077)) (node (lf 1745045) (lf 11658630518499585720364) (lf 15101321431) (lf 125353990062096)) (node (lf 1351843) (lf 55531042086981) (lf 15638257833) (lf 14228676692)) (node (lf 128104984289445) (lf 14832738501) (lf 16980549845) (lf 128104984289445))) (node (node (lf 1187977) (lf 12953460905) (lf 6376104027) (lf 3195179)) (node (lf 14429642887) (lf 139100905971885) (lf 53332622835744) (lf 14362632278)) (node (lf 95119098552453) (lf 56630151012359) (lf 13429788191944845393964) (lf 139652204838996)) (node (lf 1925293) (lf 16040730831) (lf 8389492828) (lf 1925293))))) (node (node (node (node (lf 286725) (lf 1925307) (lf 16040845519) (lf 9445872513900345131228)) (node (lf 112709673787525) (lf 12148170899) (lf 14967070875) (lf 3211569)) (node (lf 12416360585) (lf 4362592315) (lf 9445746397716005191888) (lf 15435874339)) (node (lf 99517413499013) (lf 15503909063) (lf 16980484269) (lf 15772336214))) (node (node (lf 2483101701) (lf 15906349229) (lf 15101206733) (lf 9445881518900173848766)) (node (lf 792713258540826760) (lf 4228177943) (lf 16980353243) (lf 3178833)) (node (lf 14698373275) (lf 1581121) (lf 9003074085041039229092) (lf 125355600674856)) (node (lf 88859811084653856798556166) (lf 14027366537) (lf 16040714415) (lf 138553901154406))) (node (node (lf 2617319431) (lf 11745419407) (lf 1098999269854716100) (lf 3227907)) (node (lf 1243022085866012676) (lf 12819325083) (lf 69825498701911) (lf 3187075)) (node (lf 104463940632718) (lf 141300197695665) (lf 9076870068535266164902) (lf 139650057355316)) (node (lf 468396903785332744) (lf 1925339) (lf 2056437) (lf 468396903785332744))) (node (node (lf 1188959098322862084) (lf 11879702697) (lf 123709622509781) (lf 3326231)) (node (lf 14295408773) (lf 139101174472891) (lf 14967070935) (lf 11274616867)) (node (lf 29140078370853) (lf 15369609413) (lf 1925227) (lf 1597547)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 17114783975) (lf 8560118009301034123428)))) (node (node (node (lf 1161947396767268868) (lf 4094042157) (lf 1712209) (lf 9335178535360133824700)) (node (lf 13758472325) (lf 4026966052) (lf 68725987057755) (lf 3277119)) (node (lf 118759605059732) (lf 69823350956079) (lf 1153045214564909264) (lf 1335403)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 139104127393965) (lf 126458870415456))) (node (node (lf 4630814725) (lf 4228259887) (lf 1712273) (lf 141304359002305)) (node (lf 936845489248239752) (lf 4161060886) (lf 139103322218701) (lf 3178845)) (node (lf 12684796045) (lf 35738221944865) (lf 9003074085041038983332) (lf 138549740404776)) (node (lf 783718705347707014) (lf 1044953874094915720) (lf 16040960209) (lf 17046683755))) (node (node (lf 9597689991) (lf 16040452239) (lf 1098999269653250196) (lf 3318163)) (node (lf 12147925139) (lf 35738222026805) (lf 12913153249393756520526) (lf 92368640737296)) (node (lf 122058542596238) (lf 1153027620231151792) (lf 57731273498665) (lf 123158187999296)) (node (lf 101716168335525) (lf 7315529805) (lf 2023651) (lf 101716168335525))) (node (node (lf 1122439) (lf 106114751766697) (lf 15101272279) (lf 3178789)) (node (lf 5838659603) (lf 106115557138605) (lf 17114587351) (lf 12885426211)) (node (lf 55528894308389) (lf 15369543813) (lf 1958123) (lf 117661971955796)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 16980599003) (lf 8560118009301034107016)))) (node (node (node (lf 1597573) (lf 7315365933) (lf 15101206735) (lf 8523726942)) (node (lf 11745239183) (lf 103916265447589) (lf 68725987057741) (lf 3211591)) (node (lf 1269907) (lf 12953575611) (lf 59930162274341) (lf 17046683683)) (node (lf 1368103) (lf 14564253893) (lf 69826438291503) (lf 139653010145376))) (node (node (lf 11074117765) (lf 7449468967) (lf 696339) (lf 17249050849)) (node (lf 188435) (lf 12953526441) (lf 14832804045) (lf 3178861)) (node (lf 120956615032972) (lf 35738289045536) (lf 60480119693350) (lf 116560312827956)) (node (lf 1384489) (lf 1695949) (lf 17248690353) (lf 1384489))) (node (node (lf 11208351879) (lf 26941189333009) (lf 51682885550102) (lf 3326217)) (node (lf 117110136283283) (lf 68723839311925) (lf 15101321435) (lf 116557896908816)) (node (lf 1335331) (lf 1630403) (lf 15638257893) (lf 15772155968)) (node (lf 128104984289447) (lf 14027432133) (lf 1859763) (lf 128104984289447))) (node (node (lf 11342520453) (lf 12953460909) (lf 1777877) (lf 3227943)) (node (lf 14429642899) (lf 139101174472877) (lf 53332690051105) (lf 14227767331)) (node (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 68726792429645) (lf 14227955796)) (node (lf 1433773) (lf 7449862223) (lf 16846119099) (lf 1433773)))) (node (node (node (lf 1597587) (lf 12684992677) (lf 14027448465) (lf 9445881521099734106334)) (node (lf 927837190414786694) (lf 9002857885867424759956) (lf 139103322218715) (lf 3244363)) (node (lf 14698111123) (lf 17114341567) (lf 486445941139210276) (lf 13087604776)) (node (lf 6912548903) (lf 14027382921) (lf 16040911055) (lf 138553766936676))) (node (node (lf 13221798021) (lf 11879702695) (lf 1744981) (lf 1157564759124213952)) (node (lf 801725406134829203) (lf 12819341499) (lf 1826911) (lf 3244399)) (node (lf 12819062927) (lf 141300197744825) (lf 9076870068535266394310) (lf 126455917625396)) (node (lf 57727649128487) (lf 1695939) (lf 1153052362329948336) (lf 57727649128487))) (node (node (lf 13356032135) (lf 35737416572945) (lf 1108007568621101206) (lf 3293461)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 140202833862863) (lf 126453501706256)) (node (lf 1368227) (lf 55531042021381) (lf 1908965) (lf 14362894422)) (node (lf 101716168319113) (lf 15906480325) (lf 16980549813) (lf 101716168319113))) (node (node (lf 11342585993) (lf 11879653521) (lf 761947) (lf 3244331)) (node (lf 14429642899) (lf 16980091061) (lf 53332488618016) (lf 15033172003)) (node (lf 125905692598437) (lf 56630687883271) (lf 16980484325) (lf 123159664394326)) (node (lf 1433763) (lf 14027448463) (lf 8389492796) (lf 1433763))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 14966972559) (lf 9445872513900345131196)) (node (lf 11611021453) (lf 12550824083) (lf 1126021967399051418) (lf 3178813)) (node (lf 14564139157) (lf 69823350956091) (lf 1013431976714764496) (lf 15436374118)) (node (lf 125906229502117) (lf 14430036103) (lf 15906480301) (lf 138552827412566))) (node (node (lf 4630585349) (lf 15906218125) (lf 14027432081) (lf 9408965512754617893054)) (node (lf 936828446616682632) (lf 507942) (lf 123709890928845) (lf 3293521)) (node (lf 14832328853) (lf 35738356260913) (lf 8707908163813707907236) (lf 126455112319016)) (node (lf 96218610196615) (lf 1044953874766020804) (lf 140203773452495) (lf 139653412798566))) (node (node (lf 2617434119) (lf 16040452263) (lf 990910679573102740) (lf 3252619)) (node (lf 1243039678052057092) (lf 16845889723) (lf 69825498701903) (lf 3219847)) (node (lf 122056126677134) (lf 869299194305118384) (lf 9076870067985174806694) (lf 13087801408)) (node (lf 468400752277372936) (lf 1053962173398220994) (lf 2007267) (lf 468400752277372936))) (node (node (lf 9731907719) (lf 106114751783057) (lf 14564384981) (lf 3178785)) (node (lf 14295670933) (lf 12685107381) (lf 17114587355) (lf 11275624488)) (node (lf 24741763391493) (lf 13758931077) (lf 893035) (lf 1925315)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 17114783959) (lf 8560081976655523119240)))) (node (node (node (lf 1106053) (lf 7315267629) (lf 53331750412305) (lf 9445872510601273245884)) (node (lf 13758734477) (lf 4026966036) (lf 68725718605909) (lf 3350935)) (node (lf 972878684649324680) (lf 8523341883) (lf 1153045214430691536) (lf 1925283)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 9298226494919463764140) (lf 15033262176))) (node (node (lf 10000343173) (lf 7449485359) (lf 15101206673) (lf 17249067233)) (node (lf 1204243) (lf 106115288703145) (lf 15101305037) (lf 3211615)) (node (lf 14832279693) (lf 35738289143856) (lf 1892455) (lf 139649252048936)) (node (lf 1035923583082487970) (lf 1044953874766020744) (lf 17248919761) (lf 17047576702))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 1761367) (lf 3326211)) (node (lf 14295408787) (lf 68723839311931) (lf 12913288357382577635406) (lf 98965710602256)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 7047274537) (lf 125357211287616)) (node (lf 92919941079177) (lf 6241755205) (lf 2023603) (lf 92919941079177))) (node (node (lf 11342520455) (lf 97318390276241) (lf 1777879) (lf 3227941)) (node (lf 5838659591) (lf 12953559221) (lf 17114587343) (lf 12886237248)) (node (lf 55528088969221) (lf 117111747289221) (lf 1925347) (lf 123159530176596)) (node (lf 385059) (lf 7449747535) (lf 16980598971) (lf 385059)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 1712335) (lf 8523726910)) (node (lf 13892722831) (lf 103915996881045) (lf 68725718556749) (lf 3293511)) (node (lf 1532059) (lf 140200686117051) (lf 59380608049220) (lf 17046986878)) (node (lf 3154452519) (lf 13356277897) (lf 13503516619794991923246) (lf 126459138850916))) (node (node (lf 13221601413) (lf 4228243471) (lf 745559) (lf 17249050817)) (node (lf 10134659219) (lf 105565532881064) (lf 16980353237) (lf 3309933)) (node (lf 120958896783508) (lf 35738154827808) (lf 57181517430822) (lf 117659824472116)) (node (lf 26940786663461) (lf 1679555) (lf 1153052362330144976) (lf 26940786663461))) (node (node (lf 13355835527) (lf 35737416622097) (lf 122610110881991) (lf 3178773)) (node (lf 1220741) (lf 68723839311917) (lf 123710025162959) (lf 117657408552976)) (node (lf 303139) (lf 1859779) (lf 1908967) (lf 138551351017536)) (node (lf 101716705222821) (lf 14832771277) (lf 1126035163149254834) (lf 101716705222821))) (node (node (lf 1122437) (lf 11879686289) (lf 1843417) (lf 3309863)) (node (lf 1237127) (lf 16980123837) (lf 53332622934096) (lf 14228414548)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 68726792429613) (lf 15772319828)) (node (lf 1417379) (lf 14027448519) (lf 2072701) (lf 1417379)))) (node (node (node (lf 873787397950718084) (lf 11611185293) (lf 15101206733) (lf 9445881521099734106302)) (node (lf 1187857) (lf 9002839869819446395028) (lf 15101305051) (lf 3260747)) (node (lf 14698373275) (lf 17114325179) (lf 128108474179749) (lf 116559507521576)) (node (lf 56627600613383) (lf 15638143175) (lf 16040911023) (lf 139653278580836))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 6241820693) (lf 3162371)) (node (lf 1220629) (lf 12685107379) (lf 53332690034775) (lf 3285391)) (node (lf 14966546575) (lf 141300197744817) (lf 9076870068535266394278) (lf 12080472116)) (node (lf 57727649128485) (lf 1794255) (lf 1153052362061512880) (lf 57727649128485))) (node (node (lf 7305658333200028598407) (lf 11215841098488869093392) (lf 1108004270018969750) (lf 3211543)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 15101321423) (lf 15771762704)) (node (lf 1466531) (lf 1459212463857246212) (lf 15638241449) (lf 15033983072)) (node (lf 128105521160357) (lf 13758931085) (lf 16443547861) (lf 128105521160357))) (node (node (lf 1384585) (lf 12953460881) (lf 14967087323) (lf 3260715)) (node (lf 14429642887) (lf 16980091053) (lf 141302345490653) (lf 15033720928)) (node (lf 99517145063557) (lf 1468220762757849094) (lf 15906676941) (lf 125358687682646)) (node (lf 1532079) (lf 14966972615) (lf 8389361724) (lf 1532079))))) (node (node (node (node (lf 286727) (lf 1417261) (lf 16040714383) (lf 9445872513900345000124)) (node (lf 13758505101) (lf 1482805) (lf 1810525) (lf 3244349)) (node (lf 101165137297544) (lf 4362592303) (lf 1153045214564942040) (lf 876579)) (node (lf 125905692565637) (lf 15503777927) (lf 139104127590605) (lf 139652339056726))) (node (node (lf 2483200005) (lf 1433647) (lf 1843409) (lf 17249067261)) (node (lf 936845489248256140) (lf 507926) (lf 139103322218709) (lf 3162451)) (node (lf 12684845197) (lf 35738356260897) (lf 9003056068993060733092) (lf 11275165736)) (node (lf 127005338443943) (lf 972891882010476680) (lf 140203773452463) (lf 16912449643))) (node (node (lf 4764917767) (lf 12819226767) (lf 1098999269854716052) (lf 3260675)) (node (lf 10182981059645083369476) (lf 9224227824150620029082) (lf 69825364451415) (lf 9663963152)) (node (lf 122058542629014) (lf 9445602264933595545776) (lf 1908841) (lf 116561118134336)) (node (lf 468400752277356552) (lf 1679437) (lf 2007219) (lf 468400752277356552))) (node (node (lf 9731907719) (lf 12953460911) (lf 14564384981) (lf 3211553)) (node (lf 117110136283269) (lf 139100906021045) (lf 140202699579599) (lf 12080021539)) (node (lf 55528357437477) (lf 15369674949) (lf 909419) (lf 16913031292)) (node (lf 8560118005452542083208) (lf 1695823) (lf 16577781975) (lf 8560118005452542083208)))) (node (node (node (lf 1204357) (lf 4094009381) (lf 53331750395921) (lf 2089087)) (node (lf 918828891648401540) (lf 3557064724) (lf 53332555767885) (lf 3260741)) (node (lf 118759605059720) (lf 8523341871) (lf 15504023779) (lf 16912449571)) (node (lf 8412526037914533249156) (lf 8486466157489704943750) (lf 1957999) (lf 15772418144))) (node (node (lf 11074084997) (lf 4228243495) (lf 712789) (lf 17249067201)) (node (lf 1543675923) (lf 12953526453) (lf 16980386013) (lf 3318163)) (node (lf 14832607373) (lf 35738289143840) (lf 61029942616103) (lf 105565196386356)) (node (lf 8486285992611741450374) (lf 1044953874766004360) (lf 17248919729) (lf 139654889193596))) (node (node (lf 11208302727) (lf 1450033) (lf 6376054807) (lf 3350935)) (node (lf 12147925139) (lf 68723570860085) (lf 123710025195735) (lf 105562780467216)) (node (lf 158333969637392) (lf 1153027620096901296) (lf 7047258153) (lf 126456722931776)) (node (lf 101716705222823) (lf 7315497029) (lf 2056419) (lf 101716705222823))) (node (node (lf 9731907717) (lf 11879686313) (lf 15101272277) (lf 3309861)) (node (lf 1252047976952643590) (lf 139101174472885) (lf 9371954918371161194702) (lf 1597475)) (node (lf 55528894341157) (lf 125907840311429) (lf 2056427) (lf 125358553464916)) (node (lf 483375) (lf 6375989319) (lf 17114816731) (lf 483375)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 14027448465) (lf 8523595838)) (node (lf 13892706439) (lf 6936804533563976614036) (lf 12839366271999406669900) (lf 3162443)) (node (lf 1794203) (lf 12953575599) (lf 59380608049188) (lf 98967321215016)) (node (lf 56628003282983) (lf 14564335815) (lf 13503584176538449985582) (lf 15301697636))) (node (node (lf 11074183301) (lf 7449600047) (lf 712723) (lf 141304224555201)) (node (lf 10403094675) (lf 1531963) (lf 16980353229) (lf 3342701)) (node (lf 120958896783500) (lf 106115691421873) (lf 495453140528185382) (lf 123157382692916)) (node (lf 22542605918217) (lf 1794253) (lf 1153052362330144944) (lf 22542605918217))) (node (node (lf 11208417415) (lf 35737416605737) (lf 1108007568621101254) (lf 3227925)) (node (lf 1482901) (lf 68723570810925) (lf 140202833862871) (lf 123154966773776)) (node (lf 319523) (lf 1613893) (lf 15638257833) (lf 139650862661696)) (node (lf 97318121808009) (lf 15906513101) (lf 16980549861) (lf 97318121808009))) (node (node (lf 11342585993) (lf 106114751733905) (lf 1794139) (lf 3162411)) (node (lf 1761431) (lf 12685058221) (lf 53332622934048) (lf 14362001443)) (node (lf 99517413531813) (lf 56630687948871) (lf 13429720636300764741676) (lf 138552693194836)) (node (lf 1532077) (lf 14966989007) (lf 68726792364093) (lf 1532077)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 1712333) (lf 9445881521099733975230)) (node (lf 114908697059465) (lf 9002857884217955877012) (lf 139103053766869) (lf 3293515)) (node (lf 12550627475) (lf 17114325167) (lf 130307497435301) (lf 117659019165736)) (node (lf 6912598055) (lf 15637995657) (lf 17114718415) (lf 15435915366))) (node (node (lf 1105927) (lf 16040468655) (lf 50583239688212) (lf 3187075)) (node (lf 46732801122323) (lf 12685107355) (lf 69825498701915) (lf 3342703)) (node (lf 12819030159) (lf 141300197728441) (lf 8781695141208057757862) (lf 15772057652)) (node (lf 216195324652584968) (lf 1925327) (lf 1153051262549885104) (lf 216195324652584968))) (node (node (lf 1122313) (lf 106114751783081) (lf 9076798002144061472918) (lf 3277079)) (node (lf 14295670933) (lf 106115557187765) (lf 17114603743) (lf 138548129792016)) (node (lf 1859747) (lf 1459221259950268420) (lf 15638241449) (lf 15302418532)) (node (lf 101716705222793) (lf 15906611405) (lf 16443547829) (lf 101716705222793))) (node (node (lf 9731940485) (lf 7084346957107568115856) (lf 16846135515) (lf 3309867)) (node (lf 12416376969) (lf 9298023808194401697964) (lf 123709890961617) (lf 15301640227)) (node (lf 125906229469349) (lf 14430101703) (lf 15906676909) (lf 126458199326806)) (node (lf 1925295) (lf 16040714439) (lf 68726725247036) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa5e14b85c70541 0x4c2150c0e102fa 0x8123d8c21b043a 0x23a18ac3150632) (w 0x170c30443dd87ba 0xabc14d46098c1a 0x14aa3d9c2ed0c1b 0x26a292c5250b8a)) (q (w 0x174c29e452b8496 0x134c1e247b58b9a 0x17a430147b789ba 0x179422d47b98bb2) (w 0x4c23dec0f70f77 0x723dfc113019e 0x11623e0c0f101ea 0x11223e1c4d506fe))) (q (q (w 0x1ce23e2c0e706d2 0x1c623e3c7410af6 0x8123e4c2b1055e 0x1cca3e5c313062e) (w 0x18ac30347cd88e6 0x37c22347cf8bd2 0x1f4e2d0824c8fa3 0x8123eac6c50d31)) (q (w 0x11cc3b647d7863e 0x11b43bd47d988ea 0x15ec29047db88ea 0x1f7e23987468fbb) (w 0x110a3f0c38308b9 0x17a430247e386c2 0x13ac1c2845e8fcb 0x17843e8445f8bca)))) (q (q (q (w 0x5fc3cc82048fcf 0x11623f4c15902ee 0xc2430b47eb870a 0x1fbe2e6829a8fdb) (w 0x41a3f8c65d01dd 0x9ac10247f381ae 0x8d411882a48feb 0x8d61b084448463)) (q (w 0x11623fbc4270a19 0x192c33047f989d6 0x1cbc15987168c97 0x1abc34f46618f92) (w 0x1fee0f883b10cfe 0x34c3fec2830535 0x1ffe1c2801c81a7 0xd32400c177052d))) (q (q (w 0x193c34048038636 0xc6c0a5468183e2 0xbec2ed8606900b 0x1ef627587bc900f) (w 0x202638f82b10e69 0x202e06b80d90e65 0x20361d583d30759 0x1822331c64f0cc5)) (q (w 0x2ea407c4b70b02 0xd4c3ff48118226 0x5640ad81e68fff 0x205626787ea9027) (w 0x16d240bc4d908b1 0x19fc0f848198af6 0x206e26f850a8cff 0x20762ac81a903d1))))) (q (q (q (q (w 0xf121ffc3ff0b51 0x14341fe847d07b2 0x46c242481f8a16 0x9ac0bb81ea9043) (w 0x201626f88049047 0x1f02412c0d70221 0x209e07b86f90eb6 0x1f063ac86f50f81)) (q (w 0x20a62b0827903d1 0x8d2415c2f5069d 0x1e4084482d8966 0x20c618482a4905f) (w 0x13ba419c0d50221 0x50c1fe84838906 0xd9c29348358296 0x20e62f985d4906f))) (q (q (w 0x20ee1d887d50d71 0x5840e0483d8b2a 0x21062f4861a907f 0x19ec421c6c10c85) (w 0xbe410248458016 0x210c34d484785ce 0x13ea421c3b10016 0x128c2424849829a)) (q (w 0xbf4102484b822e 0xb0c19042e985d2 0x193217ec14b028a 0xa0c05d464d8c9e) (w 0x1ff606787fc8c9f 0xf12426c16b0381 0x16f42db83f50b0a 0x8642da484f86a6)))) (q (q (q (w 0x16d42c682198b7a 0x214e2f8820490a3 0xd3c1a682f10f95 0x215e20584fa90ab) (w 0x190e32286430015 0x17f2322c115028d 0x15c42dc485985a6 0x21761e785f890b7)) (q (w 0x7c242fc0bd087d 0x19ec0f84845908a 0x1a6e34d83b08cf7 0x812430c2df0409) (w 0x121217bc2f705ca 0x218e2f784e5022e 0x2a432c21b0535 0x114a31ec63f0c7a))) (q (q (w 0x15bc429463f81d2 0x17bc272862490a7 0x21a625d84f690cf 0xaaa435c5e90c39) (w 0x44c09a486d8602 0x21c604280a690df 0x1cb2439c275014d 0x189243ac71f0986)) (q (w 0x1bc0524877863a 0x21ee074810690f3 0x4d243ec4b5088d 0x44c0a1487f822e) (w 0xec43ea86ac9103 0x1f5603f88788d5b 0x21da43cc2bf05fd 0x90c04d45f18be2)))))) (q (q (q (q (q (w 0x220e03e811090ef 0x2182442c25b0669 0x1364282486185d6 0x22261fa8504910f) (w 0x16da445c075075d 0x2182446c5bd07ae 0x223e1a6834904ca 0x2a2448c0990291)) (q (w 0x21409c48938126 0x225e2d38204912b 0xb8617082f10409 0x7dc140818d0531) (w 0x16442c987fa9133 0x2276133834c9137 0x1eda44fc41d0a19 0x1f2a3dbc7310e7e))) (q (q (w 0x22861a4834f04e6 0x20ca451c4ad0a19 0xb408548a580ea 0x121c22248a7821e) (w 0x22ae06b82969153 0x21843e5823b0699 0x9c43e548ad85d6 0x932457c349069e)) (q (w 0x22b43e582650126 0x22b645782eb10c2 0x116a458c115058d 0xd5c28c48b388c6) (w 0xb40178296916b 0x22de08a8134805b 0x22e612080570355 0x112245dc57b0c09)))) (q (q (q (w 0xd0444948bd81be 0x17142e982988683 0x17142e9829c917f 0x230e2f385449183) (w 0x2a45ec5e11179 0x178c29e464d8c9a 0x15442f38540918b 0x24405448c78a1e)) (q (w 0x2196432829c9193 0xeb2465c8530c39 0x812466c4270aaa 0x14ea467c2f305c6) (w 0xc422448d18a1e 0x170406e811111a7 0x23361c388cc91ab 0x188c30f85a110a5))) (q (q (w 0x16642f887d711af 0x9cc1a747d78bc6 0x173c29448d985d6 0x81418e861e91b7) (w 0x172431148dd90a6 0x8740c646218c42 0x101c29546238066 0xf7601a83dc880f)) (q (w 0x22e2295c05310ed 0x564311487782b6 0x6b60ad81ac8c47 0xe3a2d4c56b0b51) (w 0xd441b9438f86a6 0x1f0e23487c286e7 0x6c20d5c15b0355 0x56c0d741b182b6))))) (q (q (q (q (w 0x16362b4858c835f 0x62a0c6c1590319 0x5640c7418b82b2 0x6460ac8190831f) (w 0x22f21ffc56b07fd 0x35c3d948b988ce 0x15e62b285788f67 0x68a2bbc5650aed)) (q (w 0x159c2cb41a382ae 0x16562b385948b2f 0x5d20b9c15502e5 0x3f422f417582aa) (w 0x2096157882488bf 0x208a40ec06d1039 0x177441b4823855a 0x207e1a8881e906f))) (q (q (w 0x2262427c1f9109d 0x159c44d48998402 0x1926324800a9137 0x2a320c6410015) (w 0x19dc0f8400b8c8e 0x19de33c81f08c8f 0xec20f8c67d03e1 0x1a641d846798d2e)) (q (w 0x1a5e34e83b08cfb 0xec234cc69f0761 0x1aa421c43b18d42 0x10e635384388d3b) (w 0x19e2323c6c30c8d 0x1b0c21c46798d86 0x190636286408873 0x19f233bc6c50ced)))) (q (q (q (w 0x1b0432b467d8d8a 0x19b6360866c8caf 0x1a3a339c6c10ce5 0x1af4005468f8d7a) (w 0x7c635e81f08017 0x196a34bc6bd0d2d 0x1abc348465b8d5e 0x1a5635786948d23)) (q (w 0x192234fc6af0d49 0x1abc34c46498d5e 0x194e34686528d33 0x72334c68d0cd1) (w 0xeec00e468d8eca 0xd461a8801c8777 0x72350c6ef0039 0xd4c00e46a58ec6))) (q (q (w 0xd561aa801c86a7 0x721dac3b50039 0x1c6c00e43c18782 0x1aa63af801c8d4f) (w 0x72357c7590039 0x1d9c00e46bd8e8a 0x1b0e3b4801c8d83 0x72362c75b0039)) (q (w 0x1d7400e46ef8ec2 0x1cc6398801c8e37 0xf1200ec6d10039 0x1bc41e2401b8036) (w 0x4e00983c48da3 0x1b4200bc0170789 0x1c3434643c58e1a 0x1a860a986a08d1b))))))) (q (q (q (q (q (q (w 0xd52352c70b0d49 0x1b94353435582be 0x1aa638086a88d4f 0x1af2357c6f50d5d) (w 0x1c4436046bd8dda 0x1b0e38a86c28d83 0x1bba362c6f90d89 0x1bf438d46d18e0a)) (q (w 0x1bc637487308ddf 0xa3a00ec6c90039 0x177422446c982d6 0x1cc60b5828a8e37) (w 0x6323a2c06b1199 0x1d6614e8865005e 0x156c213836b075d 0x15f421185b48eb7))) (q (q (w 0x134426d80168ebb 0x109c2b083ac8ebf 0x1d8e0be829c8ec3 0xd323b2c4190a05) (w 0xdc14c43198632 0x4e23b3c8990502 0x210a311c2970c46 0x14623b4c4330862)) (q (w 0x2f414b884382c2 0x17a430f4899887e 0x191c34282dc91bf 0xa043b3829a85bb) (w 0x9c413282048ecf 0x2386180834484e3 0x185a471c3830a89 0x66c29948e5897e)))) (q (q (q (w 0x23a614088b091cf 0x23ae0ab81550381 0x212e2f584e31095 0xa0c476c0fb0175) (w 0x13da477c0cf0226 0x237a478c489097e 0x23d62f288f389d6 0x189247bc5e511bd)) (q (w 0x2440a548f989d6 0x13ac18d88f691f7 0x119422348fd8c56 0x632480c0e511ff) (w 0x12d43054903842a 0x241e0cd8534920b 0x1f8a484c3df0c0d 0x6c35e47e38962))) (q (q (w 0xaa2485c013002e 0x5c361490d8332 0x2aa487c7ad0026 0x237a038c07f00e2) (w 0x19c46449118c56 0x244e18d834a9193 0x1bfa48ac0850145 0x1faa48bc1550a2e)) (q (w 0x17ec3d3491981fa 0x1a1416c491b8aca 0xc440f8868a923b 0x1784480491f8572) (w 0x248627484589203 0x18523e2c5e10f89 0x1862491c22b045a 0x244a492c22b045a))))) (q (q (q (q (w 0x1acc2bc49138c5e 0x146a493c5650cf2 0x19e4351451b8052 0xe0c22b46a38822) (w 0x189c42049298bce 0x24b631388f69257 0x17e2497c22b0549 0x5540e149318aca)) (q (w 0x82c2ff493382ae 0x15cc1ac8514926b 0x24e616685fc926f 0x17e249dc5550b71) (w 0x13ac3ab493d8ae6 0x25060238534927f 0x250e11682290a65 0x1da24a2c5990f45))) (q (q (w 0x14c24a3c43f06b2 0x25024a4c3ef07e6 0xa428c4941808a 0x253627587ae9297) (w 0x146a4a7c5990b79 0x2c421c451b82da 0x181a21cc43d08f6 0x184a4a8c29f0ba2)) (q (w 0x55c41849538ace 0x255e182861692ab 0x256631386350ead 0x25643aa862f0f5d) (w 0x256e176829692b3 0x18824a8c5db12a1 0x10ac2dc495d8b32 0xe0c29d495f8aaa)))) (q (q (q (w 0x258e2cc855512c3 0x23ce2f2862711e5 0xd424b2c5650a2d 0x9c0e149678076) (w 0x6c00b86a892d3 0x83449a496b8026 0x25b62cc8624926b 0x181a4b7c4650fc1)) (q (w 0x25c62ed85e90c4e 0x25ce2f285990a85 0x242a4b3c15912cd 0x131430b490b8ea6) (w 0x25de2cf884092eb 0xbe44bcc5830fc9 0x106c053497b8bb6 0x3f4354497d812a))) (q (q (w 0x260600d835292ff 0xd2a4c1c3cb0bf1 0x18bc18d88d704e6 0x1a6435a8576930b) (w 0x262635f8594930f 0x10ac03888c90d51 0x262e24884f69193 0x26362aa85990a79)) (q (w 0x263e12882570cfd 0x1b124c8c62712f5 0x1e0c00d8013002e 0x26561c184609327) (w 0x21dc4cbc5cf0c49 0x16644b989950a76 0x1fea4b9c3830bce 0xc54465499992ae)))))) (q (q (q (q (q (w 0x232e317827304ce 0x10224b9c55512e5 0xfc429a499b882a 0x26760cd854b11ce) (w 0x232c2aa85991119 0x24a24cfc62f0b32 0xe0c1d649a188ca 0x2924d2c5551347)) (q (w 0x18124d3c0950836 0x92446e49a98bda 0x25ee4bd88f71082 0x81442385830c09) (w 0x26b600b89669357 0x26be30d85cf0a75 0x1a624d8c31f11ad 0x243a4d9c4c5097e))) (q (q (w 0x1de2487c7ad0036 0x163c30c49b589d6 0x138c274890a936f 0x26ee2a589069373) (w 0x21824dec48709ed 0x22bc456888f0492 0x22b620784fa911f 0x9ce13982670409)) (q (w 0xd1a457c5d10539 0xdd423049bf84e6 0xe144c049c181d2 0xb5419a498186fe) (w 0x20341b983aa9387 0x271e18482a6938b 0x150429d82450355 0xeb401883a49393)))) (q (q (q (w 0x27360cd81c09397 0x3a415549cf82c2 0x274e1b983a693a3 0x4e24eac59f10a1) (w 0x12c43dc49d7810e 0x24c05347b98b02 0xc7c30e49d984d2 0x1d9c4df49db8b42)) (q (w 0x27760ab82a8937f 0x277e18389430665 0x13e24f0c16103c9 0x1a4435a49499292) (w 0xa921afc57706be 0xaa2348c307033e 0x6841be46b58342 0xfa429849e38a62))) (q (q (w 0x25264a489e587da 0x14d24f3c2590669 0x115a1bcc3790342 0x3ec35449e989c2) (w 0x16642aa853a93d7 0x258e2f2896293db 0xa6a4f7c2d30bf5 0x104c28549f181ae)) (q (w 0x91c04d49f389ba 0x4424fac147028a 0x1a9a4fbc07501b6 0x185a4fcc0f101ea) (w 0x15ec30149fb8976 0x27fe08986a693fb 0x232a500c4bb0fd9 0x16fa465c5e30b32))))) (q (q (q (q (w 0x3cc3534a038afa 0x281e315886a940b 0x2462504c0f5021d 0xc541a44a0b8976) (w 0x67c2994a0d91b2 0xec28e818c941f 0x42c02681108a3b 0x284e20583a89423)) (q (w 0x2aa432c8650319 0xb242fe4a15810a 0x15fc0c28522942f 0x286e24885fc9433) (w 0x287606480d50d4d 0x41a50fc50f0a45 0x1f3a510c0d500de 0xcd23e7c2f5096a))) (q (q (w 0x142a511c2d5126a 0x289e2348a25884e 0x289a514c1570549 0x111a515c63909b2) (w 0x259a516c4430072 0x28be14b829b0506 0x52a518c5a10c41 0x28ce310824b8496)) (q (w 0x28d621384690a05 0x28de07183690889 0x4224b6c5e312d9 0xe0429d4a3988e6) (w 0x28f62f185a51477 0x28fe2f185990c35 0x28a520c4670f79 0x13544444a4384d2)))) (q (q (q (w 0x25862f389609113 0x1882522c1c90a79 0x206a523c59f09b6 0x11cc085481b8c5a) (w 0x17741b384489493 0x293617a86089497 0x293e31782791005 0x432528c2b30215)) (q (w 0x179c3f04a5380fa 0x147e28f844a8fc3 0x188252ac4df0c41 0x241252bc59f09da) (w 0xc0415349058bb2 0x296e213850494b3 0x41a4edc5e913b5 0xf642244a5d80ee))) (q (q (w 0x96c1994a5f888e 0x115c02c845a94c3 0x29961c5845894c7 0x148a533c0fd08c1) (w 0x15c22e4a698af6 0x29b61b3852094d7 0x1fb2537c27b0b79 0x2f438d4a718986)) (q (w 0x2f4146471b851a 0x29d6074810894e7 0x11943f1c5d90fc5 0x176406c887c94ef) (w 0xd1253cc46710fb 0x13a448c4a7b8f96 0x27f62eb89fc94fb 0x1faa53fc4750a0d)))))))) (q (q (q (q (q (q (q (w 0x1fae23580f909b2 0x1412540c0f50211 0xd8c1d34a83883a 0x135c5134a85883a) (w 0x2a1e1b38444944f 0x2a2607980cb0c9d 0x20563e18815002d 0x26a2545c5ed04e5)) (q (w 0x8f42dd49a98af6 0x299607c8a64951b 0x20523adc0750eb5 0x1ac07c8385150a) (w 0x2a1626e8504902b 0x422547c4a9088d 0x175c45d4a9180be 0x2a4e184832c9177))) (q (q (w 0x18823e7c5d90f9d 0x27d254ac3f707f2 0x42402583fb013e 0x3a4153409f828a) (w 0x2a6603e83ac952f 0x2a6e2f383830a85 0xa2a54ec4ad0a09 0x35c0854a9f85a6)) (q (w 0x1d6603e87589543 0x2a8e21280870155 0x2a962f482fb1175 0x2a9e2df83f90b6d) (w 0x276a554c6570d0d 0x2aae2f289db8c4e 0xe924bdc62712f5 0xdfc20a855b06ce)))) (q (q (q (w 0x2abe1c083ac955b 0x14ea558c1ab0a79 0x3a41544ab3870e 0x2ade1b38442956b) (w 0x116a55cc41f075d 0x109c1d74abb89c6 0x2afe0668a4a957b 0xcb2560c06b021d)) (q (w 0x189c3014ac38602 0x2b162eb85e90af6 0xa72563c07d075d 0xa72564c0df0bc2) (w 0x2b2e2ef817f0196 0x432566c07d021d 0x135c30d47598eb2 0x25de26d8976959f))) (q (q (w 0x109c319855b1031 0xecc20c89d495a3 0x6c35749d58c5a 0x2b4e3ba80170026) (w 0xbdc474c31d11d1 0x9d4134820510a6 0x32c06d86ae95ab 0x2b662f3845a95af)) (q (w 0x2b6e06480d50d5d 0xaa418180af1089 0xa6256ec2a50d22 0x1fd214cc17f0502) (w 0x98c0f447f584be 0x11041b94adf834e 0x178c29d44418072 0xf4423c83b095c3))))) (q (q (q (q (w 0x25be2f3896e95c7 0x2b962cc85e30a85 0x2b9e186830f0ff5 0x79a574c03b0315) (w 0x211c14a81eb0476 0x2fc060864c852b 0x104c20e801695d7 0x2bb615d8204883b)) (q (w 0x17ec013864d15c5 0x2bbe14585fd051a 0x27a255bc5dd156d 0xb5c2fe49e98bca) (w 0x1f4239811095e3 0x2bd603c810695e7 0x19b4076890d02e5 0x2bde33f867b0c92))) (q (q (w 0x114a57cc4c30c2d 0x11b437b4afb86ea 0x1784073876295fb 0x1d8e23287c481cf) (w 0x2bfe06580db0d41 0x16e23e2c4730f89 0x15c428b4b01884e 0x231e1c188c69607)) (q (w 0x258a582c42d0151 0x179c4e44b078a1e 0x2c2641887129393 0x24ca585c0e9021d) (w 0x1b8c4ee8b0b00be 0x2c3e2a38561161b 0x2c2c0348aff0215 0x2c344ee8b0b81d2)))) (q (q (q (w 0x211c57f8a2e961b 0x1f456f8745075e 0x54c2a48703084e 0x2c3458785db0e12) (w 0x22fc03e829495bf 0x54c2bd85231182 0x1bfc0bf85db0e12 0x22fe5878adf052b)) (q (w 0x14842ce8847145d 0x1d142bd85b515fe 0x1c0c37f84270a1e 0x22fc371854d0a9e) (w 0x1c240a98b0f161a 0x2c2437548bf8bb6 0x55c45f86370c52 0x5c00d86a0917f))) (q (q (w 0xf8423e8adf8026 0x2ac285850d080a 0x96c363842d160a 0x24cc475805f049e) (w 0x81257fc6330e12 0xa4c0c2859d1352 0x143c2bd85230b6a 0x153c38186ff084e)) (q (w 0x18cc57f85470a9a 0xac415786e30dd6 0x176c3848153117e 0x1194525429388ea) (w 0x16642f1886a917f 0x1afc329806295ff 0x70c475859704b6 0x1534299853506ee)))))) (q (q (q (q (q (w 0x1bdc57f87030ca7 0x20c4180871311ea 0xabc37186eb1452 0x1c00181570562) (w 0x194a582c1ed02aa 0x554003800302ae 0x53436341ed83da 0x194e205842b09f2)) (q (w 0x16d42b8857b122d 0x163c22885610ca6 0x11460ab85330a6a 0x11442a385490529) (w 0x23d437b81ed0dc6 0x1c4c58282930df6 0xa4e0ab82a90602 0xd1c45d8279137d))) (q (q (w 0x176c384815305de 0xa4c3754295960a 0x1c4c2f48301052a 0xc0451442939452) (w 0xa4c3818aff08a3 0x2a2c1a342938e26 0x2c143848153052a 0x1baa14ac45105de)) (q (w 0xa4e149829512aa 0x18d437542958c4e 0x1c4c14981571062 0x13a456f4293852a) (w 0x184a14ac70909c6 0x10bc37946538986 0x193e089864e937f 0x113c23989bd0fcd)))) (q (q (q (w 0x55c154842f0de6 0x26f623989be889f 0x53436380d7105e 0x55c15480e9089e) (w 0x1b1e1588a5c889f 0x55c1588b0b0551 0x1bec21786f308e2 0x257438149bf889e)) (q (w 0xc040f684df0c5a 0x1b8c4aa8a290e26 0x7b622786fb137e 0x2652227c54d0a65) (w 0x1fb438949958bca 0x7b437b84bb09ae 0x11644068294937f 0x98c0d880f9070a))) (q (q (w 0x5fc03e81e703d6 0x1b8c37f846d0562 0x1bdc2a3854d0a92 0x118214ac70303da) (w 0xdd42f28adf89d6 0xaa429a871301d2 0x55c381829512aa 0x133214ac1ed0dee)) (q (w 0xc9c27b84fb07d6 0x1ac424885fd0862 0x3bc52086630de6 0x25541548a290e26) (w 0x2400381570df6 0x7b437b82930e1e 0x1ac602f81c2899b 0x1bdc23589290529))))) (q (q (q (q (w 0x7b626689bf03da 0x1a8414ac0751049 0x11b43f080f901e6 0x1baa266c1ed0dd6) (w 0x42a37dc1ed068a 0x3a415780d7137a 0x7b437581570552 0xa62266c4cd0dee)) (q (w 0xa6615685df05be 0x7b437582ed0df5 0xa643fa82ad08a2 0x1c240a981ed0dd6) (w 0x17c07487f28533 0x1b8c2a689dd1266 0xabc26687030532 0x22720f6c1ed0dd6))) (q (q (w 0x283446c8861062a 0x1a4c218867c8533 0x113445c86f306fa 0x245c2b98707000e) (w 0x1c3c0aa851906ae 0x14d429983f10526 0x1c0c0f686ff0a92 0x22f2003c157099a)) (q (w 0x1bdc21786f308e6 0x152428c8357000e 0x133438181ed0dfe 0x15cc1ae400782aa) (w 0x55400185190a2e 0xa4e1598af283db 0x1a3c0f6854f0dc6 0x1bac14780c50cb2)))) (q (q (q (w 0x554004800305a6 0x1bcc06c80070dce 0x11cc52586ff0516 0x36400386e702aa) (w 0x1fda001c42f0de6 0x7b6319800988ea 0x7b216fc4751105 0x22ec37f435d895e)) (q (w 0x12d4303437d8a9e 0xa2a266c2c908a3 0x5541a5868f8592 0x1bee18080070dce) (w 0x1bec37583250515 0x1c3738155049e 0x1c1e15983488df7 0x20c438985e908a1))) (q (q (w 0xa2c16487070dd6 0x55437d88eb0dc6 0x1c3c21786f30bb2 0xc0400386e70006) (w 0x1332228c1571452 0x137c28344cd8bb2 0x17a4266828a8df7 0x1c3c0aa88310e26)) (q (w 0x1b9c21786f30006 0xdf2266c157000e 0x1c1c1a586e31516 0x54c228828b0592) (w 0x1c37381550e12 0x13343758a290602 0x1c3a0a9c0030e1e 0x4221bec0030c6a))))))) (q (q (q (q (q (q (w 0x189c389445180fa 0x54c1be86eb1062 0xe001870f02ae 0x14320a9c47310f9) (w 0x13e21bec42708de 0x55c55a44cd8816 0xacc039811082af 0x1bce2a485348dd7)) (q (w 0x1c261b580750755 0x1f82387c0f30fc1 0x1c2438786a101f2 0x1a8600186f70706) (w 0x16dc2df83f90b51 0x153c35086fe8def 0x1bfe23687e08d43 0x2bf2384c5d911fd))) (q (q (w 0xbd440740038006 0x1fce2b885b48e27 0x11423fbc0bd051d 0x5541478157017a) (w 0x220e00386e70006 0x151c2a686a10e05 0x1a8644186e30006 0x17c00181570211)) (q (w 0x1b8c14780bd1266 0x55400386e71106 0xf6422040038d42 0x5563138afe800f) (w 0x2ada0abc0df15ad 0x11cc55f43d988ca 0x1a86236870e8883 0x1d12371c6350e25)))) (q (q (q (w 0x152429946e788ea 0x1c3e2a489408e07 0x1d6a389c5d71351 0x189c552474588ea) (w 0x220e2328aac8eb7 0x2b2a44ec56515c5 0x152428b48d98562 0x23fe24a893c91d7)) (q (w 0x275240ac46d1029 0x178c4cf4917877e 0xa6631782989253 0x150a499c5db1355) (w 0x236229fc53f0b96 0x152c47345438506 0x24a61dc892891b3 0x260a49ec3c91279))) (q (q (w 0x17944bd4955892a 0xeac01c89c492f7 0x15342a78794933f 0x122424783b09353) (w 0x182428f89509357 0x147e07282fb096a 0x168c4d6c01b1359 0x7740ea83a10b7a)) (q (w 0x81401d83db031a 0x87c223844b0536 0x17442f685eb02b2 0x201c4a886090ade) (w 0x176425a80e505f6 0x2bc4a08844831b 0xa3c145822b0572 0x66c15282a90382))))) (q (q (q (q (w 0x82c14541dd8006 0x7760cd81dd0382 0x70c0ee8021051d 0x5ac0cd854b03bb) (w 0x174646c856707b7 0xa3a422c0c105b1 0x66c154495182e2 0x17ac2518806937b)) (q (w 0x26fe15c82a4900f 0x140a4b5c79912d5 0x27c24eac42708de 0x12a428649dd8562) (w 0x18e4286c42708de 0x3e407986c2941b 0x2a2e2a7872c9453 0x30a552c0eb0551))) (q (q (w 0x2ab6001863d0caa 0x42a55bc66b02e9 0x2b2255fc0f30196 0x219606f85e110ca) (w 0xabc06f817d12b5 0x2b8e23881109597 0x2bf615780df020d 0x2bfe07a80f10ddd)) (q (w 0x256e15780df12b5 0xa0c2248a1106a1 0xabc06f85e10536 0x256c0ac84731596) (w 0x15ac44b495b85da 0x182a44bc5e30a8a 0x12b42844acb895e 0xb542fe4b058846)))) (q (q (q (w 0x224618f88909613 0x4d4123822115d9 0x8860a381450266 0xa9c152804501dd) (w 0x1340288458848f 0x3403389d295db 0x131c26487fa93a7 0x17142254b0b8006)) (q (w 0x13e41e484f6961b 0x226e001889a8793 0x2a31ec0030c79 0xc320400b8006) (w 0x1da600187688c83 0x190a326c0030c99 0xc32446438006 0x19fe001867e8c93))) (q (q (w 0x19ea340c0030d01 0xc323467b8006 0x19de00186768c8f 0x251a0f8c00303e1) (w 0xc4cc49478006 0x1fee00187fa9333 0xb724c7c003131d 0xc48f42dd8006)) (q (w 0x2b760018adc923f 0x2bba573c00315cd 0xc5754aef8006 0xe0018af695d7) (w 0x68a57bc0d10d4d 0x19fa33ac6490cea 0x190c35d4b0f8c92 0x1a8c12c87fa8d77)))))) (q (q (q (q (q (w 0x15e61e785788d47 0x2c4610f82150b71 0x19ba328c63d0ca1 0x1bba589c1730c92) (w 0x1e3c00d8013002e 0x160420f85b4962b 0xcd4181898e962f 0xa242fe498f865e)) (q (w 0x78a58cc491087e 0x125a58dc1e9005e 0x2c4a24bc6790d56 0x19e6145828d004e) (w 0x20ba355c16f0515 0x2bc5564b1388da 0x130425e869a955b 0x2c7e1168594963b))) (q (q (w 0x374590c4730889 0x174c1634b2386d2 0x10bc3c14b258b9e 0x1564594c961164f) (w 0x1ca2595c56d0ad6 0x1ca2595cb2b0d92 0x2cbe2a78b2d84f2 0x1e405c808f0261)) (q (w 0x2844088810b0d1a 0xee40fc80bd114a 0x2cce18d87ac9663 0x15a42b584270b69) (w 0x1e642a98b28966b 0x15b42b58b311656 0x29b2594c3370672 0x15b42b485dd0aa6)))) (q (q (q (w 0xc6c57c87ac94db 0x3443464b2b8602 0x3640854b3181c6 0xc0415380e9166f) (w 0x2ca659487750672 0x1e3a59cca6d0f31 0x2cae5958b3b88ea 0x15b42b589610f06)) (q (w 0x41a594cb290aaa 0xa9407481b70fee 0x14f259ec05f054e 0x28bc45e4b3f8aa2) (w 0x28be2f080df1422 0x15b42b581d91489 0x76428e8ab283b3 0x1734141844912ce))) (q (q (w 0x15ac0fc82970536 0x2aca28ec5e10ada 0x1472522c56d0ad6 0xce419b847301ca) (w 0x43a28ecb290e7e 0x43a559c05100b2 0x15140e9804f10ee 0x29142b6856b1566)) (q (w 0x2ace0c982a490ef 0x2acc5a0c39d0a89 0x15b42b58a4510ee 0xe0c59348778602) (w 0x15140e981aa9687 0x15b40ff856b1686 0x6ac0e888249687 0x7fc2b58b430a7a))))) (q (q (q (q (w 0x1cfc28e87750ada 0x2d0429e4b439652 0x2d162b6856b1683 0x2d140d581c91155) (w 0xcdc43b81ff1686 0x21de594873f0672 0xce443b85c113e1 0x21de594873f066e)) (q (w 0x10bc4c9838d14cd 0xefc1dc86170976 0x1dd459983010786 0x147643b85cd0a3a) (w 0x4440ec81ab1681 0x1a3401680db052e 0x21dc2e682830a3a 0x7fc2b58b290e7e))) (q (q (w 0x76619b83390ada 0x11cc19bc42f0ee9 0x15bc2ed86048a3b 0x11b459348778ad2) (w 0x299e0cd82a493e3 0x299a594c19b0389 0x2a5c0874b338602 0xc04599872900d2)) (q (w 0x7660ec87a10672 0x3a45a0c0c90215 0x1a3419c8301054e 0x2d408841d983b2) (w 0x3a452c4b43821e 0x7660ec8339114e 0xee4595846d1325 0x7660ec83c3077e)))) (q (q (q (w 0x148252cc54d1659 0x15b42b483670bba 0xe841d188249657 0x148429185b515d2) (w 0x15b42b4856b03f2 0x273c29143a18ab6 0x15a412783a10b62 0xe8652c87290ada)) (q (w 0x116a412c55b0a41 0x264c07b8b2d88da 0x124427a84bb0986 0x16d459a840b162a) (w 0xefc1dc856b0ab6 0x18743d685690786 0x10fa59ac56b0ade 0x584144852506ae))) (q (q (w 0x12442fe819b0382 0x2cd431c85b1162a 0x175c39f87750f52 0xe842e085df0bba) (w 0xefc1dc824f14b2 0x1ca40ec85690786 0x15ac52a41d98f32 0x15a41b385288743)) (q (w 0xa7252cc5dd0ada 0x5ac39f82af01ae 0x2cd612781c102c2 0x43c394805f1651) (w 0x7642a580f7049e 0xf0c4c9846d0e52 0x284a5a2c3b9077e 0x66c4264a1386ea))))))))) (q (q (q (q (q (q (q (q (w 0xabc5a4c73f168f 0x7642a5824f168a 0x1a325a2c51d0e52 0x43c5a1829501ea) (w 0x93c2a58b2900be 0x2d163948b4503b2 0x2d22571c0dd15c5 0x7642a5824f168a)) (q (w 0x93c5a34b458e52 0x7660ec87290a96 0x2d140ec82af0e7d 0x17042e687b283b3) (w 0x2d1e167828c968b 0x18720ecc27903b1 0x15543d04b498bc6 0x179c4714b4b83b2))) (q (q (w 0x2d3648287a891c7 0x148a5a7ca450355 0x5ac29e87990b82 0x7140e3819302c2) (w 0x2d462b685690ad6 0x2ba62918ae90a41 0x2d4e2b6856903f2 0xe4408883430b69)) (q (w 0x2d562b4856b0726 0xa8c5abc4c308a5 0xd0c31c8b3d162a 0x1ca41e183bf0772) (w 0x112419b434384f2 0x2d541a185b5072e 0x15a40db828f017a 0x25843c182790e52)))) (q (q (q (w 0x7643d0856b0ada 0x25ac59a837500be 0x17042f187ad16a6 0xa1c29e87b50a7e) (w 0xefc1e1856d16a2 0x9e4394856b0772 0x6de12781d90f42 0x1e6429185c1169d)) (q (w 0x64c0e0816102d6 0x15a40ff824f036e 0x7643d082790e52 0x2d3c29e41b78ada) (w 0x1e645a985c10687 0x7fc13c81b7165e 0x15b40ec87a1050e 0x2fc3ba41b78ad6))) (q (q (w 0x6de5a581b6872f 0x281a3dac0d5020d 0x256c3ba4a078bc6 0x14f452281ab085e) (w 0x15b40db873f03fe 0x2cbe0ec87a10ad6 0x2cd606580db0d19 0x52a16fc38705be)) (q (w 0x42a59ec05900aa 0x52a5a5c0cb01e2 0x2192029c05700a6 0x29b423988d512b6) (w 0x1cfc157842f0eea 0x17340ec87a1036e 0x2d2c1a94865965e 0x21943c148d593ee))))) (q (q (q (q (w 0x15b42b5853d0bce 0x1e0a432c1d90f42 0x219429c8383165e 0x235229cc1d90f42) (w 0x1c341578539073a 0xe740db873e873b 0xe741c68b26873b 0x1cfa29cc1d90f42)) (q (w 0x16402881b715fa 0xe7629c8775073a 0x41c0db80d70e7d 0x74c0d58057009e) (w 0xabc5a285450a76 0x7fc2b581b70e7e 0xe740ec87a10ada 0x17542f08774836f))) (q (q (w 0x7662b6856f085e 0x7fc2b5856d0685 0x14142548336873b 0x179c3c187ed0976) (w 0x18b43d68753073a 0x15ac2b4842d0b6a 0x7fc0fc81b704fe 0x16402a82fc8a73)) (q (w 0x16623a853880ab 0xe742f3851d0f05 0x6ac2778052873b 0x14fc57085e70642) (w 0xefc101856b0a76 0x7fc02c856d0786 0x7fc02a4539836e 0xe405b83528a8b)))) (q (q (q (w 0x2d5c0748147105e 0x15142158079075e 0xefc386844d09de 0x9fc02c878f0786) (w 0x14e41ce837503f2 0x7fc10183210f5a 0xe345584039836e 0x15ac01c87830bce)) (q (w 0xe629c856d03fe 0x42406a80c906a5 0xe42f1834280b3 0xe60ff856d0ad6) (w 0xe205bc2fb0f51 0xc0455940398aaa 0x178c312853d0687 0x1e643f48522871b))) (q (q (w 0x15b42b4820303fe 0x3a428e8058873b 0xdd42a2878316ae 0x1c3429e853f0bce) (w 0xccc0a686dd00ee 0x15ac2aa87ad0612 0x1d4c3c7824f0ada 0xc245598039036e)) (q (w 0xe340db87530f5a 0x15b42b5856f0aaa 0xb2459a8296871b 0x178c3128301065a) (w 0x1d4c127856b0ade 0x7240e781a9036e 0x20c43d6451d8072 0x1d4c0c9851d0a73)))))) (q (q (q (q (q (w 0xac416f451d836e 0xe42b5851d0a7e 0x170456542df871a 0xb4c0c987a90a7a) (w 0x15bc19682a50592 0x93c2b685690ad6 0x189228ec1b70ea6 0xc0418487ad0bc6)) (q (w 0x1cfa2a2c56b0ade 0x15141c682df0a3a 0xb7e2aa81b70ea6 0xe362f187ed0f59) (w 0x15ac29f85570071 0x74c57085388a3b 0x15b42b5851d0326 0x147601c81b70ea6))) (q (q (w 0x1dd42398b310219 0x1e0c154842f01d2 0xe1c0c981cf03a2 0xe601c851d0706) (w 0x155401c838d0a79 0x15b42b582df0976 0x1aaa01cc1b70ea6 0x9ec36e42df85a2)) (q (w 0x6dc3a9878f029a 0x1ea4169873e871b 0xb241c68acb13ba 0x15bc1848a930666) (w 0x6dc3a9824f0ad2 0x27721c6c5cd0b82 0x3c4346451d8592 0x39c0eb810701ea)))) (q (q (q (w 0xcdc1588ac901be 0x1eb42f287830b9a 0xb4c5a640e7871a 0x14e62b4856f0592) (w 0xaa40d084370c85 0x2b722eac5630cf6 0x5c42ea80ed0546 0xa2c146830302de)) (q (w 0x1a441278563065a 0x6dc3a980390f42 0x1aae29c83368bab 0x1fa60db87530baa) (w 0x148c0b086ab0515 0x39c39f87e90f32 0xe343d685e50f06 0x1d4c2b685690b82))) (q (q (w 0x58414540e7836e 0x148c2ee8336871b 0x15b42b486ab071a 0xf723f4c1b70ea6) (w 0x121c05e813904f6 0x1ea417f85fd051a 0xe3429185250bae 0x15b42b4820303f2)) (q (w 0x1a321c6c287036e 0x434432c0f901e6 0x121c21f80bd08da 0x7540eb818106ae) (w 0x175c29185210c16 0xb4c29c87a90eea 0x1fa43c1838d0592 0x1d4c2b685690ade))))) (q (q (q (q (w 0x16cc1d741d5836e 0x1ea4302846d00fa 0x15bc164856905a6 0xe361ab81b70ea6) (w 0xe3428c8289087d 0x15a42b7860b090e 0xe43d087990a92 0x1dd416987a90592)) (q (w 0xe360db87530a72 0xc9c4ba87bd0f59 0x1e840db87531292 0x10c449347e98072) (w 0x1fa4319878e91ab 0xf44304846d11aa 0x1454144843f090e 0x1e842a485690a32))) (q (q (w 0x1ea416882c90072 0x1d4c29c877505a6 0x18cc30447e9836e 0x14c246ac569095e) (w 0x53447883751136 0x16cc36e87ad074a 0x15a4304827b0c4e 0x1e842a481b70ea6)) (q (w 0xd661ac83570072 0x16d436e840b1091 0x1d4c2b4856b04f6 0xd642438601036e) (w 0x1fa446a878f08da 0x14e43d48775071a 0xb2416882d30596 0x7543cc81b70ea6)))) (q (q (q (w 0xc2447c87ac86b3 0xe36180856b0ade 0xcb229cca930f59 0x39c1278359071a) (w 0x25421acc1b70ea6 0x1aac3a945b38182 0x17541ac8783036e 0x7543cc83590f06)) (q (w 0x3c40be868c83ab 0x1dc36381e701ea 0xcd40a686dd01ae 0x6dc3a9824f0562) (w 0x15bc31284df0f1e 0x75439f80e70ad6 0x6dc3a9824f1586 0x6dc3a9824f0a72))) (q (q (w 0x1e642ef839c86b3 0x1cfc2e381d8873b 0x58415881e683b3 0x13e43c745398e7e) (w 0x1eb431284bb09be 0x15bc1808309064e 0xa440f345d58ad6 0xa9c07482b1020e)) (q (w 0x1e0c1ac81d90a3a 0xa4607381d50e7e 0x2794300c4350d31 0xa4418185d50cfe) (w 0x146428b83cf0426 0xd6434885630a72 0xe43d0839d0a92 0x1d4c07381d50e7e))))))) (q (q (q (q (q (q (w 0x1a32148c783036e 0xa440ef802d00da 0x764164851d0506 0x1cfc073878306b2) (w 0x84c28b402d83aa 0x3dc083406d841e 0x1cfc0ecc2b101ae 0x22aa148c02d03aa)) (q (w 0x75c1c6832d0592 0x1cfc016829103be 0x1d4c12780e703aa 0x17943d6402d836e) (w 0x1e62073c38d0612 0x2b3a0ebc5491656 0x77e2b5856f0bca 0xa4616582d10d01))) (q (q (w 0x1e41d643599356 0x14760cd8830871b 0x1fc21c6c46d0719 0x39c15245398c82) (w 0x18a3f4c1b70ea6 0xaac07680638ca2 0x1fc61bd85348ca3 0x1fa43c18aa500c6)) (q (w 0x8c01c87a1013a 0x93c0e081c50fd3 0xe43d087290a9a 0x7fc0fc802d04fe) (w 0xe43d0819b036e 0x702016c02d0e52 0x93c0cd8b290fd2 0x1e840ff81f904fe)))) (q (q (q (w 0x151c0db81b30072 0x158401647e9805a 0x1a32016c7e90e52 0x3c452e47e98192) (w 0x12342fc48ab8192 0x23e607b845891ab 0x1e624eec46d08b1 0xa2c0b589f78ab6)) (q (w 0x13c0e881ae94bb 0x29ae02d8a6a83a3 0x15a40e981c90a45 0x1774558c02d0ada) (w 0xe40d6802c9587 0xdd43b04acb83fe 0x7440c9846f0de6 0xe43d0802d03fe))) (q (q (w 0x2b3e5658ac30f32 0x2b762cb86810d7d 0xccc15c806d046e 0x158c36e814d066a) (w 0x1bcc29983f1049e 0x6dc3a98acf0f1e 0x2b0c3cc81d303ae 0x64c01c87a11596)) (q (w 0x2b3e565827b005a 0x226c49382cd0661 0x84423c83d10c22 0x146428a84fb09f2) (w 0xeac1d683570816 0x7441278473029a 0x1bcc1ba859103fe 0x1d4c299827b0dba))))) (q (q (q (q (w 0x64c0e981d7036e 0x2b3c5618799005a 0xcc656580390f42 0xcc43c7846f0ec1) (w 0x2b0c3cc86f306ea 0xb40e881931596 0xcc601c87a103fe 0x1d8413f89d3035d)) (q (w 0x7e428886f306ea 0x64c3d081b70772 0x7fc01c802d03a2 0x6c20d7c4270662) (w 0x1e642ad83ad00b6 0xb40e88427035e 0x1e3c23a803903fe 0x6dc42c8752835f))) (q (q (w 0x6bc19887750922 0x1ca441f852284ff 0x15b42b4839d0bbe 0x14440168193049e) (w 0x175c5588b528773 0xee439f827f0f52 0xb4c50d427f8ab6 0x1cfc2eb87a90773)) (q (w 0x1534394839d1562 0x1e84288855b04fe 0x6bc19887750072 0x7520dbc1b70ea6) (w 0x93c426872903a6 0x1e642a4802d0326 0x75601c87a1036e 0x7fc0e889f1133d)))) (q (q (q (w 0x1bcc1ba83310eea 0xe43d081b70f32 0x1cfc14b81d30326 0xb40e781c903aa) (w 0xb2450d80b6836f 0x6bc1988775036e 0x7fc0d681d50e7e 0x1dd2016c02d0072)) (q (w 0x130c27a40399202 0x6b62b085b6816f 0x6be26285910c25 0x6de26c84630a09) (w 0x6da0e4c70f0c91 0x191c35941b78952 0x59c12b81c6839f 0x5b41ad851883a3))) (q (q (w 0x6741bd86f283a7 0x75621385ba833b 0x221a13fc6410d05 0x664321433188d2) (w 0xc6c1d0435b8cf6 0x29643cc437b8c62 0xe864b087a0873b 0x19c2231c46f0a09)) (q (w 0x52a341c1a30cee 0x1e404d470f8a56 0x11c406f81090096 0x7fc17e83bf03fe) (w 0x183c2178775152e 0x1d4c18487ed0976 0x41c034809a8ec3 0xac41df81ff0d8e)))))) (q (q (q (q (q (w 0x20fe0ff82fd01ae 0x1ca428e8ad90f41 0x12ec30780f7107e 0x1e0c23587530fda) (w 0xbb41a247618ec2 0x752443c301107f 0xb42b4856b0c72 0x2bb434647618ec2)) (q (w 0x752453c10f114e 0xb42b4856b0c66 0x1e820eac78f0f52 0x2bac24b48e391c6) (w 0xfcc23c889d008a 0x1fb414682a70c2a 0x17f41e883091062 0x1d4c0ea82d30bf6))) (q (q (w 0x1e3c3b0873f0ac6 0x18dc2578a4c83ab 0x2a1c3ba489d8ad2 0x121c0b58799085e) (w 0x1cc3464927817a 0x2944508811101e2 0x11d449387290566 0x17f4146828b017a)) (q (w 0x1d8439f889d0f52 0x19fc49181c6924f 0x304084864900be 0x158c05e8289017e) (w 0x27c60328a8093a7 0x44c01a83dd0d1a 0x36422281350272 0x11d419b81f90952)))) (q (q (q (w 0x42201ac9270592 0x121c05e85050736 0x11ac22c85fd051a 0x4240cc86b0866f) (w 0x1ac605e828913a6 0x1e8453383011679 0x3540648ad90d1a 0x1492493c0f708b2)) (q (w 0x5ac3cc839f072a 0x274e22c856902c2 0x1e843ba85e71165 0x70c147819b0d62) (w 0x249c084805f13a6 0x1d8439f80f708d6 0x42c06488a68d63 0xb3c35887290566))) (q (q (w 0x136407b833705ae 0x1ea401a878308d6 0x1d8439f81d5113a 0x2ca43d040358f1e) (w 0xcde254844483ab 0x10bc3ba85e1151d 0x1ac63c7847501ae 0x1b74316842d0b75)) (q (w 0xb42b4856b04b6 0x18a425786fa885b 0x17c2a281d48df7 0xad42168111065a) (w 0xa3405e87530e52 0x18b40d641d58e7e 0x75401685690ad6 0x1bec3d482d309be))))) (q (q (q (q (w 0x1ac459d873f0ea6 0xdec3c780350f5a 0x75601a87ad0f1e 0x7543c1862d03bd) (w 0xd63c780350f5a 0xb42b4856b1601 0xd601a85470f1e 0x1b720eac2090515)) (q (w 0x102c21584f9029a 0x29c43d641df806a 0x221c30b437b806a 0xdec3a982af005a) (w 0x10b601a87ad0986 0x15ac2b081df0b71 0xe5a358c02d0ad2 0x58c3cc800314da))) (q (q (w 0xa34145802702d6 0x1a1416d43978ac6 0x66c55246fb8c8e 0x5ac0b187a10006) (w 0xa341458397004e 0xc3c18683978ac6 0x14ac59e853e8ec3 0x15542dc842b0136)) (q (w 0x15a41df81ff0ad6 0x21143ba478f805a 0x5a42ad8b2b051e 0x174455286490f32) (w 0x52a422c19b0fe2 0x16543c783f10c7e 0x13c427788450f42 0x130c22683c3077e)))) (q (q (q (w 0x1afc33f80350ca6 0xb5c32386850d02 0xb241a586350f52 0xdec3a98301005a) (w 0x158c216873f0ec2 0x10b63d6830d061e 0x185a31fc5550a7d 0xd43d684c3085a)) (q (w 0x3a4387442d8e52 0xa94154842b0602 0x20a42b081930b72 0x15a41df856b00fa) (w 0x13c427782b3005a 0xd422683c3077e 0xdee1bd8753085a 0x1e821e1c0730f69))) (q (q (w 0x17342f1829f139e 0x189c17d8876885b 0x10b2277c73f06f6 0x24ea216c37b0b82) (w 0xb42b4856b03be 0xa8c57d88968e1f 0x80c38681f90326 0x154429142038ada)) (q (w 0x192433f81670f32 0x71407681610046 0x80c55282a90382 0xdec2b685690ac6) (w 0x18a101c3070606 0x2ca455281c10046 0x80c3d0819b0fe2 0xca421787750bc2)))))))) (q (q (q (q (q (q (q (w 0x29d2031c035029a 0x114c101c07908e6 0x122c36e869907d2 0x13e41e4877504b6) (w 0x262c19a898f09ee 0xd406b856300c6 0x8c1088b0e80c7 0x13cc59481c10bfe)) (q (w 0xc0c01a85630652 0x15143d0819b060e 0xf2c2ff470d8976 0x263c34c849309f6) (w 0x66c3f88aa50e1a 0x130425e85450f42 0xd42b180630976 0x66c10182aa80c7))) (q (q (w 0x10bc3ba870f0f42 0xcb412d86dd01ae 0x17f2101c72900c6 0xcbc27787a909e6) (w 0x1ea40318203006a 0x18e39f872909de 0x4f436e80790151 0x122c3fd8135081a)) (q (w 0x12ec27b83c9090e 0x10b42ea86250816 0xc041838325064e 0xb42b1856b0ade) (w 0xb2401a80d706f6 0x1942101c2d5059a 0x2ca455281c10046 0xcac38787a10336)))) (q (q (q (w 0x1ca41018035029a 0x1c3c4a487a08797 0xf24128848b0ff6 0x158c1e5833309ee) (w 0x80c16a82cd006a 0x15ac4af43cb8e52 0x1e82216c02d0ad2 0x53436e842d14ce)) (q (w 0x1ea43948203006a 0x24f44fb85b88bab 0x1fec24984fb0816 0x12f42ea833304a2) (w 0xb5410183cb0982 0x158c2b58063059a 0xd439f802d0ad2 0x18e39484ef0f52))) (q (q (w 0x15a42b586270359 0x155c0d841ad805a 0x1a340be81eb03c2 0x1dc36388ab01ea) (w 0x7fc0a686dd0407 0xf2e1588035005a 0xac401681ff0405 0x13be24988ac8407)) (q (w 0x8ac12c83030ff5 0x9662b18335065e 0x1a0412a83070665 0xec412c82cd05aa) (w 0x1ac426084bd09de 0x35c1e582030dba 0x1d4c03181ad0f52 0x1cfc1bd80350ac6))))) (q (q (q (q (w 0xb418d883e80c7 0x1cfc1bd8063055e 0xc0c183839680c7 0xd2a0d6c063065a) (w 0x3b4321420385ea 0xe5e55282a904b3 0xa941e5c3030cf5 0x58c12881b5072e)) (q (w 0x158c14581ad02d2 0x1ca43a986ab00c6 0xb2452e41ad80c6 0x15ac31789130b6e) (w 0x18c394802d0ad2 0x6d4152439786f6 0x170430245d5865a 0x1ea4313861b0c0b))) (q (q (w 0x6b2328c2c905a6 0xe5e35881ad872e 0xacc317802d1005 0x6b41bd83970ea6) (w 0x1aae0d087f0872f 0x158c3fd84930bf9 0x13cc19a46b1806a 0x1ea4358820915e2)) (q (w 0xc0c18386210c4e 0xd425d856b0602 0x3ac13f825c8d63 0x8a4104814d01da) (w 0xcb419782a5054e 0xa3414580270d62 0x6b40d9806306f6 0x1d4c1cb84bd0982)))) (q (q (q (w 0x15bc3a98651006a 0x18c1bd85690ad6 0x14ca031c3970976 0x18820d6c22f046e) (w 0x12ec031831b0c5e 0x18e2b5837b072e 0x2c4a12ec0dd0219 0x53406b86dd01ee)) (q (w 0x1e0c0738035065e 0xa2a13fc75300c6 0x6d619682a5036a 0x1e0c073827f0e7e) (w 0x197a13fc75300c6 0x9c1bdc2470016 0xa941458045015e 0x1cfc1cbc28d054e))) (q (q (w 0x53436e807703b2 0x1e0c0738035065e 0x1d4c13f872900c6 0xabc016883e83b3) (w 0x26c440868c84ff 0x2c4c084806b00ea 0x15be1df81ff08da 0x2f418080630f06)) (q (w 0x9fc39f828d01ee 0x18c3c181d90602 0x19462368a5284ff 0x35c23682af0215) (w 0x76432fc0630f06 0x766031878301ee 0x1cfc13f8063072d 0x66c47141d983b2)))))) (q (q (q (q (q (w 0x9fe2b6856b0326 0x82c128849105b9 0xd42b1833309ee 0x2c4c36e42dd8e52) (w 0xe21cbc035029a 0xe5c27b82dd090e 0x1ca401a827f137e 0x1e0c39f80d701ce)) (q (w 0x1e0c07b81d900c6 0x2194328403980c6 0x1e0c06b829702fa 0xac40ec82c900c6) (w 0x299a01cc73f0072 0x1ca437f87a101ce 0x1e0c07b80630f06 0x79216ec75300c6))) (q (q (w 0xa3c0c981610ac2 0x1d4c01680e7054a 0x354064868d00d2 0xe5e0318783017a) (w 0xe5c358c46d08a1 0xe40318783072f 0xa9a01cc2dd0ea6 0xe416ec0e901ce)) (q (w 0xe603187830ea6 0x18c3c180f70cbe 0x1eb418786468cbf 0x1ea416d862b0d0a) (w 0xe9a16dc3230ac6 0x2c6427a83570816 0x1a341c282db0922 0x18c3c1846d0192)))) (q (q (q (w 0xc041a281030696 0xd40ec82c9005a 0x26fc01c865f0e7e 0x18c3c1827f054a) (w 0x2f414780d502c6 0x40e0ec865f0e7e 0x9fc15283010add 0x40e08180630f06)) (q (w 0x374364818b0739 0x1ca439f81f9017a 0x7760b581dc83f3 0x9fc0fc8a4b0f32) (w 0x119c2b186ff0f42 0x18c3c181030eea 0x3dc32f873f0e52 0x2b32081c0630f06))) (q (q (w 0xacc3c181f988da 0xe408182db80c6 0xb447082a6873b 0x40c15981d90592) (w 0xe61ce80e90072 0x18c3c1827f0549 0x26c06a882e8207 0x7fc23689190d1a)) (q (w 0x12ec0318783077e 0x51c0a581130072 0x9fe06a87e883b3 0x7621cec14d14c1) (w 0x40a01cc0390976 0xe639480390602 0x40e15880d70ca1 0x76601c80630f06))))) (q (q (q (q (w 0x1cfa1dfc5d70a45 0x18c3c181d9072e 0x3dc01c82db0072 0x151201cc0630f06) (w 0x96c19981df0976 0x16e421686dd029a 0x15ac394854d0f42 0xe42a3802d0ad2)) (q (w 0x178c5224063806a 0x27820ecc0390a8e 0x2f413f828f00d2 0x77e01c8547005a) (w 0x1ac213fc0c10c85 0x39c152819303be 0x18c59381030e7e 0x1eb424880b680c7))) (q (q (w 0x102c31a862f0f52 0x15a42b585b90b6e 0xd401c8547005a 0x39e03187530f06) (w 0x15b42b5854d0741 0x7e2081c0390a8e 0x40c39481df8566 0x18e031875301ce)) (q (w 0x1e0a073c1930551 0xb6e031842f05ba 0xacc58d89610361 0x1ca434682db0ea6) (w 0x1e0c08180f901e6 0x7fc2b58063085e 0xe42a3802d0ada 0x1e842a78b3880c7)))) (q (q (q (w 0x151c031877503ae 0x2cc422241038072 0x2b840ec84870722 0x130c0a687ad09f6) (w 0x10b4387840b0dba 0x15a42b584730b72 0x75c3d0802d0ada 0xe42a380630eea)) (q (w 0x2bca01ac783006a 0x1e84016881d1662 0xacc01c854703ae 0x40c39480350ea6) (w 0x1e844b080630eea 0x151c031877503ae 0xb62b5856d0072 0x237a01ac02b038d))) (q (q (w 0xfc430940398c52 0x1004048838e80c7 0x17ea081c3a90152 0x107420341d78aea) (w 0x142431081170852 0x137c3188805028e 0x12b448541d9805a 0xc2430a41ff893a)) (q (w 0xb7610586fa85b7 0xe5e4c282f111ad 0x21aa0ebc2d503ad 0xe862f185a7063e) (w 0x15541d4c4270749 0x1076316850687e3 0x762214c06b0d81 0xbb431141d98636))))))) (q (q (q (q (q (q (w 0x16fa216c2af01ae 0x14fa2a2c57b0ab6 0xb342fd4563936e 0xd601280348ad3) (w 0x71a2b5c02112d1 0x2b922b6c021004e 0xc3430b456f8aaa 0x197e048805c8c47)) (q (w 0x2b82342c2b90c2d 0x1a362a885990a1e 0x1b1e2eb857b0a51 0x1a6e24a848d0d35) (w 0xa3a36ec2cf0515 0xa5a386c0c102d2 0x11d4512470f855e 0x1cfe25780088e53))) (q (q (w 0xcb4197825b02a1 0x18cc31a874a8ea7 0x1dd625785068ec3 0x2d223c1c05f0389) (w 0x166459f478f8b32 0x14da3ccc5e30a1e 0x18cc39b45378336 0x1ea62a885208f43)) (q (w 0x1e7a3d6c0eb054d 0x1ed63cb87ab0f32 0x175c3d4c50f0f51 0x1f1e39c873b0f8e) (w 0x81218ac02d0629 0xb440f4205805a 0x1f2e01687ca8fd3 0xba23f8c02d10a9)))) (q (q (q (w 0xb417b42e9805a 0x2076016886085ef 0x2142170c02d05c1 0xb4450481f805a) (w 0x1f5e01687d6907f 0x211a422c02d119d 0xb446e4847805a 0x4e016801290a3)) (q (w 0x5a138c02d04e1 0xb400d4017805a 0x1d7e016875e8037 0x24ca42ac02d12f5) (w 0xb44474861805a 0x9ce016827290cb 0x232a14cc02d0531 0xb44c0486b805a))) (q (q (w 0x2056016881490ef 0x2b523fac02d0fe9 0xb41104881805a 0x221e0168a7a8443) (w 0x1e9a016c02d1359 0x3c4360488f9262 0x2276508810b112f 0x702450c7990f15)) (q (w 0x20fa453c161049e 0x1bc2455c63905da 0xc1c33f48ad8026 0x66c3cc87a29167) (w 0x233e3cd88cb8326 0x1b4246bc6471239 0x2376009801b002e 0x237e00d80171159))))) (q (q (q (q (w 0xd12471c2b3149d 0x1a9a48ec7cb0fea 0xd32493c0130036 0xc7c51847f58fea) (w 0x812499c8471263 0x17043f7493b863e 0x24f62ba85fe8fdf 0x17fa01ec07f0079)) (q (w 0x11d4228495f85a6 0x19e4104832c88a3 0xb4433f49618516 0x56414e49698596) (w 0xc7c519497b82ba 0x189c49989709303 0x25c6166832e9267 0x812051c0930145))) (q (q (w 0x8124c2c26304de 0x4d4042898b822a 0x5ca4c7c2e90272 0x15841d549ad8cd6) (w 0x273e2e388b0936f 0xd0e2b7834302a9 0x1c603883730205 0x1bc2081c1130441)) (q (w 0x5c49342218226 0x249e11781a286e7 0x2c0a4e9caa50f5a 0x45448e49e182c2) (w 0x23a4fbc135123b 0x4c41a283e104ee 0x9de48e87cb13ee 0x1f2a081c0f10205)))) (q (q (q (w 0x9ae383834f04d6 0xcb2081c0190205 0x1422383c615163e 0xcb248ec6330832) (w 0x9cc1a549f79246 0x28c610988d6944b 0x200413b4a33846e 0x14f2150c2ed0542)) (q (w 0x214c47448018b3a 0x137448e48e9840a 0x291631989fc923b 0x1aa2526c0690d85) (w 0xbdc14b4a4f81e2 0x163c29e4a5181ae 0x89c1024a538c2a 0xa040bb820494b3))) (q (q (w 0x297617b829b052e 0x2c2a530c0f10de1 0x12b400d4a6d8aea 0x2d0c3784a75893a) (w 0x26c44284a7b914a 0x15f41b1852490a3 0x126c25588de9363 0x27de18589f69503)) (q (w 0xe3a44bc0f5112d 0x2a1e1d583af07ea 0x1492547c58f0a7d 0x2ac62af818106d6) (w 0x2b0e07a80f10d85 0x1fea0d8c23b0361 0x2382565c495091a 0x8bc48f4acd8592)))))) (q (q (q (q (q (w 0x15da56ac2a9159f 0xc7432241cf839e 0x2bee08b813295d7 0x2c3a57ec2e1069d) (w 0xdd45474b018342 0x2c0e247889a951f 0xa3414782d102e5 0x9b413082049633)) (q (w 0xc0c1838b0e84c3 0x22ce18188b284db 0xbcc17187cb0fe9 0x83c37d42e384d6) (w 0x2c3e08981368feb 0x2c6e07880f50d79 0x145a593c5cd0175 0x9c41a54b2b82d6))) (q (q (w 0x2cc62cd853e965f 0x1f9459ac5830629 0x22c41394b3982aa 0x1ac0834b3b8696) (w 0x55459a85b6967b 0xb259ac86b0b32 0x17ac1398363154e 0x29a2016c5230a42)) (q (w 0x15ec0c84a698bae 0x1c4c2e7802c954f 0xb62bd85d71176 0x1e72171c2b305c5) (w 0x169c5034a8b9516 0x204e03e88128b4f 0x281e39c854f0e2d 0x169a409c2b31025)))) (q (q (q (w 0xbce42282f3062a 0x1512016c55b0059 0x1f2c5124315884e 0x16dc2ce88448a8b) (w 0x169e38982728b3b 0x1902598c3811661 0x128c3034b3f803e 0x16642cd890e9687)) (q (w 0x2d2e2c18204968b 0x224a5a6c31d0409 0x474242489384d2 0x166c51d411d8b86) (w 0x2d3e20a88de9477 0x148a5a8c54b0a2d 0x182a574cae9042a 0x16e2305c5eb0946))) (q (q (w 0x64c5474b538476 0x24ee18e893a951f 0x287a521c0931485 0x103427c4a1f8aa2) (w 0x161c25b860296ab 0x2d66272837296af 0xba4102858b0c11 0x108404383e48b17)) (q (w 0x10862c38363096e 0x149a5adc1630515 0x1d41b58109006e 0x2b6e06c8ada96bb) (w 0x2cc24d8c55b1361 0x18a44bb4b318aaa 0x224627688908c53 0xc5228fc5df0a3d))))) (q (q (q (q (w 0x155451d43158c66 0x28ee2eb8b5692ef 0x2ca242ac4eb10a9 0x179c2304b298a9a) (w 0x1f1e2fa87c696af 0x2972474c2f711d1 0x18bc59a497b92f6 0x2cd62a781c094bb)) (q (w 0xe5a150c2ad0541 0x144e943978636 0x2d7e2a58b2a93a7 0x1ff62ed82fb0ff9) (w 0x40a0c6c51f0319 0xacc13541038192 0xe5e317839684d7 0x147e17d80d70fdd))) (q (q (w 0x14ea3f7c31d10c1 0x17b45a54b6187ea 0x2d8e17486070c12 0x168e20a85a30b79) (w 0x1f72125c2490495 0x1ac1d647dd8ab6 0xe843f7815496cb 0x1f923f7c6270bd2)) (q (w 0x45c0a347e59212 0x44400383a69213 0x2d9e2c788d8800f 0x13443af801b1159) (w 0x1524392475f89b6 0x2a12456c9a90e46 0x15243d24a858826 0x152439d4b698f3a)))) (q (q (q (w 0x215c2df4b6b8e72 0x25ea42bc335049e 0x1524382497b81ae 0x16644624b6d8e02) (w 0x23160ad815f0e2a 0x5c00d801306a9 0x298607a8a6096df 0x11125b8c5eb0c05)) (q (w 0x12d43574b73806e 0x2dd600c8011002a 0x2b4a5bbc0950295 0x20da5bcc49b0956) (w 0x2a25bdc50f0aa6 0x2df604a814b07ee 0x29625bfc23d0409 0x4e44b481150112))) (q (q (w 0x7c0718649026a 0x2e064b4828c94b3 0x1bc2547ca8f0c25 0x3444374b8381a2) (w 0x9344c5814890df 0x114a4c5c3f907ee 0x12607682a90092 0x294e2e485cf14a5)) (q (w 0xa1bec4a706f9 0x6a001c16b02c6 0x12c446f41639042 0x1954062449f893e) (w 0xa2a5c2c63d0963 0xa925c3cb85004e 0x2e2e1878b89832a 0x2e3606680dd0ddd)))))))))) (q (q (q (w 0x24325c7c0910149 0x18cc1be490d81da 0x7de0fb808e86fb 0x2a9a4c4c6811311) (w 0x294c0f28905043a 0x8762ab898500d2 0x87415a87d90215 0x4e452c81150dde)) (q (w 0xb2425a813510de 0xc8c37e878d085e 0x3a418487ad01b2 0x20c40c989c701da) (w 0x8745c3828c843b 0xc244e387ad01da 0x160c2a2421d885e 0x12d430386090bda))) (q (q (w 0x151637e85d90592 0x5843c4857b143d 0x1c842a2828b0e62 0x8743b0874b05c6) (w 0xdf43c986fd0bb2 0x8741be8736843b 0xb8e1ae876c843b 0x287a10ec42f043a)) (q (w 0xbcc59c437d8bae 0x151604987d285e7 0x14522c1c8130dc9 0x1f4414460786ae) (w 0x7618566 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150150837085292667578302660231172),(3,68916926151806324590444680),(4,17181712604),(5,220453289377796),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,9445872502352050094242),(26,468412297619251205),(28,9408979023552627589310),(30,7231862348606625349765),(36,6308945927),(41,122058542735495),(42,9371945897976021762183),(44,7969889745238882320518),(49,69825297244231),(54,57181383139373),(56,38552277396536743466247048768114532488),(79,8191327261155854041236),(81,792729751416569992),(91,572010485164728400),(105,9002970478057333629075),(115,1368086),(129,14899970195),(142,1103503969262198971),(169,2072789),(170,140204712976574),(171,99515802632276),(177,9224371956932157210771),(185,10773348923201055662084),(186,10773348927599370608644),(197,810742502202318980),(198,140754468642997),(199,1026919682362613892),(200,1026919682631049348),(206,463926292795170823),(209,10847144907794660253702),(213,95668787273862),(214,57181517373487),(215,69825901371471),(216,126455716831366),(218,292768064666509353),(219,123709488275664),(228,14942326625993236824068),(231,32947139744644019507281964),(232,3837377666631099293704),(233,468429892288323589),(234,32988906004525),(235,68726255263789),(236,1148541614803132566),(238,32040371606481295229919270),(239,118210453381270),(246,16980386012),(248,1806001728584532012),(251,918837137985609860),(252,118209849401494),(255,1013431426019229760),(257,1153060605781328048),(258,102266259734690),(268,1153052362061512877),(270,9372085527155850346583),(272,810733154071511092),(280,385039),(282,990910679573176468),(291,152837888131090),(293,131406539120790),(300,1787976882365546500),(302,7969952807728293412997),(304,837766848812695697),(309,1153027620096778402),(310,32038932580268222359584772),(312,869296994543485073),(313,106115355779234),(315,477901681466855204862901256324),(319,14647097629632178044934),(328,15089914069593136472110),(329,117110941753492),(330,118760209293445),(331,846777897163456660),(332,1148524020201070754),(336,869294245227544724),(365,8523726913),(366,37480611406061045989908526),(367,55529699713069),(368,106115557081250),(369,139102448779348),(372,139100905914530),(377,77380661434358720699572386),(379,103915996954786),(382,9371945894126522908814),(394,139103590686896),(396,9445881489759491457199),(408,123709823836368),(411,1013428677709955220),(416,77681158625073231324913800),(417,140204712976582),(424,887298196832829572),(425,896305396087570564),(426,124804368744580),(428,2150175606465360032560907158986798),(429,262460819450183666109136388100),(430,2072801),(431,4021840609817492029444),(441,981897982156013608),(444,57181517504519),(445,387343654022332420),(446,1139540463600836772),(454,1044953325010206865),(455,1035945575865442438),(459,1148553159809441954),(462,436884902143926289),(464,1153061709319823535),(468,1044958823105216708),(472,1837526928123871308),(474,923326993851793540),(476,563003285440045109),(477,932334193106534532),(479,9335115478367811158180),(480,986377388634980484),(481,101166412382341),(482,119860593524899),(484,53332622811168),(485,14610298723676822290476),(492,125908847091925),(493,477438192128532521),(494,108313439240333),(504,1040455223477846212),(511,1144045712428294318),(515,131401304367238),(526,1148541614937571544),(528,139103590523025),(532,1134987379641188476),(534,1026941674273022120),(540,213861253431317),(544,15369674899),(551,60480052076582),(552,123706400751764),(559,140202229817479),(561,1013431976714739920),(577,9371954918370892693659),(587,32040076413534074370113612),(591,9335047913926496256052),(600,1747442836317552644),(614,114905475432480),(631,563003284902903825),(646,17181712597),(653,3984965149810598518789),(654,69825901109289),(655,139104798310581),(658,1062977070777794724),(661,113260906021007),(667,495453140528185385),(668,387322213545590788),(671,1071984270166769830),(673,125906229469331),(674,9408695258289840373905),(689,70126220825214540153864254),(692,68726725025851),(693,468396903785209861),(694,468400752277233669),(695,140203236311206),(699,1639370194458083372),(700,1639378441399214124),(705,127556302168104),(709,77380587498742194661343394),(710,1135037413527748780),(714,1648378493358686254),(715,1648386740299874350),(718,5192923327529889717900547305373858),(721,1153049061848645807),(723,77380587539267994372153506),(724,1144045712428351662),(729,55531041890309),(744,56631627259945),(746,292768064666411045),(760,1148553160883421371),(768,1824016129040433228),(770,9445872513900546457788),(771,108309143945317),(772,1153060608667254972),(773,1139544861982810300),(774,9002880406064584867988),(784,1153061708313116862),(785,8523595835),(788,1148557009711014095),(798,213856219611140),(799,130857387475110),(800,216055242866692),(801,218254266122244),(802,122058542899350),(803,1751958533056086060),(804,222652312633348),(805,3318039),(806,224851335888900),(807,99515869855891),(808,968375086297038996),(809,69826371133527),(811,3252501),(813,3318037),(815,7305658333200229924999),(816,101709120962600),(817,3350807),(820,3350817),(822,3252517),(825,3252519),(826,30829305680793252013326340),(827,1769972931565568044),(828,30225359338369546704797702),(829,1783483730447679532),(830,1769972933713313868),(831,1819512527466643500),(832,1842030525603495980),(833,262474118076930293647676858374),(834,69825297096763),(838,140203236565190),(839,12684009508),(840,6912745519),(842,3318087),(843,1806001730732277836),(844,1824016129241759820),(845,14610384314611744284750),(846,1801489334743498770),(847,3318097),(848,15503909011),(849,2150158271677774314968939657306158),(850,80273342496875),(851,756685010740740136),(852,1026900988382969956),(853,57181517570055),(854,1580821749363753036),(855,954843394345042004),(856,118208842612884),(858,6912393223),(861,201761591705604),(862,864771401797632064),(864,1134987379439861884),(865,1143994578694602878),(866,963850593599782998),(867,1139536614974324900),(868,55528894308372),(872,1035908187637710950),(878,68723436593188),(881,16980222145),(883,15503990919),(885,972883633726718085),(887,1008886589873487968),(888,810728206269186100),(889,56631627399206),(891,77380624464302782478155950),(893,37480611406061045989883948),(895,15503909014),(897,60480052568102),(899,110621398427143339019583548),(900,1139531666433941652),(902,46732801286149),(903,869298094323564692),(905,1153060608197230779),(909,8449581680389628854325),(916,17181712606),(920,55529364168745),(927,17181941985),(930,15369773189),(937,10625756967759218442281),(940,604183655912805809705442263188),(941,140204712960181),(942,9445804950009323200717),(943,9408852910117267865652),(944,12953395366),(945,118211795656837),(946,9445746397716005191887),(947,73752887558569537844977832),(948,3911092592480805240836),(954,1153060607929073880),(961,617050326775963686),(967,1153061709118496958),(972,140203236565158),(976,1157564204535513140),(980,1099008066954502340),(982,5838979091),(984,95118830026900),(985,134153372082354),(986,747666814557536356),(987,1013432525396541492),(988,1153061709319676109),(989,1148539965267435670),(990,17114530007),(991,103366240919692),(992,116558367064148),(993,123709488226454),(994,14295670917),(995,9334935305786890158132),(996,101716972797992),(997,106115691282594),(998,119309091897396),(999,140204712829121),(1000,1098999269854716085),(1002,114358941237381),(1003,9445881510652762488994),(1004,14563410004),(1005,14563410006),(1006,1139544861513105604),(1007,119309897203776),(1008,127008090284182),(1009,139102718173389),(1010,77380661434362020106969276),(1011,120960776315061),(1012,9445746394416664862917),(1013,15101255815),(1014,8523595841),(1015,1148557008704020642),(1016,1153027619828400290),(1017,1153052362061512813),(1018,37480611406061045989883941),(1019,9999654948),(1020,1148536666665304214),(1021,32039854985043497118449708),(1022,139100570427539),(1023,968383332164452484),(1024,9076843046387410395302),(1025,1153061705292906672),(1026,1148541612990840974),(1027,140754468692149),(1028,963872030854643752),(1029,9999908916),(1030,1044953874564694152),(1031,140754468577468),(1032,97866602414227),(1033,127556302217379),(1034,125909182636167),(1035,1013428677844189334),(1036,9445872507302470000848),(1037,140202833805520),(1038,869298644079460514),(1039,77380550686333686760734924),(1040,1126021967399051411),(1041,8560158544446727987336),(1042,1099008066820260036),(1043,10134519894),(1045,1153060605781278896),(1046,118761551667348),(1047,118757323341969),(1048,8523358246),(1049,118759604945029),(1050,76775054650753708889129102),(1051,1044961022799683748),(1052,9076897086833690108082),(1053,1652879343401680972),(1054,33551602663466231273193518),(1055,1153027620096901282),(1056,9445881522749001547998),(1057,90716689440836),(1058,1139516821281816738),(1059,1139514621721690274),(1060,436899746759057425),(1061,16980336855),(1062,3837377660034230853670),(1063,77380034150470326601253037),(1064,9445881518899099697314),(1065,1148555905367113890),(1066,1148557007630278818),(1067,633896635297198113816643600416),(1068,68725651284021),(1069,1071984268623085677),(1070,68725651382341),(1071,81919790981188),(1072,77380587633839737786450082),(1073,17114562779),(1074,9445602261634590720145),(1075,1148553160883396798),(1076,122602056810528),(1077,1148544911525945506),(1078,12818104342),(1079,120960574783635),(1080,936845491127328910),(1081,936843839980814476),(1082,9371909852130196578344),(1083,8043748802220791185540),(1084,9298023808193998979227),(1085,101165002981399),(1086,16980312277),(1087,120960977436820),(1088,1148517422661386385),(1089,125908511531215),(1090,292766963879641105),(1091,7121289990348714901666),(1092,8302025743849005637831),(1093,1044953874766004357),(1094,1153052362061488304),(1095,16912310364),(1096,140201625510042),(1097,114360954527880),(1098,990895283725566097),(1099,138548599619708),(1100,465521072037195040879723323460),(1101,38387490413869084560539692),(1102,9298131891834128990332),(1103,1153045214430691533),(1104,9408870925062982385760),(1105,1153045214162190541),(1106,14497022085),(1107,797227850733527078),(1108,972894630654935133),(1109,1013416031379955874),(1110,126459139391593),(1111,9261364504478491115668),(1112,1126004373065261234),(1113,1819512527936544812),(1114,108308875485220),(1115,120958897053844),(1116,118211795779765),(1117,1153060609606852796),(1118,118761551593653),(1119,125908511531156),(1120,1022418282630906004),(1121,8781690634858913120422),(1122,127558852305022),(1123,127008962699430),(1124,1026917481862799460),(1125,9408974510600371904551),(1126,1040455223477338247),(1127,9408974452874400833575),(1128,9076870068535266418886),(1129,9002984002597694808197),(1130,68726725238869),(1131,32038895677780574549164076),(1132,60480052568105),(1133,9261364533069014925476),(1134,1035947774888738918),(1135,981897982156111924),(1136,869298094524989503),(1137,17114341545),(1138,69825498669118),(1139,60480119693353),(1140,1148517422460141730),(1141,59380540940324),(1142,968371786755506323),(1143,14429888659),(1144,572010485097603104),(1145,140204712845502),(1146,1153061709319692478),(1147,9445881522747390746814),(1148,122060287959238),(1149,999903580948406407),(1150,140204712845505),(1151,68726255427661),(1152,120960709206197),(1153,1026918033095172228),(1155,57181517430825),(1156,122060489080982),(1157,981897982156210240),(1158,5838807047),(1159,1144034165945630846),(1160,9408979023552426025150),(1161,140200686092464),(1162,792728651904958600),(1163,9408974512256620175567),(1164,122060287959175),(1165,16912310332),(1166,139103322210511),(1167,38085074315869460290191404),(1168,972895730905170070),(1169,8523227183),(1170,69825296998447),(1171,10847144917140509089798),(1172,1148544912331382946),(1173,1148557009711120606),(1174,1148557008100319422),(1175,3288719398),(1176,140754602934447),(1177,9408979010358152175778),(1178,68725651152941),(1179,563007134804648013),(1180,68725651284027),(1181,140200551743650),(1182,563005484933021741),(1183,1004420927289540672),(1184,57181517045767),(1185,57181517258799),(1186,1148556459484610662),(1187,262473817100029646078455365636),(1188,468430992605569056),(1189,468429888999825413),(1190,1135029716073300092),(1191,9445881511203122577584),(1192,55528894136325),(1193,8523702366),(1194,68725181653069),(1195,69825297129531),(1196,141295700901952),(1197,117110941851817),(1198,1153061707843354814),(1199,563009333223759925),(1200,247607655189311302961283088390),(1201,140203236540631),(1202,58830852235300),(1203,108312969494662),(1204,14905446628856040955950),(1205,1026940575633997924),(1206,1148555359436914878),(1207,127008023158934),(1208,562985691710447648),(1209,1148544913472413864),(1210,69825498570814),(1211,135255434215631),(1212,9445881522748866920621),(1213,1098979476296286377),(1214,113811265822860),(1215,8412683654554367066212),(1216,1153061707238989974),(1217,68725651415117),(1218,102266461036706),(1219,32947139744651717431099436),(1220,33551602663459632861003820),(1221,517521505343009488080813179022),(1222,1148553160413692070),(1223,9335043388883439091857),(1224,140204712566957),(1225,981902380337037398),(1226,1148544913472413846),(1227,9408947493957323702462),(1228,2576128491365168170659189591752748),(1229,1071978770998018190),(1230,56631627472937),(1231,70126110225840184721842312),(1232,127008492937429),(1233,8560329700476840444040),(1234,1040450275608494216),(1235,113809185407112),(1236,126459138875433),(1237,15053020599040051159118),(1238,14315123785353289572356),(1239,633902378211985201893505482950),(1240,15369609380),(1241,14942434715138039472204),(1242,1004420928631717972),(1243,972886384317898888),(1244,1004420928095387712),(1245,56631627399209),(1246,6912548886),(1247,4094124070),(1248,1108007568552812567),(1249,562985690770808864),(1250,70126110225840184721735812),(1251,8523358230),(1252,70126220951342272520454278),(1253,1044953874766020741),(1254,468430989316923428),(1255,1126034609769251003),(1256,10133946406),(1257,1324114371378741267),(1258,1153045214564942037),(1259,990904630581035153),(1260,114360954527884),(1261,140204713099439),(1262,122060220711062),(1263,468430990457823264),(1264,130303201706085),(1265,98531513050719485707272231),(1266,57181517520975),(1267,292766964148076561),(1268,1148538315999994054),(1269,8412683654553561759844),(1270,1148553160413692102),(1271,68726725025845),(1272,118757189099655),(1273,140752589619407),(1274,8191282194922742087814),(1275,69823350931503),(1276,92369111253032),(1277,14966317118),(1278,1153060609606852828),(1279,756689958543065128),(1280,14966317121),(1281,9445777926760882086064),(1282,7932856639454627004456),(1283,1026919682362122292),(1284,118759604945031),(1285,118761685311583),(1286,15101239489),(1287,60480119693359),(1288,118759605043335),(1289,1044942874816946247),(1290,936845491127328904),(1291,12684599388),(1292,9003056068993060610221),(1293,68725986992188),(1294,92368977051688),(1296,101165137272965),(1297,563000535318634528),(1298,9445602264933595562146),(1299,140754602959063),(1300,1144032512986611838),(1301,15101255873),(1302,1098999269854716037),(1303,972894630118359221),(1304,32947139582506186584784942),(1305,274855635860936928313903366196),(1306,1153045214564942039),(1307,120960776315013),(1308,117108055900296),(1309,1153060609606852813),(1310,1148545463832297679),(1311,1153061709118496990),(1312,17114521813),(1313,96216999362696),(1314,1139548160047980764),(1315,1153061707440578750),(1316,117110337618068),(1317,125908578640020),(1318,9371707178055021658238),(1319,1026903737162039396),(1320,828761848916770978),(1322,1153061708313141438),(1323,140754602811582),(1325,123709958095064),(1326,9408979015856448610466),(1327,1098997070630068372),(1328,98966181019700),(1329,1108007568621101191),(1330,999917878962151559),(1331,6912720937),(1332,1139538264443338916),(1333,1108004270018715783),(1334,21104030004188964766253810777286197294),(1335,9445804950007913455761),(1336,69825498636353),(1337,9999712309),(1338,123709890871443),(1339,139102651064525),(1340,16980304085),(1341,7969822201139136872500),(1342,118761685901447),(1343,140752589668572),(1344,9335065932723052249140),(1345,1013431976714764493),(1346,123709823844559),(1347,70126184012817578937352326),(1348,118209647952019),(1349,1144039660952993897),(1350,9445804952206936891567),(1351,8560329651540451713063),(1352,118757323341833),(1353,69823350931504),(1354,1153061706366836926),(1355,1237054),(1356,1044953874766020777),(1357,1071984270166909094),(1358,1013431976446263501),(1359,68723839246372),(1360,118759605313686),(1361,112711754195080),(1362,5838782483),(1364,2597141),(1365,140204712845487),(1366,234199826416320516),(1367,8560329700476370673800),(1368,129757741392005),(1369,1368126),(1370,1237030),(1371,14315123789751604518916),(1372,1044953874564677768),(1373,1108005919353659542),(1374,1044958823105200264),(1375,972895729361526931),(1376,118759605059719),(1377,139648111247486),(1378,140204712960220),(1379,1044953874766004393),(1380,959367887847833764),(1381,309517049787042102961060036652),(1382,869295894963937341),(1383,38085074315869460290175015),(1384,139104194699489),(1385,981901280825409620),(1386,38085074315869460290174998),(1387,954862636805177428),(1388,1040453574210543766),(1389,10000318548),(1390,38085258972469627871150124),(1391,1148553159339720854),(1392,9408911461862038323398),(1393,1013427026495864965),(1394,1148545463832068262),(1395,38387305887874955239481388),(1396,604186074354943536044875063464),(1397,140202632241302),(1398,999917878961578119),(1399,309517049860797544162566225926),(1400,68725651185709),(1401,117110337773716),(1402,101165137297553),(1403,7859069662060277170216),(1404,69825498636350),(1405,120960977109132),(1406,9445602261634255274146),(1407,123155436830816),(1408,262474420308385197304903254020),(1409,2576140873485902440573578494033964),(1410,140752589668557),(1411,140203236565207),(1412,68725651284013),(1413,314468810017979606455237853228),(1414,1022438075987951764),(1415,120958896726156),(1416,1071984268623061157),(1417,118207567528081),(1418,1008926177124515936),(1419,1153060608801571021),(1420,88255274473445787185610756),(1421,105563250786368),(1422,14610298741271156154444),(1423,1648378493358686257),(1424,120960574849172),(1425,14765695109),(1426,1022421581635739802),(1427,1112473780423393427),(1428,56628070391816),(1429,486445941139087401),(1430,135254830145686),(1431,77378373754336014845100177),(1432,15503843494),(1433,12818636841),(1434,454889953395261476),(1435,118761551495318),(1437,77380476696672316262072482),(1438,101165137297543),(1439,216062960484358),(1440,118759605059731),(1441,9445872513900344991932),(1442,1076487319165960318),(1443,68723436593172),(1444,9445881521099197178046),(1445,1139541010336301218),(1446,1148522920018280610),(1447,981899631423553588),(1448,486445391383175204),(1449,8781713156155114905767),(1450,436900846203306001),(1451,1040453574143295638),(1452,9408843893572164190248),(1453,32988905971753),(1454,73753035317191154867552389),(1455,486445391383273513),(1456,74357719601440902302277839),(1457,9445872510600199127202),(1458,1044953874766020743),(1459,131398552559657),(1460,1144040764491153513),(1461,1035953270701236276),(1462,126459139350633),(1463,124809201172684),(1464,9445872510601273245915),(1465,8117540287062857785477),(1466,139103053307988),(1467,999912929481638033),(1468,9335065932723455115348),(1469,127008962683044),(1470,7637807827212045525128),(1471,860289795288826018),(1472,14905446628855504027668),(1473,7859123705255805616180),(1474,378313914779222020),(1476,4161134633),(1477,8523210793),(1478,1008923424519667808),(1479,936828446482432135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743594,get4 s2743594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df40a184830295 0x17ac4fe44838126 0x20a62688a3e8fa7 0x24c2306c0df0c19) (w 0xc6c52b490589da 0x294e20a83ac943f 0x7723c1c24f0f05 0x24145a641dd8336)) (q (w 0x25940ee490594ae 0xb742b64a5982d6 0x11cc22342dd970a 0x23644ce8596954f) (w 0x11cc5b24b398d72 0x9a61348204969b 0x24340cd8aa51709 0x2d960cd828d0ad6))) (q (q (w 0xe9a5bec4371709 0x11cc5254b8780f2 0x2e461578a2e9497 0x16525c9c065020d) (w 0x165630b8613046e 0x11cc5cac0d90889 0x2e5625a8b94972f 0x1d82590c3671641)) (q (w 0x157c1d74b9982b6 0x2e6e1b3847300fa 0x1a0a12cc0eb04b1 0xa9c15483070606) (w 0x121c1648856973b 0x2b1431388579176 0x1d0c5cfc57b0bd2 0x105e20b8aae9743)))) (q (q (q (w 0x1d5c3a180e50541 0x157c41b4ba38e2a 0x15ec42b8ac48abf 0xf4c29048578bd2) (w 0x15243a643d387ae 0xe5422443d78e9e 0x5640af855e974b 0x2e9e2c986148abf)) (q (w 0x19ec32482590d69 0x29325d4c3031166 0x107c0094a4d819a 0x2bc5c24bab882a) (w 0x2ebe1b8844a975b 0x5c433b82cb0515 0xb7c0d186750ce2 0xa943d682a701da))) (q (q (w 0x13fc24084b88347 0x2ac09c813107aa 0x135c234845689ff 0x1e5c0b589648ce3) (w 0xe0c2ac85408ceb 0x97603a825c8ab3 0x259639e89ef0ea1 0x113a442c14d1109)) (q (w 0x166c468444f8ace 0x272e4e5835091a3 0xecc20f85a91621 0x6541ad4b1183e6) (w 0x1014025809a86b7 0x12e08081470286 0x6aa4e7c5c3139d 0x2ec629e853b00b6))))) (q (q (q (q (w 0x2ece2e485cd1161 0xc8253fc49b14fd 0x133c53f4bb58492 0x2ede217873494ff) (w 0x10bc3574bb98e66 0x1d925dec1531777 0x153c3be476589aa 0x10bc5694bbf8e3e)) (q (w 0x170422b4bc19326 0x2f1607b810e9787 0x1172338c5e50ce1 0x12844314bc78b92) (w 0x16941c48ae090c7 0xb541668b0a95c3 0x10ac13a80aa9793 0x179426b80389797))) (q (q (w 0x2f3603c86cc8073 0x1e403a80f10039 0x4440858a11179f 0x1a3402d879897a3) (w 0x179c1c088d097a7 0x2d6e16b8b5a91a3 0x2f562e489fb08b5 0x121c16485710bfd)) (q (w 0x2ebc46082970a52 0x23062f0818906e2 0x115a5d7c48b0761 0x132424b44578b9a) (w 0xe43614bd7898e 0x17f201cc3010612 0xbec3608bd9890e 0xbec3604bdb8592)))) (q (q (q (w 0x2f6c48086af1436 0x1d225edc6c50592 0x54c3b64bdd885e 0x57c2a04bdf885e) (w 0x1be42f3838302b6 0x139c27088de97c3 0xe9453589ca97c7 0xe0c2f386a108da)) (q (w 0x29ae0a98bb89397 0x7025f2c49d0789 0x59e0b38b51041a 0x1da63b489410551) (w 0x230e0af815b1185 0x2f921bec57b06f9 0x178414f4b51895a 0xb2416986e91016))) (q (q (w 0x44357815902ba 0x125a5f2c0150032 0x29e4388449787a2 0x132e35684ca94f3) (w 0xc2c2fd83d114d9 0x18542fe8613060a 0x2f945bd86a9118a 0x15545f0842f0d5e)) (q (w 0x56400a80110032 0x1af4182c7050e16 0xc2e00a80110032 0xc2436188270ff1) (w 0x5400c80110d8a 0x1fe62aa8be08d5b 0x163c1858711177a 0x1c1400a80110032)))))) (q (q (q (q (q (w 0x230e1c188c28617 0x17ec58f85731075 0x131c5bd86a9065a 0x185c3578be50992) (w 0xc143858159085e 0x2ef438887050612 0xc160088019002a 0x1be2536c42f0de9)) (q (w 0xc1638288c3060a 0x1b0c2f185550a79 0x56c382830b060a 0x4400c86bd02be) (w 0xa343784305802a 0x6405e80df0617 0x1ba2461c0150022 0x1584353816b0fce))) (q (q (w 0x111435483570a32 0x642fe84871642 0x11cc2a380150022 0x96c02f8b288fcf) (w 0x3a4417801d0212 0xac4353819b0552 0x1af40ac815d1592 0x4400c8015060a)) (q (w 0x230c3f34b1f88e6 0x1c4421786af17ca 0x4400c86bd177a 0x2f6422247e7802a) (w 0x1af421d8be508e6 0x6400a8bbd0e22 0x12a409c48c38022 0x741ee814d0dfa)))) (q (q (q (w 0x794127827b066a 0xbfc39886e500fa 0x56c0fa8b1f0de2 0x230c21d8be50402) (w 0x1aa45de87110d7a 0x640af8159106e 0x29b43f380150022 0x2f940ab830a83eb)) (q (w 0x1c440fa80bd085e 0x4400c86bd177a 0xde434b41f5802a 0x11ec058869d0016) (w 0x17ec2b985fd0e16 0x15245f2828b02e2 0xc1453c8be5051a 0x4436286af0d7a))) (q (q (w 0x20da100c0150032 0xc2e0af81590a8e 0x14a42b889ef14f1 0x80438085dd06ce) (w 0x1b14357815f02b2 0x5400880190d7a 0x2f6c25486fc8403 0x55c2f08901053e)) (q (w 0x57435782010dd2 0x4400c86c502b2 0x121c20e4157802a 0x1b1423584d70bfa) (w 0x80600a80190022 0x1bf410088310e29 0x66c17d87111436 0xa7416482b10d4e))))) (q (q (q (q (w 0xc140ac815d053e 0x1ba40fa81570d7a 0x80600c80150022 0x1b0a1bcc0d70dd1) (w 0x296c37e441d8f7a 0x17f425d84870922 0x64236841d0fda 0xa5c16480150022)) (q (w 0x6435e871102b2 0x274220ec0150022 0xdd4236845d0d5a 0xac4353819b0de6) (w 0x176c2ef86a9083a 0x1b141bc82010b82 0x5400880190d7a 0xc1437481f502ae))) (q (q (w 0xd8c2c385288403 0xde62eb815f02b2 0x107627084e70789 0x11ee2f486271175) (w 0x14a60af81590d8d 0x29643618ac50e01 0x5400c80111062 0xb4c38884b70336)) (q (w 0x6400a80110d7a 0x26a2c3c3050a9a 0x209c275814b1626 0xa3405e88310d86) (w 0x6400886c503f6 0x2ccc0cd83b3002a 0x1af418286a70b0e 0x26e00c80150022)))) (q (q (q (w 0xdea0fdc4ad1505 0x2db21bdc0bf0182 0x161e29681591362 0xc2434bc9b30c2d) (w 0x189c31987150dfa 0x25a41e3870b101e 0xa3416482d30e22 0x1ac234ec6910e16)) (q (w 0x6400886c5104e 0x6841bd46ad802a 0x1ab404d46c7854a 0x7d4100869d017a) (w 0x4400c86bd060a 0x1004230409b802a 0x1794596469d8bca 0x52a3f3c41d0d5b))) (q (q (w 0x1f9c361469d8d3a 0x5400880190612 0x55c363828c9187 0x80404d88271186) (w 0x1af418281f50d8a 0x1b1e00a80110032 0x296e08586b10569 0x116253cc84b0789)) (q (w 0x29e426a8889152e 0x1af42358039095e 0xe600c80150022 0x9fa444c433048d) (w 0x29e4388427f817e 0x26c10086c705a6 0x6435e81f50d8a 0x2c6253cc0150022))))))) (q (q (q (q (q (q (w 0x91c1bd8001128e 0x192c53382a50342 0x26ac33d866d12d2 0x29e41f3870b0d02) (w 0xe437e83050d22 0xb2c16882d30e22 0x1b1404d82010d8e 0x6435e81f502ae)) (q (w 0x230a01cc0150022 0x1b1404d8039104e 0x4400c86bd03ea 0x10044ee4039802a) (w 0x26e18084e90296 0x26c1e284e31211 0x6b43fd409b8602 0xae4107870b0862))) (q (q (w 0x1c020abc28d051e 0x1ac435381dd1362 0xf1c2c38157017a 0x1b1438581590136) (w 0x4441380150032 0x27d420081448137 0x77c372415788b2 0x4441380390d8a)) (q (w 0x26c5338019002a 0x14b41858b6c8137 0x5642ad8836835b 0xacc59b41dd82be) (w 0x1aa452c86e503bf 0xe40d6846703ba 0x1abc00a80190022 0x6436288270136)))) (q (q (q (w 0xe204dc0150022 0x2964372847303be 0x5456d41df835a 0x5a44a1800283eb) (w 0x70c5948aa5137e 0x28e2100c19b16ca 0x157c353820100be 0x6b40ef870103ea)) (q (w 0x1c2c00a80110032 0x2bcc37241df8876 0x10ec15481f50336 0x80604d81df01d2) (w 0x80415989bd0d4d 0x3a400a80110032 0x80601c809b03be 0x83e2a3854d0b05))) (q (q (w 0x26e04d820114d9 0x1aa452c82930dc9 0x540088019117e 0x1abc0fa81ad0072) (w 0x6b600a80110032 0xf120fac20f0071 0x142c24c84a50826 0x129444f42018a0e)) (q (w 0x136c26883c5041f 0x209a100c6310402 0x56456486f5085e 0x4401c82af02ba) (w 0x1b142368aa08527 0xabc56486f5085e 0x440ae81590072 0x1ba414980150032))))) (q (q (q (q (w 0xc165cc86e48527 0x1b9204dc09b0525 0x6bc04d429383f2 0x100623687bc8617) (w 0x2b2437a842f0d8a 0x1b0c0ac815d0dd2 0x4400a80190616 0xfa429b830489a3)) (q (w 0x6b424884f507da 0x6b60fa809b0072 0x1abc22980e903bd 0x6b437c842f06ee) (w 0x26c00a80110032 0x1b144138292835b 0xfcc26083ef0a6e 0x13440fa809b035a))) (q (q (w 0x6b600880150032 0xa9c53380e90525 0x296435441df8602 0x10745cc83790d4e) (w 0x1b142f281df1222 0x13440d68711177a 0x6418586c303ea 0x6b601c8011002a)) (q (w 0x239a0efc42f0df1 0xe404d83050b22 0x289c36241f583ea 0x18c410086f5085e) (w 0x1bf423a81f50d86 0x640088039035a 0x77c37a41ad802a 0x26c40ee87e703bf)))) (q (q (q (w 0xaa44ce80e90e02 0x1a9c0cd809b02b2 0x1b0c01c81ad0566 0x4400a801903ea) (w 0x6b62598b968137 0x2f820eec9e30a65 0x5642a98b7b14da 0x80624885f883eb)) (q (w 0x2b22149c4990a0d 0x5760ac815d055e 0x205a182c94311ad 0x4c2185c46b01ee) (w 0x2f44544377810a 0x122c26087fa86f3 0x11c419b43e98926 0x10764598332866f))) (q (q (w 0x134606580db0d89 0x136e03780650d89 0x14ce03480730d89 0xfa2033c067171d) (w 0x13ec27c822b0606 0x2dca115c335065e 0x293408543e98076 0x44229bcac3021e)) (q (w 0x14de29b80dd005e 0x5843fb80e50e85 0x160e3bc88bf0abf 0x161e25984a10025) (w 0x22e2358c4a907d1 0x1e740b0818f116a 0x63e3bc85831516 0x11f41fe84b3121d)))))) (q (q (q (q (q (w 0x11242e0845d08b6 0x119401b803b07d2 0x63e3bc80f7031e 0x14621fec2b10ca1) (w 0x1e740b087e116d2 0x119401d8a2906ae 0x2c3201dc7790b06 0x1b0c2ac847d016a)) (q (w 0xbc02681cd121e 0xe941d58415083e 0x179c4b783831342 0x7362a38b6908ca) (w 0x2b722acc55f0ef1 0x157e29a85310466 0x1eac1ba83890f4a 0x13a45e1465187ce))) (q (q (w 0x12cc250890f0ca2 0x1d0c2ba85fd059e 0x112424385e10a2e 0x7340b08559088a) (w 0x160c3ce818f0076 0x2e543d7418f8ef2 0x11943bc803b031e 0x83419a403b8ef2)) (q (w 0x12d409c418f8426 0xb2416b80330f5e 0x2e8c150828b0322 0x81c3ab81610e2a) (w 0x64615382a9159e 0x73605a80b90261 0x165a150c2cf06b5 0xfac20845838d76)))) (q (q (q (w 0x14da208c4fb09ee 0x1b0a29bc79308e2 0x2a2c220865180d6 0x17c396825b038e) (w 0x1e4370807d038f 0x42235dc161005e 0x1b1e06c84731586 0x5840be8a9f0e85)) (q (w 0x1c2e3bc81530f5e 0x1d0c1588ac3020d 0x1c460a987af153e 0x1aec06c81610e16) (w 0x28c370470b8ef2 0xcd44428205049e 0x4e415f82c90436 0x1b82051c7150266))) (q (q (w 0x2643fd80a509de 0x1cc2052c7ab044e 0x1d0c3ce87e785a6 0x4c240bc183030e) (w 0x205c1028115142e 0x12f4260840b014a 0x288c49c84fb121e 0x121c25984a109ee)) (q (w 0x54c3d787150146 0x11c435840a38066 0x1cb436380a30f26 0x1e1c06c86bb0e16) (w 0x1b82051c7790076 0x1e4c44282051486 0x11c415f82c90436 0x1c541f481330272))))) (q (q (q (q (w 0x296019802f01b2 0x243c0a689a70dc1 0x12a425984a10f26 0x1cb40178033014a) (w 0x1b8210dc6c7014b 0x29410d81c700f2 0x296051877902c2 0x71e06c81610e21)) (q (w 0x86e09988790271 0x71c019817d02f2 0x5e606c832302a6 0x1c443708033134d) (w 0x12843c9890f029a 0x5840bc84a90966 0x53429b403381b2 0xcc0ed80770dc2))) (q (q (w 0xce3bc80a3014a 0xa9a051c0370dd5 0x64414540a595aa 0x1eac0748ac30302) (w 0x256c3a180d902c2 0xb2413b41798eae 0x1c5408987b10516 0x41c03486c302c2)) (q (w 0x1d0c06c81790786 0x1d5c3bc82b312b6 0x44c32841798066 0x606143818b0f62) (w 0x6043a182af1491 0x5e401987571472 0x65448f41818ef2 0x24345c28aa50f5a)))) (q (q (q (w 0x1d0c147828b16b6 0x7c0178107055e 0x1d5c0b087ab0302 0x1ebc0bc872d0066) (w 0xec3c3877902a6 0xee06c8778805f 0x3a41458b5b0149 0x1cb401981610f56)) (q (w 0x1de40a987af02f2 0x6463b382728303 0x23043e582ed068a 0x54c3d787150306) (w 0x1d0c56182af0bc2 0x5e401987570302 0xbe2ac802f0ef2 0xfc2019c4cf08b5))) (q (q (w 0x128422341798706 0xf61b8803c8303 0x197a0e3c0d9066d 0x24441a84830476) (w 0x9de254846283b7 0x13ea15fc62d129d 0x1bc219bc49112aa 0x3cc22e43c380d6)) (q (w 0x21dc1bf801287d3 0xfdc1ea88de87e3 0x202c223446388fa 0x422241c43b090e) (w 0x3cc378453781aa 0x237a328c0f90ab3 0x106c46f465f8946 0x21c21289d88d63)))))))) (q (q (q (q (q (q (q (w 0x186427983328d77 0x106421188de8d8f 0x1c2e27583968dd7 0x235a18cc31915f9) (w 0x237a388c30d061e 0x99c1704715884a 0x1c2a3d8c7f1107e 0x1cd43a185e50dd2)) (q (w 0x107c50147f1885e 0x99c42285a6902f 0x20d620684f48b4f 0x1ea241bc2850175) (w 0x118c1d248778afa 0x237a43cc9a10706 0xf64441841f0942 0x1cec2a687171736))) (q (q (w 0x151c1b383d910f2 0x227e03e89a490f3 0x107c1fb84e311bd 0x2dac50389a1113e) (w 0x110a43cc46510f2 0xdc22544438966 0x15fc2fc818b090e 0x1ea429387410ae2)) (q (w 0x14b42ee85110f8e 0x1eea01bc5510a1e 0x10bc39947a997c6 0xe8e1d184448f77) (w 0x23e244fc14d0e5d 0x29ac23188a988da 0x12bc39b48b587ea 0xf5445a865e917f)))) (q (q (q (w 0x246421581568cbf 0x2dc39a80f708da 0x1cdc23184870816 0x197c1ea84b90902) (w 0x16b42d5861a916b 0x2dac2a687171562 0x27a432883830e76 0x118c2f2846d08b6)) (q (w 0x197c1ea84b908fe 0x1ccc5db88b50e86 0x16ae24e86ea88ff 0xf545a784a108fe) (w 0x10cc1ad82a888ff 0x22d63178a3e8b5b 0x230623183831151 0x106c1cb889f0d99))) (q (q (w 0x1d0c2f184a111be 0x1ccc27d84f50986 0x1ba44608735085e 0xf5423184870816) (w 0x1cba2d5c5ab0e6e 0x226c38b82cd0ec2 0x14c42b981930336 0x84c29087390de6)) (q (w 0x172c2fe85f90ae2 0x1ea422d87430b82 0xe6407b847708da 0x1ba41ba83f10722) (w 0x1d041ea8463090e 0x16ac39d847f0cbe 0xe46231846d11f2 0x19821ccc3090e21))))) (q (q (q (q (w 0x11cc452447f937a 0x52c0748a6108fe 0x128446f83fb0636 0x10bc39983d508c6) (w 0x16ac39d83910e6a 0x218c35844638e5e 0xf5420588490d9a 0xe4439a842f0e66)) (q (w 0x1cda231c463090e 0x1ccc231847f8952 0x118e1c88735085e 0x118c3a180b708fd) (w 0xe4439a842f0e66 0x23e21c8c4870816 0x158456344638976 0x16ae4a086b488ff))) (q (q (w 0x22a232fc84b14d5 0x211401646b189c6 0x1ac45d546b58c6a 0x11b403e83ad138a) (w 0xe0c50388790a8e 0x237a358cb6b14d6 0x1f4c46f46f39096 0x16fc2d183910e23)) (q (w 0x18d42d386b5102e 0x1ac42bd85470dd2 0xe4420a87108ec3 0x15ec2a388170b7e) (w 0x197c46f47118d62 0x1ea620f84150cbf 0x1ea42dc858f05b5 0x189c3a185470af6)))) (q (q (q (w 0x1d8439786b10e22 0x138c27488de8e23 0x1c5c2a687c68f53 0x15ec2888ab106d6) (w 0x143c39d47c78d62 0x151c38b8ae90a9a 0x21160a683328fa7 0x29ac39b87a114fd)) (q (w 0x21141848ba09093 0x2bb42ac489f829a 0x237c1d684030f86 0x11a421386e907e2) (w 0x109c52285b50956 0x151c39b87a11092 0x1f4c4c285ed0f8e 0x1ba435885d70af6))) (q (q (w 0x1b3444f871114d6 0x1c4412787d304f6 0x175c2bd87610e5e 0x2a02358c5470d62) (w 0x1c465358a450f86 0x1cbc388889f0e6d 0x9e432886cd0bda 0x1ba4558827b130a)) (q (w 0x93c2ad857b14d6 0x1c461ba89068bdb 0x29ac23686b108ba 0x1d86535871701ee) (w 0x127a2d3c6350b4d 0x127e53583d91106 0x172c28787610e75 0x15ec2eb85ed15d2)))))) (q (q (q (q (q (w 0xc243a145ed8ab6 0x1cdc2ad8b9f0666 0xfc23b0c5ed062a 0x10ac1c684211096) (w 0x29ac374814d0d9a 0x17b418a87370ab6 0xffc07b824a8f8f 0x13dc20584bb0b72)) (q (w 0x222a125ca6b09f6 0xfc4378841f06c6 0x1ba425d884b0206 0x29ac1c2846d0ab6) (w 0x24944f286a287ff 0x123c1ff895709f2 0xe0c39d824b090e 0x1d0c4788a6b0e7a))) (q (q (w 0x1f1c3b086b1173e 0x1ccc2f683150e6e 0x92e2bd855b093e 0x1a8c1d6840d1799) (w 0xf2427c89250816 0x11b4125846312ae 0x23c43b08a6b0e7a 0x1f1c2ad8b9f0e86)) (q (w 0x1ccc2f683150e6e 0xe445b8424b893e 0x205c2df85a311be 0x92c39786350d6a) (w 0x1ba42bd855b0bda 0x121c434424b8bae 0x3dc3d484588793 0x7e633081f887ff)))) (q (q (q (w 0xf9224fc09511bd 0xcd2045c3650116 0x255c4cc86a300da 0x13dc27c87430912) (w 0x8cc4fa84bb09d6 0x53429889490a6a 0x1ac439e83310e6e 0xe0c39d837f06ea)) (q (w 0xf1c366824b0e72 0x1b8c3978a770e66 0x22c378811301f6 0xfc420f8581096e) (w 0x29ac1c286e91096 0xd962f2892a80db 0x109c2348a810a05 0x122653587370f42))) (q (q (w 0x16f42b0819b0e2d 0x1b4215863504fa 0xdd4298858f0a6a 0x29ac1c1873b0d62) (w 0x10ac2b08a6e8a07 0x1d0c28e87168b47 0xdd4298858f06ca 0x29ac1c1873b0d62)) (q (w 0x792281c5030e5e 0x9ec03d85b913c2 0x163c0c985030ac2 0xdd435885310a6a) (w 0x1ce453583830e76 0x140e036842b0496 0x9ec2b0884303c9 0x64c29a453180f6))))) (q (q (q (q (w 0x1ec1d783570a62 0x92c39c86b10ac2 0x10ac1c1873b06ea 0x29ac281845500da) (w 0xdd4358890680db 0x1c5c53583830e76 0x1364244406d80da 0x1ee53587370766)) (q (w 0x1ec46f88bf0ec9 0x1cdc23487a11092 0x4745a5407b94d6 0x237c2518b630c12) (w 0x92437482e9101e 0x189c535892d06ca 0x29ac3a184eb0e86 0x92e44982e8823b))) (q (q (w 0xe7222ac46d08c5 0x88409b44638612 0x118c366808700ce 0xba458742218592) (w 0x21c03389d90de2 0x22c11088850d9a 0x160420f86e9096e 0x19e08e871700f6)) (q (w 0x1ee22c89190ab1 0x19c2b0846d1531 0x19e0368a6b083e 0x197a08ec46d07fd) (w 0x1b8c397406780ce 0x19e53586f300ce 0xecc036811d14d5 0x139c1b2406780ce)))) (q (q (q (w 0x1544468406d8b3e 0x17e45198612823b 0x88630b85fd0572 0xece28583910a0d) (w 0x16e42df862f0b51 0x1ea41b084428913 0xe1422e84590b82 0x234a221c0fd08ca)) (q (w 0x170452f450381ba 0x14d41ba83e907fe 0x1bc439d80cd0336 0x1f403a86ff0e2e) (w 0x21e407b84670886 0xffe405810887d3 0x119c07b83e90876 0x141e0718b8287d3))) (q (q (w 0x23b2298c4b30f51 0x8d43d4411f823e 0x120459345318a62 0x1ec32883f108b6) (w 0x1ba422183690de2 0xda4328407b8a62 0x1ec22385c108b6 0x1fb4110407b8a62)) (q (w 0x12fc57382a68903 0x15cc24084c50902 0x17f42fc80e90426 0x121c22d87410e72) (w 0x11142e085d90bba 0x1cf439b807b0892 0xf0203dc4a90a62 0xfc41b484850172))))))) (q (q (q (q (q (q (w 0x170c5e1845b14c6 0x1ec22384450b82 0x194203dc5310dd2 0x170422d844506da) (w 0x12cc03d8a5f0a62 0x18e4107407b80f6 0x1ec22185068173 0x133c26a88de80f7)) (q (w 0x11162508afa8887 0x1ea240c091014d 0x18bc4ae407b88ca 0x156631387b88a63) (w 0x16a615d821716fd 0x26321cfc39f08b9 0xf922f6c5c50b82 0x2862041c36d0106))) (q (q (w 0xdb62a985df0a1e 0x177c0c282f9053d 0x1826217871e85f3 0x11e441e46518e3a) (w 0x185c30a822d07e6 0xf442fa891b065a 0x197e16985fd13de 0x126624c84a506e5)) (q (w 0xeaa12ec47304b9 0x1a8e1a983510aaa 0x28c2358c3611571 0x10c15446b58572) (w 0x1c1c1e8883a8087 0x17f423c85fd0bf6 0x1bce30a861707e6 0xefa383c0f51725)))) (q (q (q (w 0x5641dfc57b0ab6 0x249c154415f82be 0x8342fd4761854e 0x184a3b2c2d5065a) (w 0x5223d0c617046e 0x18bc50f47a9822a 0x129e2538b788f73 0x141a069c5e101a5)) (q (w 0xa1408f450781ca 0x1f1e23a89f2823f 0x2f3a306c5e10c19 0x189c4bc47d3809a) (w 0x205e2ad88169077 0xbca0bcc46902f1 0x12dc2c542f38c56 0xb631a802c8b17))) (q (q (w 0xf2315c4ed0d39 0x159435a403d81c6 0x1ad62b389888d3b 0x59a421c15b1395) (w 0xfec4c541678a96 0x21262368a5a8a97 0x21a63c38a930e91 0x21e63d185490f35)) (q (w 0x86a441c427057d 0x18e4394421b87ba 0x222e2b289648e53 0x142243bc36310ed) (w 0x20a2284c49d09a6 0x22414c62d0bde 0x227e31c872908fa 0x14f2454c86b057d))))) (q (q (q (q (w 0x178c2e788530476 0x230620c8408917f 0x704106820b0bf5 0x844145416582ca) (w 0x17f2105c2d70bf6 0x10bc3b7420d88f2 0xf92468c77d1187 0x1d1a1f2c08d0b0a)) (q (w 0x24bc0e0458597ba 0x154c1b5852691a7 0x36e06d870e8aa7 0x1dfc21781530ee1) (w 0x18cc3ba84d911db 0x1dd423488ec8eeb 0x18e1f780628eeb 0xfbe1f683eb0c25))) (q (q (w 0x23c639581530e39 0xa4a487c4e51211 0x1d429b429389a6 0x1fa63f48abc8a6f) (w 0xfc2488c4a9146d 0x127424241fb83f6 0x2145e54925822e 0x9e4159834c924f)) (q (w 0x24be0c98aa49257 0x10a24a0c6911751 0x139430f442980ea 0x15541c749478bde) (w 0x10e0208042871f 0xe324a7c62f129d 0x193c214438d8706 0x225a06fc0df0212)))) (q (q (q (w 0x76a06fc0df0f8a 0x11cc06f41db89da 0x10bc07b878481bf 0xff2327c0df0eee) (w 0x1ddc217878501ee 0x22ba1fec0d701be 0x11b456048978b86 0x2afc36048af81f2)) (q (w 0x11b41578295115e 0x37c3bb842f0f0a 0x1a8459487a2852b 0x1b7c02f842904b6) (w 0x193c06b8b130212 0x1e1423682950eaa 0x37c3bb872b085e 0x152428a40df87fa))) (q (q (w 0x1e2ad8006852b 0xec45738663048d 0x270a1fec4310866 0x2eac23f442984ae) (w 0xffc4318a6106d2 0x11fe38b807d0e66 0x42a28ac4271035 0x97403586f1019a)) (q (w 0x9763e6873307fe 0x298406e80750221 0x11fc0d982b504ba 0x97639987cd0646) (w 0xe441d7838f074d 0x29841b480751646 0xffc1c7c3e901ea 0xe8a23fc7330f72)))))) (q (q (q (q (q (w 0x2e942b743a38722 0x71439d81930bda 0x160a2b7c05f1652 0x67446c899d02da) (w 0x253a2c1c19b0386 0x1cbc2c1873b0aaa 0x1cd4127825b04a6 0xe8c2b7860f07d2)) (q (w 0x3342208739140e 0x2f3438b86f1015a 0x17c03e807500d6 0x442129c7330f9a) (w 0x97439743a381b2 0x8941f1858c87d3 0xecc05c87b6844b 0x130c245822087c7))) (q (q (w 0x110626187a08443 0x29ea2b7c31b0a61 0x160e5e6846d115e 0x18b4107875f0765) (w 0x17b631689d4841f 0x9a2327c4eb0c35 0x1e402c426984ea 0x235202cc459070a)) (q (w 0x9d635b83b10aee 0x198e2fc869d0bf9 0x71a34ec08510e5 0x183c3f840318062) (w 0x16623680588ebf 0x1ede30b84bb04ed 0x11cc1ff85370785 0x260c27a43c38e66)))) (q (q (q (w 0x18d451243ff8926 0x191632282728fe3 0x206e41f85bb0672 0x1cea322c33d0c89) (w 0x151c2aa84550e22 0x12ec40d86450b72 0xe6430a86170b1e 0x15c439e86e90722)) (q (w 0x17f416485f90426 0x1d0c3a080f70922 0xe4639b87330ebe 0x12ec48c81030de1) (w 0x1cf429b83990c2e 0x17e4109846d01ee 0xe4439984910bfa 0x1ccc39b875f0e86))) (q (q (w 0x2ee438b80670e82 0x281c583873a8207 0x14d21c8c7170a9a 0x66c1ccc2a91382) (w 0x17944b9873b08ab 0x1d0c1c8871709d6 0xc1c32343919772 0xe4423185828a6b)) (q (w 0x1cbc5dc8717056a 0x11fa081c7370206 0x1d0c21d87cd04a6 0x10ec3a183e90206) (w 0x66c0b342538206 0x20421c8cae7107a 0x120c40583c30b8e 0xf9c1f6838f016e))))) (q (q (q (q (w 0x10ec39e87cd0722 0xffc30b86530882 0xe3e03d87350986 0xe460d780370e75) (w 0x66c35581650c99 0xe44573883d0762 0x185c21b86530882 0x1ce41b384c307fe)) (q (w 0x1cd45388221071e 0x94c38b873d00f6 0xda0b2c1030e6e 0x1534503873b06ce) (w 0x40c033874102ca 0x28c53040378e2e 0x1f3403e810f03d6 0x1cbc21d80370566))) (q (q (w 0x1cdc03d873514e2 0x1cd4538872f04f2 0xdc2b0873700f6 0x198a051c7bb00f7) (w 0x40e2488309061e 0xdc0d980f703f1 0x93c42286cc82cb 0xc8c31d85b70b46)) (q (w 0x17e42b8856102ca 0x1cd408186150b1e 0x1ec39984910146 0x183c01b80670e82) (w 0x15f42dc40678e6e 0x28e20d871480f7 0x127a081c62f1255 0x1dc05580a9010e)))) (q (q (q (w 0x972051c0a304f6 0x5960338743085e 0xdc0b288e30e5d 0x1d0a01bc0670e86) (w 0x1cd423680670f7a 0x11c41074037806e 0x11ac1d94067806e 0x1ccc217873509ae)) (q (w 0x19e01b862d00ce 0x49437880730211 0x3dc05181570226 0x110c24e88df14ca) (w 0x2492051c037095a 0x141437580f717aa 0x1d0c184803709b2 0x9da051c0a300ce))) (q (q (w 0x19c3a184271402 0x28c39a842f0e66 0x2ee2051c72f006e 0x49601b847108d6) (w 0x1cea0b2c0e9138d 0x59422c83830a3a 0x1cd4092803709b2 0x19c3a18733085e)) (q (w 0x109c3db41f98e2e 0x28c0fc8309006e 0x1cbc0338743024a 0x28e26c873480cf) (w 0x18542c787f30bf1 0x18e409283e283f3 0x28a107c03700ce 0xecc1078733085e))))))))) (q (q (q (q (q (q (q (q (w 0xdc0338639024a 0x19e26f8276806f 0x1b12051c46903f5 0x2440408af50196) (w 0x1f2c05480ab027e 0x20637c8865067a 0x2041a283411039 0xabc432827d0856)) (q (w 0x642040c0790df2 0x9e417785db0b4e 0x1be41778635069e 0x1be413540ab855e) (w 0x285c44340cb85da 0x1be403e85611046 0x1dac2488279055e 0x1dec05580df12b6))) (q (q (w 0x2062065c0cb0c72 0x65446941258c66 0xdc15782988323 0x26c4453881683f7) (w 0x143c2a88bb0841f 0x112a110c5e30b32 0x5543bf42538bb2 0x109c2aa88a884bb)) (q (w 0x126c255899284d7 0xbbe1e6885c84fb 0x1f2c40e8185052d 0x9cc1a2433d862e) (w 0x42c03b82b48683 0x2444527434f8212 0x10bc3b7847101ea 0x42c22882b486cf)))) (q (q (q (w 0x1dbc06c847106ce 0xd9e1438323085e 0x1df453980f71091 0xd9e143832306ce) (w 0x2df21c7ca1b0f11 0xa341458027121a 0x1eb418383ca8723 0x19bc336865b018a)) (q (w 0x2df21d9c02702e6 0xcd427983c38092 0xe441d98af10412 0xa2c0138797071e) (w 0x230a1c8c789051a 0xd9c1c843cb82a6 0xcba1e6c3cb0f36 0x1e7436c8309029a))) (q (q (w 0x1dbc2338a41069e 0xd9c3c48a73071e 0xb4c07b82870646 0xd9e07a8a4e869f) (w 0x8144b581db0d51 0x52c08a81170226 0x2141b387010286 0x29c43ce41db810e)) (q (w 0x1f2c49d874d071f 0xaf405d43e38e02 0x24c04882050d52 0x25aa15ec7010286) (w 0xaf21f4c86309da 0x21403f812b06ce 0x13744b5412b824e 0x3f44f542bd89a6))))) (q (q (q (q (w 0x13a4271896a87db 0x110c538877c8887 0x11fe15e878908a3 0x11fc241c3670289) (w 0x1d34190879d0126 0x4ac3e5893b0576 0x21c0428701024e 0x284204412780fe)) (q (w 0x904124805d0143 0x3f400b814b0716 0x21bc09a86a9022e 0x110c049812700fe) (w 0xfb40a2412b810e 0x21c221812b0252 0xe3a095c09300fe 0x4a44b587891122))) (q (q (w 0xd9a094c4a10952 0x144050438b80fe 0x1741fa80a880a3 0x904124823d00a2) (w 0x45c00b838b0296 0x4a443781350d52 0x24c093807f010e 0x21fa050c12b0efa)) (q (w 0x29c43c441298942 0x2841f482bd0f3a 0x286043812b0efa 0x4ae49d84ed0291) (w 0x29c43be811f12fd 0x1e742288115028a 0x4d425487890256 0x1c040508205022a)))) (q (q (q (w 0x25ac04a807f010a 0x28604381270252 0x45408fc3670285 0x1aa4089811e8257) (w 0x9c4054824d009e 0x100c1fb812b040a 0x4a44b5809500fe 0x1d343e58087024e)) (q (w 0x47e38080850142 0x13402b854b0151 0x9c408980578d52 0x47c3d481490296) (w 0x254050874d0f96 0x214380812912d6 0x364093807f010e 0x44c03286a88143))) (q (q (w 0x110c15e814303b6 0x47e03f8367010e 0x81435480c9106d 0x1c040498091027a) (w 0x49e03f8367010a 0x21409383e3023d 0x110c3be82bd0f12 0x15c4b5411f810e)) (q (w 0x52c08b811304e2 0x1fc04381490f52 0x1c0404287cb023e 0x17cc14288b080af) (w 0x25ac10282e10d52 0x15c04a80930122 0x21c04287010f96 0x4bc458405780fe)))))) (q (q (q (q (q (w 0x1aa42f98821050a 0x24c048896b040a 0x21c0428701012a 0x1df2093c11f00fe) (w 0x1aa407e812b885e 0x49c0a4814b0226 0x47c050876f00fe 0xfd41b3805c8143)) (q (w 0x90411e80510152 0x1c0449d8205176a 0x7f41b382fc80a3 0x146380893b00a2) (w 0x1444b581170905 0x15c08f807f010e 0x120a028c0850142 0x1fc02886a90226))) (q (q (w 0x4b42424051823e 0x1aa416282c10176 0x24409d896b040a 0x14409f80950126) (w 0x21c03f811f0142 0x1df2028c701010a 0x1d343cd834f079a 0xbdc17082e9006e)) (q (w 0x24c06481310592 0x15e08980510e02 0x29c1ea83f712d5 0x4c409985a908fa) (w 0x15c0a280c90e02 0x15e1b3811300a2 0x1df427587ed0f39 0xb2453a84bb0722)))) (q (q (q (w 0xbdc01b8095028e 0x50c04982e90f36 0x4ca02ec7010226 0x1441b3805d0192) (w 0x25aa02ec0570226 0xfdc099847d07aa 0x5240a180a7016a 0x1d34170809304ca)) (q (w 0x44c028870100ba 0xfbc27a405d80ae 0x1e7421885f9130e 0x17f416b812b09d6) (w 0x25ac1e384bb0f2e 0x29d425b879b0f12 0x34404a896b0ede 0x50c243847d006e))) (q (q (w 0x4dc3df8131028e 0x44c02b805d039a 0x404281405180a2 0x1ac50440578bc2) (w 0x1e14217877680bb 0x171c2e18b3a8143 0xc5c2bf86f6816b 0x15da07ec3390f96)) (q (w 0x1adc332814f081e 0x2492080c6810c8e 0xffc573411f89a6 0x8e2093c20b0c2e) (w 0x8c42c9819f1286 0xc3c5d3412b861e 0x4be16785fc825b 0xd7a0a2c3cf06bd))))) (q (q (q (q (w 0x17e421f802b0a26 0x3dc3f0419f851e 0xaa41178b00839b 0x138422d41db854e) (w 0x129411a41fd8bca 0x51c20281428463 0x8e61ef858c846b 0x1e1c11ec42f0ef1)) (q (w 0x7ce0f9858c8493 0x1dc2118c46f0461 0x261a132c77f085e 0x5ac21f82ef0862) (w 0x17e42fe828f0426 0xaf6430803684e3 0x99c13982e1116d 0x60e0c180da8583))) (q (q (w 0x16ea162cbdf0ef5 0xf2c3be4339899a 0xd7e41c801a869f 0x4a1b3c2d50d01) (w 0x1fa21c5c4ad093a 0x7cc2dc438f884e 0xe46181897083e7 0x68a1e5c9d30189)) (q (w 0x9c32441a38452 0xa3416f88b301da 0xa941548aa50516 0xdee022837a879b) (w 0xc244e38831051e 0xa9c1bd82a487c7 0x271c0748b5686f7 0xfb616981b487d3)))) (q (q (q (w 0xa2c150c2d70541 0xfde07b892087eb 0xa8605f80c10541 0x9b2201c30907d9) (w 0x286a136c1b5121a 0x101624888990592 0x526049831f0291 0x52447482f706ed)) (q (w 0x23a21bbc0cf0226 0x10260a48131010a 0xe2e1c58a7506a5 0xaa2142c28506bd) (w 0xb4c146435f87ea 0x103e181853487eb 0xda221c369150d 0x27cc1b942ed85da))) (q (q (w 0xda05cc2930172 0x3dc0854293945e 0x1f3c47e865088a3 0x1794372839688fb) (w 0x11fe06c882c872f 0xe5e39684eb072d 0x1ee41b98361172d 0x8d2241c48710c6)) (q (w 0x1ac1b986a70226 0x11cc084882d0a6e 0x10bc38e448581b2 0x126e074890f090a) (w 0x17f42fc821315a9 0xa9c217871d0906 0x11f439583230e4e 0x126c1cb871f0e5a))))))) (q (q (q (q (q (q (w 0x1cb41cb871f0636 0x11f62768b58872f 0x2dda241c2731225 0x11bc05c449b89da) (w 0x18e438f842f0e3a 0x11b41fb449f9456 0x10bc38f84a586fe 0xfde1bf83f68957)) (q (w 0xffc2ba84350ff5 0x17f434284410bf2 0x13dc22086850202 0x17f42fc8213016e) (w 0x2c8c4fc84848203 0x185c1808101090e 0xfdc38f887511e2 0x1c9c255871d08e6))) (q (q (w 0x127c390860f0646 0x4061f383bd072e 0x1d8c48c8a0508b1 0x155454d43bd88ca) (w 0x1b8c4258372890b 0x10c621887fa8957 0x286c1ff86850426 0x12ac39584910bf2)) (q (w 0x127c39081010e4e 0x13361cb85930b22 0x9cc01b87c90689 0x1b9444d82b7059e) (w 0x84c16484bf0646 0xe5c24885f91436 0x45c54b8146897f 0x12ec25f83c706e6)))) (q (q (q (w 0x27a25fc3970c22 0x156c05e848908da 0xdcc391843f022e 0x4041e388ff05de) (w 0x1c8424885f90ae2 0xa9c1fe80e9093e 0x12fc189831704e6 0x113408086e50e4e)) (q (w 0x184425d85910a5a 0x286c24885f90426 0xe5c24f8721099a 0x27c255872a813f) (w 0x3a437f409f8202 0x1c9424281930552 0x10fa04fc58f013e 0x27fc0a343138a26))) (q (q (w 0x11b407b85371232 0x184c30a84bb0602 0x27e3048397013e 0x11041ff86850ff5) (w 0x183c393871f10ea 0xe5c2fc85fd0426 0x12265738616862f 0x4a42f08a5f06e5)) (q (w 0x226c16780370a0e 0x246439288ad03ba 0x1a4c24484bb1342 0x1c9c4c3867d0a22) (w 0x84c1648101072e 0x27c38e8465089a 0x1c8c25083d88957 0x12ac1e3857306e6))))) (q (q (q (q (w 0x27c38e8101062e 0x127c39085f90bfa 0xdcc1b081ac862f 0x27c38e810108ee) (w 0xfbc26284f4835b 0x127c39081ad062e 0x2ec35341ad872e 0xdcc2e3806b022e)) (q (w 0x27e41b08aa70212 0x11cc5918b9701b2 0x1114178808e862f 0xc5a047c3b70252) (w 0x1c7408081ad090e 0x27e04f88f1013e 0xda080c5551105 0x25f41b940e581ca))) (q (q (w 0x1684546861c835b 0xede275885086c3 0xdca06bc0d7006d 0xa0c01b43d989d2) (w 0x20c04886a68507 0xbfc10b822310e2 0x263c089811505c2 0x21c37281330272)) (q (w 0x4dc2d481428107 0x29c0268269022a 0x3443538091171e 0x1b944ec808301c6) (w 0x170c46d404d810e 0x1e9c0a987728107 0x38e15780368123 0xda0c7c18f13dd)))) (q (q (q (w 0x3e44b742179722 0x5de0bb80368447 0xda157c7b3006d 0xa6c01b429d853a) (w 0xbae17580368537 0xda14fc29f006d 0x1efc01b4297852e 0x386070803685ff)) (q (w 0xda067c0cf006d 0x178401b43ef8bb6 0x11de2ef8036888b 0xda156c2ad006d) (w 0x5f401b42b18562 0xa06140803682fb 0xda172c2e5006d 0x5fc01b42e785ce))) (q (q (w 0x6160c2803682ff 0xad20c4c189006d 0xa1c0c542b5850e 0xbee17d80368317) (w 0xda17bc2f7006d 0x22e401b449f917a 0x12fe42380368957 0xda266c8ef006d)) (q (w 0x264401b44f58ece 0x141e42a80368a07 0xda14cc299006d 0x2a2401b45139202) (w 0x152e3ad80368a6b 0xda2c1c759006d 0x1f1401b45a38ec6 0x150e2a180368b53)))))) (q (q (q (q (q (w 0xda2edc881006d 0x256c01b45df900e 0x6360c680368bc3 0xda216c42d006d) (w 0x23a401b45f39266 0x191652880368c23 0xda28fc51f006d 0x1fbc01b46518ffa)) (q (w 0x183630680368cdf 0xda10ec2870439 0x57401b467d9156 0x1b36387803682bb) (w 0xda374c2871091 0xa1c44540d381a6 0x86e143821a8dd7 0xda17cc2f9006d))) (q (q (w 0x225c01b40df81be 0x36e06d80368de3 0xda055c0ab006d 0x32c01b44d189a2) (w 0x20604080368197 0xda37bc97b006d 0x60c01b433d867a 0x15e02b80368307)) (q (w 0xda380cad7006d 0x101401b436d86da 0xdde1bb8036880b 0xda204c409006d) (w 0xef401b470f8fa2 0x136143804c806f 0xa1e21c80b10961 0x18e400480070759)))) (q (q (q (w 0x8843bf4007884e 0xef628785528443 0x1ec221cc6370e7d 0x12c637c82b30c72) (w 0x185430b83f30995 0x121c31c80088997 0x1be4071883e8013 0x18e400485fd0592)) (q (w 0x9c22a9c4390142 0xfcc2a982a50542 0x1c7c3c086150c2e 0x28400485fd0962) (w 0x4d2138c76b0872 0x108c25688a3020a 0x1ca426e84d31326 0xd2c1398349022a))) (q (q (w 0x9c418086f90c72 0x28400485fd0592 0xa840e140098872 0xadc2414105851e) (w 0xb2400482490df2 0x192c444876a84e3 0x12c438f81950cfe 0xa9413882130f02)) (q (w 0x9c621c80a10bf2 0xd2a0ecc0e903b1 0x66c3bf831b10d6 0x18c4258871f0df2) (w 0xade16480090492 0x121c15b81d90555 0x766004824904e2 0x1be426f8aeb0905))))) (q (q (q (q (w 0xbb407480090492 0xa3421e85fc84e3 0x66c135877e856f 0x76415b82710556) (w 0x1dac21c80a10df2 0x2412484b10e3e 0x66c435877e83b3 0xd2c154826b8df2)) (q (w 0x18c4258871f05da 0x76418080090492 0x1dac21c80a1056e 0x12c4135871e84e3) (w 0xc0413882c90696 0x24124863103b2 0x1e0c083426b8552 0xb845974271869a))) (q (q (w 0x18844c08aeb080e 0x1be401f84df100a 0x9aa15bc0e90c62 0x1c3429c40b38166) (w 0x9ac2a982b70166 0x2412481d90602 0x2ce3b584b10e3e 0x2dba0ecc0c10519)) (q (w 0xa7a135c53d111a 0x225430842b78592 0x11a44d142e185ee 0x10f608983b48697) (w 0xb9614082e5053d 0x23e21b3c2cd06cd 0x52417b448389d6 0x109c0db41498812)))) (q (q (q (w 0x17ec1068496836f 0x2a3c229420d8bfa 0x14643b744098552 0x17bc270861a892f) (w 0x173414e44b18bca 0xbbc0cf44dd8b82 0x154e248819f887e 0x242a30dc0f70dd1)) (q (w 0x18c637683f114a6 0x10cc15485ab0a71 0xd8c2be88248b57 0x11b407c81088c6f) (w 0x3241da46ed80d6 0xf3c1fe471181aa 0xf442bb43cf887e 0x15de16985fd13de))) (q (q (w 0x10ec24880b30ef5 0x1c5e413810a8e2b 0xdec145840f1359 0x26f438f47258182) (w 0x15341108bbe8e5f 0x8dc15242218e3e 0x238c3c347338466 0x7c434583108e6b)) (q (w 0xaa4074827083e3 0x1dfc146819b017a 0x99c43582c90442 0x1be4317834d0692) (w 0x1cd43c3871f0636 0x88437c82988443 0xa0c40842218f0e 0x9c6141829a84cf)))))))) (q (q (q (q (q (q (q (w 0x1b1214cc0d70221 0xa0c1a6c827167a 0x35c14b829b0312 0x209a345c2c908ee) (w 0x15740f547358312 0x5fc2a18533049e 0x98407381e08e6f 0x137c11f862481cf)) (q (w 0x64c3bd81e10dee 0x21a4154814d0602 0x1b541918335065a 0x1a2c37c80e901ce) (w 0x137437885430a66 0x11dc06b829d0502 0x35c083873702fe 0x209a073c5430a66))) (q (q (w 0xef43bf41e1801a 0x78407486c50e5e 0xa74141847701ce 0x1cd423b81e109a2) (w 0x98606b870683c3 0x134226ec1e115e9 0x42a130c4dd04c2 0x1b5444280d70fb6)) (q (w 0x39c38f868b04c2 0x209c08340e783c2 0x1b340c4834c83c3 0x35c15782ed0506) (w 0x39e073874908ee 0x22342a887310ef9 0x139448989930592 0x1be4298886b0b32)))) (q (q (q (w 0x9863dc831b0c5e 0x2bc29c8047120d 0xaa4164828d0ad6 0x9843bf854d0336) (w 0x40c38f86f903f6 0x243c4c940478636 0x93c0e081611362 0x3a43be80471226)) (q (w 0x66c2a682a90ba2 0x1c7c3dc82610efe 0x1be40fd831b0206 0x36452540478e92) (w 0xe9403583528207 0x172c4cb4261875e 0x23c21d2c4ed069b 0x109c13b44dd885e))) (q (q (w 0x2e631c80b884ef 0x2a12298c62d148d 0x280454e45338952 0x1c6429983730846) (w 0x134c13b40b98172 0x137c2f640b98172 0x14cc24c80b90e5a 0x27c38c40b988de)) (q (w 0xbb4140834084ef 0x130c30b8301055e 0x1b9438c8661072e 0xabe22280b90e42) (w 0xb8404284b30359 0x1b9430888630bb6 0xd062438aa6835b 0x394222814d09ee))))) (q (q (q (q (w 0x126605c8721055e 0x3a424d86bb06e5 0x24c12681930552 0x176c0d6831f0b42) (w 0x2a9a049c8630dca 0x1b2a126c4450966 0x1cb407284990126 0x2e439082af14e2)) (q (w 0x936072824c8127 0x1fe2ed807f12f9 0xec4340836713cd 0x1b2c0a684ef0722) (w 0x2640a589f900fe 0x89c18f824d06e6 0x12ec43186e50e4e 0xd9a04cc4bd0982))) (q (q (w 0x22cc197833304aa 0x53427786990762 0x18440d682070d96 0x24c26084bd0132) (w 0x3941578a710e5a 0x1c8426e86e50e4e 0x103430040938172 0xcbc277822b1166)) (q (w 0x5340c782d3029a 0x1c6405c87210e4e 0x1374049860f072e 0x12cc212804c8133) (w 0x24ec1348870809b 0x1f544fc849b15d6 0xdcc23e80950836 0x1b9404c86cb009a)))) (q (q (q (w 0x1c8a026c8630126 0x1c9c4cc81d71642 0x17f4245848707fe 0x1c84220809305a6) (w 0xc5a04cc4dd0172 0x17f4243809907ce 0x1cb443a827705a6 0x1c8426e844d009a)) (q (w 0x13606c80930172 0xf62049c7330c29 0x5c4143409989c6 0x1774391843b0516) (w 0x119c06c8487088e 0x2e6146804d0e3e 0x2e40d6c2d304ed 0x2e40d685fc8173))) (q (q (w 0x6b625985128173 0x93404c83f1006d 0x2e4026871f0dca 0xdc2508512806f) (w 0xde05c804d0e3e 0x2e601b84b50e55 0x28b404c891915ed 0x11943f180b90e12)) (q (w 0x1c7c01b872b0bb2 0x136451a4037809a 0x3dc02c404d8c66 0xfac13a405989d6) (w 0xa9402282a68133 0x133437686a6808b 0x3dc236853701ae 0x8ae42f829e8173)))))) (q (q (q (q (q (w 0x27c15a82b70bf9 0x1d445283a712ce 0x3cc22b8a1d0d4e 0x1f0c26a8a651786) (w 0x1cac1b983f10826 0x121c25784ad093a 0xcc2126c46d0dca 0x3dc084830b0736)) (q (w 0x1fac126846d143a 0x1ba44578710849b 0x1cac4258373056a 0x2e407b83f70772) (w 0x11b4372809f0e32 0xdc38e824d0e42 0x203c1b082e8813f 0x77205cc41f0b02))) (q (q (w 0x1a4c35c81dd8b2e 0x136257804c849b 0x2aac1db82e91075 0x27c30442558bca) (w 0xc2a01bc0370e3a 0xacc01b409f8706 0x9de1fc8b6084eb 0x1600280af1739)) (q (w 0x197a049c30f0125 0x3dc4ca42878612 0xace1c18670855f 0x50e11a852b0285) (w 0x8d6369842f0da9 0x17ac48e86371325 0x175c25789fd0b9e 0x11d428a42b78c66)))) (q (q (q (w 0x1f1c13e81ec861f 0x15c41341ed8c66 0x15e072810b0222 0x38c07380cb177d) (w 0xff426288348197 0x17e410980810daa 0x24dc38a87810bfa 0x38c073877d0196)) (q (w 0x32e02387868103 0x17f416484730525 0x32c040876b01c6 0x121c216427d8646) (w 0x1dac2f080e301ce 0x9f419180cb0102 0x20405587848103 0x2423880568103))) (q (q (w 0xc8c06580810ef6 0x7ac01b400981c6 0x17142e9829a80af 0x2ae0bf80368103) (w 0x1c120bfc0d708a1 0x11b40bf409b8136 0xa72004c00901c6 0x60a0bfc0cf0506)) (q (w 0x1fe4351418385d6 0x9f62368bc483d7 0x9c206dc18901b5 0x9c0df4271819e) (w 0x176c50a86108527 0x3d459e429b9126 0x1f62175cbbb053b 0x10ec10b802f15f2))))) (q (q (q (q (w 0x60c004828305d6 0x38c44383450602 0xbac30686cd02b2 0x1b3407180091206) (w 0x5dc13c8886842f 0xbae366815901c6 0xd242d885af0a41 0x61419e8351110e)) (q (w 0x20410b829d08ee 0x1b340ac82eb01c6 0x1db457c87788103 0x240c1a28301085e) (w 0x204069827108ee 0xbac07186cd0012 0x2064e782728013 0x38c04084f504e5))) (q (q (w 0x60c06d87cb110e 0x56417580e30012 0x5640fd40098d9a 0x56433e80090d9a) (w 0x1db2004c0e30d9a 0xbb400440818206 0x1a401b400981ae 0x34e398878880d3)) (q (w 0x7aa06dc1e7006d 0x38e236844d0d42 0x5661a88353136d 0x139c57085cf1169) (w 0x79e275856e8307 0x22344a78a951629 0x18742f786fd10d6 0x18bc2cc85e30636)))) (q (q (q (w 0xd344b141eb8aaa 0x68e0d182a483f7 0x85e27484e31629 0x9c62f485e50c9d) (w 0x2eb214ec3f30d69 0xa9c02282eb804e 0x123424a84ca862f 0x15cc17782948663)) (q (w 0x16445e4820c852b 0x83630a86170b26 0xbbe08980cf0269 0x56219ec5e90fc9) (w 0x27220acc07d08da 0x11b436243498aaa 0xb243024367977a 0x3a4145845d178e))) (q (q (w 0x66c5af82a90ae2 0xd541b3834911ba 0xeec1a98bbd0d8a 0x1aa40b583b50782) (w 0xd4c1854367806e 0xe462158b8686e7 0x1abc1cbc1d30b55 0x66c22683670956)) (q (w 0x1aa41a880370a9a 0xd541a9834911ba 0xd261da83c10776 0x1af436184630ddd) (w 0xd2431a86270c66 0x11b41c8801d006e 0x1f721a4c35306a2 0x1fe404d43678bae))))))) (q (q (q (q (w 0xe9e5dd83510737 0x26c01c85571025 0x153c0b5851887b3 0xe41ec815d006e) (w 0xe9c354835106ae 0xe9e1ec803682bb 0xd440ae81f50135 0x94c05e86c882bb)) (q (w 0x14a43548b75031a 0xdc37a863502ba 0x63601c86c107b2 0x6360c6842f0735) (w 0xd220fac1530d81 0xf040fa8bc102b2 0xd9c0c683bb076a 0x5661aa815d0d82))) (q (q (w 0x2b7a0c6c561006d 0x2420fac5e501ee 0x3943804091885e 0x85e26c821684a7) (w 0x142016c15f0059 0x1114387400f801e 0x57e5a8838a80a3 0x73a1a4c5e5076d)) (q (w 0x3c46441cf8aca 0xd462b3883c801f 0x1fa1bbc01906ed 0x5a4001407f8022) (w 0x9be13780368007 0xda0bbc177006d 0x9e401b425f84be 0xe2e2ae803684f3)))) (q (q (q (w 0xda1cdc557006d 0x9ec01b42ad855a 0x98e131803684f7 0xda03bc077006d) (w 0x1cc01b407d80fa 0x5f60be803680e7 0xda0d2c1a5006d 0x6a401b41a7834e)) (q (w 0x5ee0bd80368353 0xda0e5c1cb006d 0x78c01b42b18562 0x7a60f4803683c7) (w 0x6aa01bc1e5006d 0x6cc0c541ab8366 0x6ce0d982b48317 0x6aa0f2c9530911))) (q (w 0x179c2a0853b048a 0x156c1a98355048b 0x17e410981ce856b 0x188c2488a1b046e) (w 0x85c309861707fe 0x2178976 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262469584605138265085242023954),(2,32040297648336877597663251),(3,8302007719553414922376),(4,1581108),(5,220453289377796),(7,125356137914468),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,139103590424764),(23,139649050722388),(24,123709353435269),(25,9076811514592278274198),(26,468412297619251205),(27,8560081975006121230376),(28,1573027),(29,139647976980564),(30,8449568142649289932933),(33,73735),(34,507911),(35,140202094542912),(36,6308945927),(37,8006742707586993356937),(38,16980386007),(40,120960776314932),(41,122058542735495),(42,9371945897976021762183),(43,8560118009300698333224),(44,140202162274449),(46,14497022087),(49,8523472967),(51,140202833780944),(52,9195020328),(54,140204712845519),(56,38552277396536743466247048768114532488),(57,9195003944),(59,9731907624),(61,8781695140107338227888),(62,1122344),(63,1148531714164826164),(64,125909114552404),(65,1130533264211607716),(69,1062970472298815621),(71,8080633277118218895492),(72,8322375767),(73,1040431),(76,8275532635339926874530317626605612),(77,1884323),(79,15503990999),(80,138552828133500),(81,8302034752147771941026),(82,4649056923323774369814),(85,125905154768936),(89,1013427578131193942),(90,9445836453763620503714),(91,572010485164728400),(92,77380661434362020241186978),(101,117656200593472),(103,10000425012),(105,8412724156708671627305),(107,1220660),(109,8560118003803140194344),(111,16912449588),(112,10000310324),(113,1040449720550473860),(114,14295408692),(115,1031441974760751156),(126,5192925802200968673062973970260130),(128,140203236532400),(129,1876181),(130,2535563675179994834833291270717448),(142,127008962699471),(143,16779059419),(146,9335124485567065891024),(147,314474552821496191459453943861),(148,120410818969748),(149,69825968529455),(150,8523669551),(151,68725651234869),(161,855775748757307536),(162,490947339595644932),(164,77077212084469148891095092),(169,2072789),(170,140204712976574),(171,67103352950410354069995654),(172,80273342496892),(174,108311694327940),(175,1013431426019287174),(177,9224371956932157210771),(178,10134478913),(179,463926289976598566),(185,10773348923201055662084),(186,10773348927599370608644),(187,95118829191208),(188,127008694264004),(189,125905692565544),(190,90718635196456),(191,1098979475155214388),(192,1098998720098902164),(193,9408884439713444389057),(194,125905692565556),(196,125905155432500),(197,774709854475821097),(198,1908776),(199,562985691106353184),(200,57177759096868),(206,463926292795170823),(207,4612100396325907300372),(209,2150187988283678254020764377686056),(210,96218475716648),(211,127005338427432),(212,127004801294376),(213,95668719894569),(214,118211795853364),(215,69825901371471),(216,126455716831366),(217,105565531840553),(218,292768064666509353),(219,15101255893),(227,15101239492),(228,14942326625993236824068),(229,101716034101288),(230,15503917271),(231,4021840609816753848364),(232,3837377666631099293704),(233,468429892288323589),(234,32988906004525),(235,68726255263789),(236,46733271146501),(237,32040334510299826417188868),(238,906270640860244891070571855918),(239,14363033763),(240,828743704424513622),(241,8560118009300832780328),(242,4685896382570457301036),(243,140203236450497),(244,8560118009300832550952),(245,1148544913606451296),(246,139103322161238),(248,38085074315869460088864812),(249,623993719446414914264226988207),(250,17114521798),(251,918837137985609860),(252,77379812681405018283933758),(253,9408911461311678439614),(254,1148538315999994006),(255,1013431426019229760),(256,68726725288021),(257,1153060605781328048),(258,102266259734690),(261,8389042221),(262,21104029996760417651673346972628557886),(263,9445764402760879775782),(267,67405547462271422958436437),(268,1153052362061512877),(269,623988277988792413891719200821),(270,9372085527150213128245),(272,963876435478429782),(273,127008023158919),(274,138554371768461),(277,604171565252566992884712636468),(280,123709353992340),(282,117661972430864),(284,1135037413527888044),(286,139652204838999),(290,70126220951342272520175657),(291,152837888131090),(292,139652339761278),(293,9334989353934247829640),(294,118479379370171225795575854),(297,81922609545268),(298,9445881522748867141794),(300,218258896773124),(302,9408979005958091751510),(303,106114751782952),(304,70125667467944820164673668),(305,11879702568),(306,126458200227942),(307,82473305399348),(308,102266460979345),(309,5192905996973802632397758341185702),(310,2150150839201171137847782577160196),(311,11879686184),(312,1153061709319880919),(313,106115355779234),(314,12953526312),(315,9076843046387410673871),(316,12953460776),(317,11879456808),(318,14429913224),(319,1787975784867209222),(320,12550823988),(321,12013690932),(322,74357940935334443680751763),(323,572025878998425653),(328,15089914069593136472110),(329,1771072099552969424901),(330,68726389776461),(331,846777896022474804),(332,118759604944948),(333,9408776315384538136628),(334,4095636603756207259692),(335,9002857882567748780084),(336,309517049491786097645614063637),(342,106115287646248),(343,140203236507863),(344,12415565864),(345,140203236532439),(346,571997517085848239631731032105),(347,1139536614907363414),(350,77380587633839737316589620),(351,9408884439714115485872),(352,990898032773185684),(354,139103255052384),(365,8523726913),(366,1382790499314140938769099379110151792411951110),(367,55529699713069),(368,77077138351540447627845684),(369,139102448779348),(370,1098981124422664244),(371,139100906020916),(372,139100905914530),(373,378322711207911430),(374,12953559092),(375,120958896726068),(377,9408979022453518377122),(379,103915527094324),(380,9335083923479846879284),(381,16980090932),(382,9371945894126522908814),(383,103363959160884),(386,2150192940647449737105190322315308),(389,15101255878),(391,2089185),(393,4021845122214286106644),(394,139103590686896),(395,46183649419285),(396,9445881489759491457186),(408,314474552821491687309802381374),(411,563003285440143392),(412,77380034168461628520775712),(414,9445881522748867059900),(416,134154713989213),(417,140204712976582),(420,1153061706769203362),(421,8560329705424642769032),(422,1148548762098712766),(423,139103523487844),(424,4095636601008770613294),(425,896305396087570564),(426,124804368744580),(428,2150175606465360032560907158986798),(429,32038674240281149647765508),(430,2072801),(431,309517048311104395588531273732),(432,77380661420849021664755887),(434,1148557009174118615),(435,139103590695108),(438,127008962355252),(441,8302003196159423725700),(443,1148539960636350516),(444,972894630654484501),(445,387356301359226901),(446,139103724937380),(453,15638241320),(454,1044962121573073041),(455,9445777924562395652232),(456,118760544960657),(459,31435871794170389778997286),(460,9076798001586855796774),(461,15638257704),(462,436884902143926289),(463,9076847541739962155145),(464,1153061709319823535),(465,118761551495304),(466,1148548762098589886),(467,1335336),(468,1044958823105216708),(472,1837526928123871308),(473,2150183032292170063374123935244309),(474,923326993851793540),(476,563003285440045109),(477,932334193106534532),(478,1099005318040682629),(479,139103590695076),(480,986377388634980484),(481,423386199365951492),(482,119860593524899),(484,122610378350624),(485,727992162744884661440242425860),(486,32040260853939468195242022),(487,2576135922632255164794767042510868),(489,9003056068993060839629),(491,1035953271506542656),(493,477438192128532521),(494,108313439240333),(497,4685860351023786663972),(498,990906280989720749),(500,8523395679381877678145),(502,562985691710398505),(503,16980549684),(504,981902929958592674),(506,68723839246356),(511,68725987065933),(512,2089175),(513,572025876515299369),(514,455599717226260582550557196340),(515,131401304367238),(516,8560329651540451844118),(519,1751958533525987372),(520,12396648917279309037584),(523,8560329700476303057032),(526,14905446628855168466976),(528,139103590523025),(532,562985690569449504),(536,32039670517602760022933548),(540,16980385985),(542,923326994455773316),(544,69825498636335),(545,574473699433001616000639090821),(546,16443416628),(551,58830784634918),(552,118761685713044),(554,9076798001586855796777),(559,140202229817479),(561,572010483352412177),(571,16443547700),(573,140204712960188),(575,14497259725),(576,936845489248239751),(577,140202229817542),(578,130857387614374),(587,8412670117912800428068),(589,1148531717184864401),(591,118761551593524),(594,1761487),(595,1139534415615606868),(600,1153061708313092311),(607,1139514621251829812),(613,38387305914903150744666174),(614,14429610036),(616,963852242866847796),(621,963850594338021462),(631,563003284902903825),(639,5111704550177276009935982604419208),(641,140204712501300),(643,1148557007630123060),(644,140752589643984),(646,17181712597),(653,3984965149810598518789),(654,69825901109289),(655,139104798310452),(658,1062977070777794724),(661,113260906021007),(664,140202833731774),(666,118207835955252),(667,14496743557),(668,387322213545590788),(671,1071984270166769830),(674,9408695258289840373905),(677,140204712960052),(681,4612122914324044152852),(684,140204712829133),(687,311992930271522297926566494252),(689,70126220825214540153864254),(692,68726725025851),(693,468396903785209861),(694,468400752277233669),(695,140203236507841),(699,13429792690593918787628),(700,1639378441399214124),(705,604183655912805808054295756852),(706,117661972824128),(707,121510330744965),(709,9445872489157440684194),(710,1135037413527748780),(714,1648387289451839566),(715,1648386740299874350),(718,5192923327529889717900547305373858),(721,118211795263540),(723,1139536612759576738),(724,14295277620),(726,32039670427513174148431876),(729,55531041890309),(744,56631627259945),(746,292768064666411045),(749,1148515222631358516),(751,140754468692020),(760,1148553160883421371),(761,9408979010358152020020),(771,108309143945317),(773,1139544861982810300),(776,1148513574035144756),(781,118210386100277),(784,1153061708313116862),(785,8523595835),(788,1148557009711014095),(789,1148536116372553878),(792,574470072655547270768698130496),(795,134155788370125),(798,213856219611140),(799,130857387475110),(800,216055242866692),(801,218254266122244),(802,828757999954968628),(803,1751958533056086060),(804,222652312633348),(805,3318039),(806,224851335888900),(808,139100570148916),(809,69826371133527),(811,3252501),(813,3318037),(817,4612100384781706362926),(820,3350817),(822,3252517),(823,1148557008703864884),(825,3252519),(826,1026879545892315177),(827,1769972931565568044),(828,30225359338369546704797702),(829,1783483730447679532),(831,1819512527466643500),(832,1842030525603495980),(833,262474118076930293647676858374),(834,69825297096763),(838,140203236565190),(839,12684009508),(840,6912745519),(842,3318087),(843,14942434715138039316542),(844,1824016129241759820),(845,14610384314611744284750),(846,114360820310158),(847,3318097),(850,80273342496875),(852,1026900988382969956),(853,57181517570055),(854,140202632470678),(855,954843394345042004),(856,1044953875101622408),(858,4095636594410358423596),(862,864771401797632064),(865,1143994578694602878),(866,963850593599782998),(867,38387453493360987906490416),(868,55528894308372),(872,1035908187637710950),(878,68723436593188),(881,16980222145),(883,15503990919),(884,968379483068465205),(885,105561505751093),(886,14429618311),(887,1008886589873487968),(889,38388006936220543641698364),(893,37480611406061045989883948),(895,15503909014),(897,60480052568102),(899,101165003055239),(901,1148553159339679906),(902,46732801286149),(904,112710814703750),(905,1153060608197230779),(906,7896075727001489162325),(907,972878684514975830),(909,8449581680389628854325),(914,17614299398061879312117031126350233621),(916,15101313217),(920,55529364168745),(921,909359),(930,15369773189),(937,10625756967759218442281),(942,9445804950009323200717),(944,1324114368224477190),(946,68723839320109),(948,262474724200222726675704889348),(954,139103657795686),(967,1153061709118496958),(972,140203236565158),(976,8523595823),(982,5838979091),(986,747666814557536356),(988,17114456257),(992,116558367064148),(1001,10134560784),(1003,9445881510652762488994),(1004,14563410004),(1005,14563410006),(1007,119309897203776),(1011,563005483121025065),(1014,8523595841),(1016,9334921800491338252450),(1018,37480611406061045989883941),(1019,9999654948),(1023,968383332164452484),(1024,9076843046387410395302),(1025,1153061705292906672),(1028,963872030854643752),(1029,9999908916),(1030,1044953874564694152),(1031,140754468577468),(1034,125909182636167),(1039,77380550686333686760734924),(1043,10134519894),(1044,140203236532443),(1045,1153060605781278896),(1046,118761551667348),(1047,118757323341969),(1048,8523358246),(1049,118759604945029),(1051,842257802781163667),(1056,9445881522749001547998),(1057,1044962121573073063),(1061,16980336855),(1062,3837377660034230853670),(1063,77380034150470326601253037),(1065,1148555905367113890),(1067,633902378470212595669413666848),(1068,68725651284021),(1069,1071984268623085677),(1073,17114554581),(1075,1148553160883396798),(1078,12818104342),(1079,120960574783635),(1083,134155922612429),(1084,1135033565236396137),(1085,101165002981399),(1086,16980312277),(1090,436884902009708561),(1091,7121289990348714901666),(1094,1153052362061488304),(1095,16912310364),(1097,114360954527880),(1101,38387490413869084560539692),(1102,9298131891834128990332),(1103,15101288641),(1104,9408870925062982385760),(1105,1153045214162190541),(1106,14497022085),(1113,1819512527936544812),(1117,1153060609606852796),(1119,631425288912419899384035377314),(1120,8781663611061588770958),(1122,127558852305022),(1123,127008962699430),(1125,9408974510600371904551),(1126,1040455223477338247),(1127,9408974452874400833575),(1128,125358688600164),(1131,32038895677780574549164076),(1132,60480052568105),(1134,1035947774888738918),(1136,869298094524989503),(1138,69825498669118),(1139,60480119693353),(1141,59380540940324),(1142,139103657705574),(1145,140204712845502),(1146,1153061709319692478),(1147,9445881522747390746814),(1149,999903580948406407),(1150,140204712845505),(1151,68726255427661),(1154,1153061706232332450),(1155,57181517430825),(1156,122060489080982),(1158,5838807047),(1159,140202430939286),(1161,140200686092464),(1162,792728651904958600),(1163,9408974512256620175567),(1164,122060287959175),(1165,16912310332),(1167,38085074315869460290191404),(1169,8523227183),(1171,11611021448),(1172,1148544912331382946),(1174,1148557008100319422),(1175,11207893011),(1176,140754602934447),(1178,68725651152941),(1179,563007134804648013),(1180,68725651284027),(1181,140200551743650),(1182,563005484933021741),(1183,1004420927289540672),(1184,262474421378381932418673295364),(1185,57181517258799),(1186,1148556459484610662),(1187,1153061708849963198),(1188,468430992605569056),(1189,468429888999825413),(1190,1135029716073300092),(1192,55528894136325),(1193,8523702366),(1196,141295700901952),(1199,563009333223759925),(1200,247607655189311302961283088390),(1201,140203236540631),(1204,14905446628856040955950),(1206,1148555359436914878),(1210,69825498570814),(1211,135255434215631),(1223,9335043388883439091857),(1225,981902380337037398),(1226,1148544913472413846),(1229,1071978770998018190),(1230,56631627472937),(1231,70126110225840184721842312),(1236,126459138875433),(1239,633902378211985201893505482950),(1240,15369609380),(1241,14942434715138039472204),(1242,1004420928631717972),(1244,1004420928095387712),(1245,56631627399209),(1246,6912548886),(1247,4094124070),(1251,8523358230),(1254,468430989316923428),(1256,10133946406),(1259,990904630581035153),(1260,114360954527884),(1261,140204713099439),(1263,468430990457823264),(1266,57181517520975),(1268,1148538315999994054),(1270,1148553160413692102),(1272,118757189099655),(1273,140752589619407),(1275,69823350931503),(1277,14966317118),(1285,118761685311583),(1286,15101239489),(1287,60480119693359),(1288,118759605043335),(1289,1044942874816946247),(1290,936845491127328904),(1293,68725986992188),(1296,101165137272965),(1297,563000535318634528),(1299,140754602959063),(1300,1144032512986611838),(1301,15101255873),(1307,120960776315013),(1309,1153060609606852813),(1310,1148545463832297679),(1311,1153061709118496990),(1322,1153061708313141438),(1323,140754602811582),(1326,9408979015856448610466),(1331,6912720937),(1332,1139538264443338916),(1336,69825498636353),(1342,118761685901447),(1346,123709823844559),(1352,118757323341833),(1353,69823350931504),(1355,1237054),(1359,68723839246372),(1361,112711754195080),(1362,5838782483),(1363,134155184283796),(1364,2597141),(1366,234199826416320516),(1367,8560329700476370673800),(1369,1368126),(1370,1237030),(1371,14315123789751604518916),(1372,1044953874564677768),(1373,1108005919353659542),(1374,1044958823105200264),(1378,140204712960220),(1381,309517049787042102961060036652),(1382,869295894963937341),(1383,38085074315869460290175015),(1384,139104194699489),(1385,981901280825409620),(1388,1040453574210543766),(1389,10000318548),(1393,1013427026495864965),(1394,1148545463832068262),(1399,309517049860797544162566225926),(1400,68725651185709),(1402,101165137297553),(1404,69825498636350),(1406,9445602261634255274146),(1407,123155436830816),(1409,2576140873485902440573578494033964),(1410,140752589668557),(1411,140203236565207),(1412,68725651284013),(1413,314468810017979606455237853228),(1416,9371990951015598104741),(1418,1008926177124515936),(1419,1153060608801571021),(1421,105563250786368),(1422,14610298741271156154444),(1425,14765695109),(1426,1022421581635739802),(1428,56628070391816),(1429,486445941139087401),(1432,15503843494),(1434,454889953395261476),(1436,14462814863972964352041),(1439,216062960484358),(1440,118759605059731),(1441,9445872513900344991932),(1442,1076487319165960318),(1443,68723436593172),(1444,9445881521099197178046),(1446,1044952225498579079),(1449,8781713156155114905767),(1450,436900846203306001),(1453,68723033874473),(1454,73753035317191154867552389),(1459,131398552559657),(1460,1144040764491153513),(1467,999912929481638033),(1470,391859348478935044),(1472,14905446628855504027668),(1474,378313914779222020),(1476,4161134633),(1477,8523210793),(1478,1008923424519667808),(1483,14765695172),(1493,14631444613),(1495,123315045764145496264917068),(1497,135802438254779),(1501,954843394345042007),(1504,981902380739707084),(1506,118761685713032),(1512,118759605043216),(1513,140203236565127),(1515,314468810054909132747471224908),(1518,117660629770304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c429085c10731 0xea21ccc4910bf2 0x85c1cc43a988d2 0x14440ac83550336) (w 0xea458a82b50da2 0xf040ae83530ab6 0x40c35783b50776 0x118407489bc842f)) (q (w 0x85c36185e509d6 0x85e1a982b50da2 0xad623b80ab0a4d 0x14841ccc5710bf1) (w 0xede1aa815d02b2 0x17f41648275110d 0x5ee13c815902f6 0x1af40bd83990a49))) (q (q (w 0x57415a84910772 0x112a0bdc15906aa 0x5841db84870fee 0x57415a85dd0a4e) (w 0x156c1aa817b0d5e 0x5ec18586ee82f7 0x1bba10bc353042e 0x156c1a9815d0752)) (q (w 0x914368417b82f6 0xd5410b817b0a9a 0x62a0bdc55b06a6 0x85e2938521043e) (w 0x87e236807d0755 0x9161a9815d031a 0xad63a681030e8d 0xe6603e818d0755)))) (q (q (q (w 0x1b121d4c5e313d9 0x1b121d5c245085e 0xede1a9842f03ea 0x1aa424f85d10731) (w 0xedc357810308e6 0xd540ae83a90da2 0x9d418c43a986a6 0x2e1218cc62f04f2)) (q (w 0x1ccc50740b18162 0xd4c2398398876f 0x1b421ccc15d074e 0x40c35485d1039a) (w 0x73636284670732 0x1aa20e3c15d038d 0xe661cc81030ba2 0xf160ad8b310789))) (q (q (w 0x984361840b016d 0x12842aa83c50752 0x11cc5cb882d090e 0x6aa05bc0d902ba) (w 0x2dc36842618482 0x7340e386ef0732 0x3942398448816f 0x2de0ae80b7088a)) (q (w 0xed405b82451781 0x2401c83bb0782 0x2401c8372838f 0x73605b8bbb0d8a) (w 0x1b0c1c884630039 0x73437783a908da 0x2dc0ae8bbb0d8a 0x1af40e3803906a6))))) (q (q (q (q (w 0x231c04d401d8012 0x10bc362817b02b6 0xe605b86af0d52 0x1b140ae81790135) (w 0x1b141b980b71776 0x14e204dc0b71776 0x4141af815b8082 0xa3c06080bf0bfa)) (q (w 0x2eec04d86ef0922 0x1a9401c854f02d6 0x7405b86af02b2 0x741d383aa803b) (w 0x14ea00ec0b70d5e 0xd542cc88c506a6 0x1b0c2f1839b0d86 0x26e03e81e88073))) (q (q (w 0x116a05bc4270695 0x2d0a060c4610726 0xd1a0acc5eb05ea 0x98c102415d855a) (w 0x40b9417984de 0x192c32380ef0cd6 0xa3c4b482cb05a2 0xdec15381a1051a)) (q (w 0x6cc03e4001854a 0x110a077c10b0212 0xeb2006c00d08e6 0x2b8a0b9c07d031a) (w 0x1a400e417b80e6 0x71e2c38a368343 0x4d20e6c18d1019 0x218c58a42458592)))) (q (q (q (w 0x72156c0d9105a 0x20da17ac0f501e2 0x2a440e241198232 0xe1c0d4853e868f) (w 0x16ec5b3818c8697 0x1f408743538b7e 0x62a1b9c27506ab 0x2cc42c343879622)) (q (w 0x17440c98b230f16 0x3d413a82a9003a 0x42408880e901e2 0x3c600481030f12) (w 0x3d61b1855b1571 0xe46070817d052d 0x6c602b81b101b5 0x8321c9c26f00ad))) (q (q (w 0xc240408789052a 0xb143c8842f0f1a 0x2e340784081889a 0x1db43ec807d00ba) (w 0x1d2c078c275085e 0x1e2214ac081041b 0xa542e883998206 0x1db4040874b0012)) (q (w 0x10bc3b64081885e 0x1bca1d3c103052b 0x3a41b943a98612 0x1d2c2a787610fb2) (w 0x204143820c86e7 0x83622682c50f22 0x834364851b16f9 0x24c33d867306e6)))))) (q (q (q (q (q (w 0x1e24143820b0f1a 0x11341628791074e 0x2c2c2ca420d8102 0xeae34086bf0ae6) (w 0x2241a2825f0409 0x1bbc1808275022a 0x36443782450272 0x83401f8045121a)) (q (w 0x121c56582c90eda 0x1bf41d585f90bf6 0x82c1d387890f1a 0x204143874b0126) (w 0x83622682c50f22 0xdcc4a881711295 0x10bc22980ed04b2 0x19cc10684c900c6))) (q (q (w 0xe9c3c4878d0cf6 0x1e4414380930416 0x24e040844d058a 0x13243d6804515dd) (w 0x24c311830d059e 0x113416287910f1a 0x15a42b983508127 0x1ad20b8c2db03de)) (q (w 0xc243b282db13ee 0x13243b286b483df 0x7404b8b14841b 0x4541028089011a) (w 0xbbc09c8135022e 0x15431f40898dfa 0x44c09d801d00a6 0xf840fb405385fa)))) (q (q (q (w 0x14c0a381310642 0x19340a8801f013a 0x17e42b983b10cd2 0x3b417e8089090e) (w 0x248c4e3833301d2 0xb2406b820d044e 0x13242c7817103de 0xb6c3d684bb098e)) (q (w 0x243a583090fda 0x1e2c1d387890126 0x1e443c6860f0102 0xac2029c44d058a) (w 0x1e2202ac2971712 0x6141288195166a 0x154308816102ee 0x14c3c986fd060e))) (q (q (w 0x1bf406b82f7044e 0x68c4b04055844e 0x11419687ad0d22 0x2c52040c307036a) (w 0x16644d88a3d10ce 0x5843c4878b0a1e 0x6fc2a3854f0a9a 0xb4c0404089838a)) (q (w 0x1e443c6874b00aa 0x1e2202ac44d058a 0x206081878b0e06 0xa52046c27915f9) (w 0x7ac11b822f0102 0x206029879300aa 0x24e02981eb0f25 0x65c152409780aa))))) (q (q (q (q (w 0x20604080970f16 0x89c37e862f0119 0x154029879304ea 0xa414740558102) (w 0xbac14640298056 0x23648f80818516 0xa04bc7d90211 0x5c6147828d059e)) (q (w 0x299c4868b5b0119 0xc8c02a80530f1a 0x24c3c58009085e 0x26f422682c50f22) (w 0x23607880930f16 0x2a7c0b0807d006d 0x113416287910562 0x24e0c6808d0e96))) (q (q (w 0x3c60be8aff020d 0x24e049818d0135 0x58454f80d701e1 0x1134162879100ae) (w 0x26e03e808d0e96 0x14941f3857d1629 0x27410d890f0d36 0x121c333815105d6)) (q (w 0x190412c8207031e 0x3b43c4867910b2 0x2f4013830101d2 0xfd415282a9079a) (w 0xac40e582d3153e 0x64c552818d0136 0x14c3c9878d0126 0xb143c8808d0e96)))) (q (q (q (w 0x3a40a14093889a 0x1bf408a893b0552 0x26e0c980530f26 0x1cc0258aff0215) (w 0x2f40c6893b01b6 0x45454f83f502c2 0x1d2c02987930c22 0x11341628791011a)) (q (w 0x5e413d82630136 0x12e049826f0dfa 0x196c21b842f0189 0x9c3c6816f1166) (w 0x11341628791153e 0x1e2204dc08d0e96 0xa34196809b074e 0x93c02582b105a6))) (q (q (w 0x1e44046874b0126 0x1d2a025c44d058a 0xb143c8808d0fce 0x1db40258399089a) (w 0x9044334093885e 0x18dc0d58977162a 0x16643cc850f17a6 0x1e243c584770bc6)) (q (w 0x14c3c9854f0a9a 0x2c32c409b8096 0x744459400b818e 0x18f407680430556) (w 0x2a9406386550cb6 0x66421b800a8087 0x5b44a5400b8086 0x10bc1d387890016))))))) (q (q (q (q (q (q (w 0x12c3c680930136 0x127a005c08d0e96 0x5b428c87d906ae 0xa9c0eb830306b6) (w 0x1d2c3c684370552 0x11341628791011a 0x26c025842f0eda 0x1f6459882ac8087)) (q (w 0x1f6441740938eda 0x64c59a825b0dae 0xd1a049c16d0126 0x1f6441786d704b6) (w 0x95c45982a4818f 0x50e07480c681e3 0x1d4c16682d506b5 0x18f433281430546))) (q (q (w 0x3a407580ed0126 0x1e4c3c6878b0086 0xb143c8804b00a6 0x2343a580d7089a) (w 0x1ae2021c09b085e 0x31c2cb8aff167e 0x66c46c899d154a 0x1540298043033a)) (q (w 0x2343a580d70096 0x2282021c09b085e 0xe62025c1930336 0xfd4217876d0086) (w 0x1e44046874b0016 0x145a005c44d058a 0x1e2a021c57502de 0x14e3c9874b03ce)))) (q (q (q (w 0x20aa02ac50f06cd 0x1c2a046c27904ea 0x1c2a049c5e50dfa 0xc6c0ae409b8bca) (w 0x1bf428340c784f2 0xd820a1c791058a 0xcf430184bf07aa 0x5461f785e90b02)) (q (w 0x28fc1808a670f15 0x17a416284e111ee 0x28ec16480d282bb 0x50c0ae8b15101e) (w 0x1e44162806d0bd2 0x212c05c8b1481a7 0x179403685e90dfa 0x9c205cc791058a))) (q (q (w 0x16641a541438b32 0x5dc02b415d831a 0x13e0d2804f040a 0x21e20b6c94d0add) (w 0x167401641858206 0x1f413e41978af6 0x15440cb419984ea 0x69c40041978b4e)) (q (w 0x6c00e419d8736 0x1d1a009c013002e 0x9bc2df40178872 0x7200dc38b0afe) (w 0x22fa0d1c745102a 0x166415f81cb8432 0x61c1b7808283a3 0x13c0f140838b12))))) (q (q (q (q (w 0x4400a801c809f 0x1cc00e40118032 0x1dea00cc069002b 0xc041bd40698016) (w 0x78e0bb8644830f 0x215a0f3caa30025 0x4a0f7c6270716 0x2b1418084a314ae)) (q (w 0x1e04313877d0002 0x836487801283ef 0x1bac3d3421b8c56 0x97e0a88012848b) (w 0x98c027801500ad 0xe2c06b864505ca 0x2ac158847702fe 0x1e4431380b8802b))) (q (q (w 0x2e60e481da809f 0x39a0bfc7750f45 0x251c00941c98562 0x25604a801283b7) (w 0x78e15881e30c21 0xfc213ec2751005 0x120c07781fd0e22 0x11b4008845f01ee)) (q (w 0x67e578819e83fb 0x142a14ac0e901dd 0x11a426b84270c5a 0xab605e86e8852f) (w 0x2fc45980b90e49 0x7da05cc37b0606 0x17a4313877d1476 0x1a4405c80a105be)))) (q (q (q (w 0x1e040ec828d0772 0x1afc0ee42bf885e 0x25244b482910d2a 0x9ec03841dd93be) (w 0x7740a682350856 0x284313847b101e 0x1f415f82c905a6 0x1e043bf818d0c1e)) (q (w 0x2e2038c42f0ef6 0xa3414582090f02 0x2e60ec8335085e 0x2a8c050869103ed) (w 0x10bc36a83b904f6 0x1df205cc0b9029a 0xb4c21780a108f6 0x1f405c41d98592))) (q (q (w 0x1e8a05cc54903b2 0x1a405c88ed0772 0x5ca038c1fd00e2 0x109c23a807d071e) (w 0x1614038862d031a 0x126c009407183fa 0x10ac12540b9921e 0x22ec0f7814d0da6)) (q (w 0x1f4008876f0c4e 0x2df20eec7770bd2 0x7be146828b004e 0x7de4a884370c91) (w 0xa2424b857911d5 0x25a414886b703ee 0x1a44288877303de 0x1dc40ee82df0d56)))))) (q (q (q (q (q (w 0x13cc57841dd8eda 0x15cc4af418f831e 0x1aac01380b083df 0x1dc40ee8a9f07ea) (w 0x1c40fe87470ed6 0x276c17441dd861e 0xa2c0b08a690b96 0x7de008847b0592)) (q (w 0x9c1d9818f0785 0x1ddc0c7c3f5153e 0x1dac3b9876d03ee 0x129a104c76f0e8e) (w 0x49656281250b3e 0x26c448285090025 0x109c0088a9f02c2 0x6c09287770c5a))) (q (q (w 0x1dbc10484270c5a 0x1dc40ee85470a92 0x6e0fe80710e8e 0x3cc0d8817d0039) (w 0x432038c2b101f2 0x11b4158807101ae 0x5dc1c9407180fa 0x6c0c68070824b)) (q (w 0x78c28f89da82ef 0x77621786f90562 0x1b540fec42b0535 0x157a104c6f9029a) (w 0x13ec51183571426 0x28424884051272 0x1df4104894903ba 0x183c03e82b10392)))) (q (q (q (w 0x1dec3c0877f0036 0x10bc0bb818d0b0a 0xd5c2e9822a82ef 0x15c423b85250a46) (w 0x8ae14b817683bb 0x11d403e82b10531 0x4c2cf8218846b 0x24c458285090c22)) (q (w 0x109c0c681df09be 0x6c0bb822b0c5a 0x5dc2a3807082ef 0x6940d840718036) (w 0x1f4158864501b6 0x77e2a4877c834b 0x1dfa00ac0110029 0x6c00a842f03be))) (q (q (w 0x41a038c07102ee 0x35c0d2817d0f82 0x634158807d0dea 0x6c200dc0710036) (w 0x4a02dc0db00b6 0x10bc059407189c2 0x5de16481dc81b7 0x6c317827904f9)) (q (w 0x11d41c780068037 0x1e0c6807d04ea 0x4a063c62f018d 0xbb406341a589ca) (w 0x6c61c481f4818f 0x38a0eec58b0025 0xe6c03e821f06d6 0x77e46381a90706))))) (q (q (q (q (w 0x4c0a380830879 0x25344b6890f10a6 0xaa415280e90602 0x189c13840838c1e) (w 0x1d544ac814283eb 0x27a45d541438c1e 0x1f4236884301c6 0x1664242815d0736)) (q (w 0x692115c01b0706 0x210458b83430702 0x16642f180a10c4e 0x1a20d2c01b0736) (w 0x8ac0d282d31436 0x18720d2c22b0b0a 0x109c0e882191276 0x69431685990bc6))) (q (q (w 0x696008801b0736 0x18bc25881830025 0x80405041838b32 0x223452e85710306) (w 0x16641cd81eb0b6e 0x6c00882790c5e 0xacc06d41eb834a 0x36e00d81a503d6)) (q (w 0x189c0a884b10025 0x19b434341a580da 0x178c4d741eb85b2 0xd34074886c8497) (w 0x258c0c984eb132a 0x69c0f44271890a 0x9c20d3c39b04c6 0x19bc05042638b32)))) (q (q (q (w 0x6c11580db0022 0x814142803884e3 0x21dc1de819d147a 0x143c1b680ab08ee) (w 0x5741cd85e30c1e 0x1f40d381e28073 0x12ec2f840ab8562 0x16642f1820909ee)) (q (w 0x4940d382050922 0x4421782b100fa 0x6c1cd822b01b6 0x1a41158bdd04e2) (w 0x31e06d80c70456 0x16641cd888d0305 0x97a092c2790c5e 0xe20c1c62d0c52))) (q (q (w 0xaec09b40398022 0x8e43c782250586 0x8640e885b502f2 0x245c0098423111a) (w 0x20a431681830072 0x178c00885990736 0xe606380db0036 0x31418b840f0ca9)) (q (w 0x5bc00280c5804e 0x2b6c43d4005831e 0x31e0c981a90552 0x14f429580771545) (w 0xd3410d814b02f2 0xc044da81b10be2 0x4430780f7062e 0x7d43bb83f5153e)))))))) (q (q (q (q (q (q (q (w 0x1d1c2f1839b0b32 0x36e00d81250072 0xa94137819304d5 0xc0449d84ed09ca) (w 0x178c31381551082 0xfd2092c39b0b32 0x1ddc002ca9f000a 0x6c2968011024a)) (q (w 0x36c3b5876d0ee6 0xc643a340db8072 0xe601c801101b6 0x1f5c1258179109d) (w 0x16642f184df0be2 0xe431688290736 0x6c05580110036 0x179422a40398022))) (q (q (w 0x36e47e874e8157 0x286a092c27f0519 0x4bc33d4137859e 0xb920b7c4330c86) (w 0x90410281c102c2 0x3dc35641798326 0x6764a686208307 0x69e27281170291)) (q (w 0x25e0e2805f012d 0x6a63e088fb0039 0x1e6a0d8c25d0141 0xe42a789a902aa) (w 0x1e2c583878883a3 0x1ea0f1c54d0a9e 0xb5449e41f587a6 0x86631b80128413)))) (q (q (q (w 0x14e210dc09b0e9d 0x2ca44de80410866 0x23cc3d1422b8e1a 0x20c2be8b528473) (w 0x154400985c307a6 0x232c08e8bd30f32 0x1e6c433896d069a 0x8e42cc8155129a)) (q (w 0xe4008860f0456 0x20e2f2844d0602 0xd6a125c8f30f4d 0x1b2442682df017e) (w 0xe404180bf8e1a 0x20e180824b0606 0x15340e88b070471 0x54403841d18072))) (q (q (w 0x1794313892d00da 0x440e8808301be 0x103c55b40718602 0x13dc04c84fa8107) (w 0x1a0450d8327066e 0x124444783070606 0x2a8c05c40998bea 0x54636d80f70bb6)) (q (w 0x12440e8cb090131 0x74c3b4424b80e2 0x10c20e9c19b133a 0xc9c27b84fb07d6) (w 0x223c18383031436 0x97649b85f50922 0x1c4248824b0412 0x16602c86da8413))))) (q (q (q (q (w 0x8240e8c54f03a1 0x1c601c80710922 0xc0c33b8b390105 0x152c3be4209860e) (w 0x8c115820902ce 0x1534594819b0382 0x10bc0d880a10f02 0x1c401c83010c1e)) (q (w 0x26612e80988413 0x70430881930a89 0x17fc36a82110bb6 0x26410382d5110a) (w 0x1c41808011085e 0xe410483b90922 0xe4104849103a2 0x26c47a875480e3))) (q (q (w 0xc04008860f12b2 0x1c404cc42f008e 0x10cc386815a8137 0x286c144819e83a3) (w 0xd6c15481d1037e 0x1c3409b843316b6 0x7462fa8491111e 0x7040bac1eb02e9)) (q (w 0x17d4248888f159e 0x10fa0f5ca1b0572 0x80201ac0350ada 0xaa2104c4910626) (w 0x2aa406140af815e 0x70410480af05b2 0x7ac50d82b9159e 0xd40e885f5111e)))) (q (q (q (w 0x84c2fc40c38922 0x30c0f5c4911436 0x5d62a781748187 0x12441008145087d) (w 0x2bc0ad85ac828b 0x2b3c0ba81bf028a 0x7442fa8491111e 0x30c2a78a1b0572)) (q (w 0xac01281be815f 0x10fc0108292804b 0x2bc46b8195004a 0x12444478a1b0572) (w 0x11340f581d10bea 0x26c03880390c1e 0x9621780468043 0x73a010c0710042))) (q (q (w 0xae2fe85fb092a 0x2240e080230105 0xc043c485770096 0x1e3420786b30072) (w 0x1e2c2cc81fa8047 0x13ac011899d00e3 0x84180804f0bca 0xc1c18184310072)) (q (w 0x179401189370f1a 0x78c010804f0ef6 0x2c01080390ef6 0x12c0e040238042) (w 0x75c2fd87890422 0x12e02782d50072 0x1e2c3c48b0700d1 0x13e01c854d0a9e)))))) (q (q (q (q (q (w 0x24c3a5804b0045 0x84027842f0ef6 0x17bc58280128043 0x18b42f284d70c3e) (w 0x8540c540238a62 0x4042aa81ca8097 0x109c31685990f1e 0x166447382648107)) (q (w 0xc040118a550b1e 0x8e01080390c5a 0x170c2e785ef0431 0x135c159861f1352) (w 0x14c431680390bca 0x22404182648113 0x20e01c80110a9a 0x8618080210046))) (q (q (w 0xa941bd86c9119d 0x8e01c842f01be 0x8c0aa8a670471 0x72044c0390042) (w 0x544266806f00ca 0x3a422a89950db6 0x1794008839d054e 0xe4196808905a6)) (q (w 0x299c03840898042 0x13ac01080390112 0x299c4a2862080e3 0x183c4ac84eb125a) (w 0x10cc1ad40898072 0x124444782a5026e 0x243a7409b8bea 0xa9c074809b132a)))) (q (q (q (w 0x299c0298491006a 0x1c404480390c1e 0x24c3a540358042 0xd6275803480e3) (w 0x12e409d83d50d39 0x163c47380588113 0xe40088365147e 0xe7427586270bd2)) (q (w 0x69c044409b8072 0x21406b81390262 0x22600886db1276 0x2be3cc8bd304c1) (w 0x179422a89950111 0x26c01182d3073a 0x8401c832d0592 0xd415384eb01d2))) (q (q (w 0x189c3c840238042 0xabc3c5408981a6 0x8c01c802114ce 0x36c3d1402389d6) (w 0x50a04dc03914ce 0x26c2cc884102da 0x13ac30789590bca 0x265418d874e8137)) (q (w 0x3a401c85e508aa 0x30c18d893e8187 0xd4010860f054e 0xb2c05f40238046) (w 0x177c4828012806b 0x203c3be80350a06 0x1e04008862708f6 0x8401c832d0592))))) (q (q (q (q (w 0x136a01ac42f008e 0x2fe551808705fe 0x12e405c831f05c1 0xa9c0d380e9017e) (w 0x28416985db01ae 0xe7416486d5006a 0x8c023877b065a 0x10bc01080390022)) (q (w 0x189c00883488047 0xb5416880df006a 0x8c1038021065a 0x10bc04d8046806b) (w 0x8c01081eb0137 0xd40238071006a 0xd614b8023885e 0x28fc5e085cf12ed))) (q (q (w 0x299c13285e31052 0xe401a862d160a 0x8c26f80210046 0x76403c81fc8047) (w 0x153400880590db6 0xa3a01ac0390a9e 0x7640dc844d06f6 0x84196854f054a)) (q (w 0x1e6202cc0390046 0x176c00740719566 0xe42a780110db2 0xe7401a805900e2) (w 0x8c0278021065a 0xb43d1400f8072 0xa2c14782c90542 0x1e7c4d482a50372)))) (q (q (q (w 0x843a780090a9a 0x3c01c80230a9a 0xa8417980a0805b 0xa3c3a683830b8a) (w 0x1ed4572853d0516 0xa940c981b90f32 0x151c01080110c1e 0xe4011854f0a9a)) (q (w 0xb42cc85e3001e 0xd6004874c8043 0x16601c854f160e 0x1c618d87b903b5) (w 0xb401080590049 0x992007c023001e 0xe4316854d144e 0x1df2010c00f0046))) (q (q (w 0x20c01082b3015e 0x8c2a7800f085e 0xf24562400f8072 0xcdc2084021925a) (w 0x19fc34f8a1b0656 0x37a011c4911272 0x44c00e402d8a0e 0x4940a38a21007e)) (q (w 0x8433d894d0dbe 0xca4192844f01d2 0x66c4de83010606 0x94412d860f14ce) (w 0xc8c0d9800f04ae 0x175c12a40218072 0x4401087a30c4e 0x6942d084be8043))))))) (q (q (q (q (q (q (w 0x37c02cc5e508f6 0x2aa010c0110042 0x61c364408389d6 0x10bc04187950472) (w 0x44010802d0072 0x3a405e8af48043 0xc8c0d989bd051a 0x1b5423d854b0592)) (q (w 0x10bc007803904b6 0xb41cb877c805b 0x843bf80a10336 0x8621780390112) (w 0x8601080990135 0x8e12d82510045 0x124449a85f5111e 0x20e01c800f005b))) (q (q (w 0x250c152891f1435 0x24d42fa888f0336 0x4410d40998922 0x2e647f81d28157) (w 0x20c02380990155 0x10bc01c800f0c1e 0xc0c192802a8107 0x250c533874b04ae)) (q (w 0x1e2c3bd80930172 0x10bc01080830f1a 0x162010c039001e 0x1e8c3bf847b0d1e) (w 0x24d4011402b885e 0xac05580238922 0x1e7c00881bd1352 0x9401c800f0a9a)))) (q (q (q (w 0x13c3cf802b0046 0x842a681bd1352 0x8600780390022 0x25b400985c303e9) (w 0x4740aa894d10ce 0x183c2a8850f015e 0x178c007824f0072 0xce2011c0210b32)) (q (w 0x4c0da85810656 0xd9425883010976 0x189c0368155034a 0x962cc85e3049e) (w 0x1cc4364832506f5 0x943cd80df0057 0x8400780110046 0x19ba011c039085e))) (q (q (w 0x28405788d10056 0x3c00880230362 0xe421780210a5a 0xc040aa819c8047) (w 0x8c4ac809b008e 0x10bc01085990c1e 0x11a011c0390112 0x3c01c802d04c6)) (q (w 0x8e011842f0042 0x962aa842b0719 0x14c007825b0dae 0x10bc3bd852d0c1e) (w 0xc3c01180390042 0x8644286d2801f 0x3c30789b50305 0x1dbc2ad81f68047))))) (q (q (q (q (w 0x3c3b9803907b6 0xcf409180128057 0x24ec4828281058e 0x140c1f782bd097e) (w 0x17a431389310056 0x11e00787710022 0x2a7c5ad80c507e9 0x96c0308b28809f)) (q (w 0x51c08981a90da6 0x1072029c01f0f82 0x10ac50a405981e2 0xccc369824f00f2) (w 0x14c180893b073a 0x4421480590c92 0x1aac0cd8aa50ee6 0x79a029c00f0072))) (q (q (w 0x2452030c07f00de 0x7449d813b00ca 0x5240d380610352 0x1b4c2ed837701ae) (w 0x1ddc0278053029a 0x2a943b98011008e 0xe43b687710336 0x11e00780230ed6)) (q (w 0xb2417382690041 0xfbc3b7833d06a6 0x189c2c0802b0a96 0x3c3b680390022) (w 0x279434c4021883e 0x13dc27c80590916 0xa6a015c19b0852 0xac0a686d300f2)))) (q (q (q (w 0x107c0108777009e 0x13942768013078e 0x66c55280470976 0x443b880230ed6) (w 0x3c3b680390ee6 0x189c4da88408043 0x8e2cc85e30c1e 0x175420786b30aed)) (q (w 0x2a7c1698b5b02d6 0x3c3b980230eee 0x772011c0390042 0xe8418e84e509da) (w 0x4431381551082 0x1e62015c5990bc6 0x5a43b7826d125e 0x2a7c1698b5b02d6))) (q (q (w 0x8c3b5802b0eee 0xe4010800f0ee6 0x84157876a8047 0x183c3b589b5001e) (w 0x13045aa402b801e 0x13bc45984350d32 0x13fa023c429073a 0x27c403282f7010a)) (q (w 0x6a400e831f1276 0x69c2ed837700c2 0x11a027c0d70022 0x19bc0274047829a) (w 0x4f4098404f8022 0x120405382f704a6 0x4c212808713b2 0x176c02784e509da)))))) (q (q (q (q (q (w 0x19bc3bb80470da6 0x1dcc00880230056 0x84007876d0072 0x107c03d4021861e) (w 0x6ac11d88670026 0x16642f18547015e 0x1a341c08bd30f32 0x15343b8854f0ede)) (q (w 0x8600780390042 0x832011c08b0315 0x1dbc074820f0f72 0x299c1ed89bd0602) (w 0x1d1c31787730012 0x66c2a6800f0042 0xae00787710072 0x443dc89290025))) (q (q (w 0x18bc18d8b490bde 0xac2cc80210e8e 0xc5c54f400f801e 0x37400e402187ea) (w 0x63403e86b08057 0x32406a86c28073 0x14e4258012809f 0xa3202cc6350119)) (q (w 0x2a2036c28f0fea 0x4a037caa3012a 0x159c16d407b8836 0x51c089801880ff) (w 0x10fc01486408107 0x114123837b0cba 0x8b435a40298866 0x26c41f28022810b)))) (q (q (q (w 0x14dc00e402386c6 0x172408f40878dda 0x12443aa40338066 0x1dc2044c7470e96) (w 0x4a045c7a30922 0x19ea046c4b30942 0x4a049c2cf05ae 0x14041d740959576)) (q (w 0x26e00882048133 0xeea053c011097d 0x4449440a98022 0x2be00882728157) (w 0x17ca05cc0110bb5 0x444c740bf8022 0x34e00885a68187 0x9a206ac0110fe1))) (q (q (w 0x4405140db8022 0x37600880fc8147 0x2d2078c0110581 0x4438840b58022) (w 0x40600887fe81fb 0x241208ec0110535 0x440cb41238022 0x460088178824b)) (q (w 0xe1a098c0cd0031 0x156c07a89b100ea 0x10541bf81728277 0x29f4054413d88da) (w 0x50e2e184468153 0xf72033c42700cd 0x21bc225813305e2 0x11cc1d141338226))))) (q (q (q (q (w 0x188c001828a828b 0x23407840eb81d6 0xaa078c9130f72 0x12d4061402b819a) (w 0x20e0418108819b 0x1e6a003c639000d 0x40c3ce41498206 0x556022868282a3)) (q (w 0x4ba0adc8ed0f45 0x1d220b6cb4706f2 0x5c3bb41758872 0x5d60ba8784802f) (w 0x5e63d284010efd 0x60e3d784010f09 0x1e320bfc17f0f15 0x1d220c3c5670ca6))) (q (q (w 0x1e4a0cbc7570802 0xa320cec77b0802 0xc241bd41a58596 0xb440ea8a92834f) (w 0xc3418b86dc8353 0x1140d382ea8363 0xc244e383f50516 0x163c3ae41a785a6)) (q (w 0x5d60ba877a836b 0x55618481551061 0x6e63ce84010ef9 0xfa40c984bb0ac5) (w 0xe920dec3091062 0xdf20e5ca3d0b4a 0x2443c041d182c2 0x74e00782488123)))) (q (q (q (w 0x5d42178153002d 0xb243984017858a 0x3c08180f10f36 0x5d6007877881e3) (w 0x72e0e588630025 0x4a0eac493175d 0x8c45428143023e 0x28a08fc4a908de)) (q (w 0x2cc3a440338066 0x44c07d81568147 0x23341b4801c8167 0x11bc0c68019157a) (w 0x3ec068811e81f7 0x1a40f6878481a3 0x17240af816281f7 0x55e515874e8287))) (q (q (w 0x57e1c084130759 0x46e064811b0269 0x3e400c88330039 0x9d407cc35501e6) (w 0x20a401c801282c7 0x1d241438787001e 0x1f4003847502be 0x1a407d877f0736)) (q (w 0xe6c03e80b682bf 0x69c0bf40b782be 0x57c05b815702f2 0xe6c1c181bc816f) (w 0x1d2a0abc78b033a 0x57c05b81570332 0x2dc068800a816f 0xa1c10e80a081a3))))))))) (q (q (q (q (q (q (q (q (w 0x2c8c1b4809882af 0x4c4087409988e2 0x3ba087c2f50216 0x57e1fa8131817a) (w 0x34400781570ef1 0x55e05b844d085e 0x3440ab80070b09 0x34605b800b089a)) (q (w 0x11c40ad82f502bd 0x34191844d04ca 0x11340688265031a 0x55e03e80b70016) (w 0x1d3c13a817b021d 0x344132847102ae 0x34605b844d0016 0x88c10f836901c5))) (q (q (w 0x38e1cd807d0706 0x332002c00501a1 0x2b62066c6d501b2 0x3343c2410f88ce) (w 0x18640a684bb021e 0x89c11482330666 0x1fc04082cb02aa 0x3a40d48831008a)) (q (w 0x10ec29680d1054e 0x33629682870612 0x4fc0a083811335 0x72c43180ef1326) (w 0xe4015859908e6 0x11cc191878702ba 0x3ba015c39b01c6 0x3640e58301152e)))) (q (q (q (w 0x91400287af08fe 0x10ec296802b02a6 0xae1cd84730646 0xac1848af9019a) (w 0x58a015c52d01a2 0x9d4110803988ce 0xf2a066c02b032e 0x20209fc6570ce6)) (q (w 0x9c1e140ed81da 0x4ba0a0c28d0516 0x50458e83110926 0x3b415382a9045e) (w 0x246c013813f0d12 0x9e068828b051a 0x1d4406c82950149 0x54c01382d708e6))) (q (q (w 0x9d40a240278876 0x9e03e802701db 0x1f401380ed0ea9 0xac29680cd02a6) (w 0x3a43ef80ee804f 0x110410586830552 0x54c21d875501b2 0x130c31189530092)) (q (w 0x9e41a2404981a2 0x185c0a083010592 0x10ec066c2750986 0xac013804901a2) (w 0x1f40a240278a5a 0xac07187488093 0x9dc42d402b804e 0x121c04685f90b36))))) (q (q (q (q (w 0x17342e385d30266 0x1dc41381130176 0xe6c01380730032 0x7a200cc0d904f2) (w 0x9d421d8019018e 0x6601582790736 0x9c02c80390f09 0x1d5a00cc02b0032)) (q (w 0x9e00787790772 0x9e01382870b09 0x55412782330d8d 0xa40b081a5006e) (w 0x64c3b583e306f6 0xc240d4883115f2 0x9c04885850492 0x14b4068807d0736))) (q (q (w 0x186a013c019001e 0x11b40ef807d133e 0x64013839b0706 0x9e21780cc8033) (w 0x64c1458acd0549 0x9e402b81e902c2 0x6403e839b04ea 0x3dc25280948033)) (q (w 0x7540f7402b88da 0x130425e86810d32 0x840a083031166 0x1a440c782df05a6) (w 0x1d3c3cf80048043 0x7c2002c0190f46 0xbd4153836902da 0x36423980ef01d2)))) (q (q (q (w 0xf5c15a83b70086 0x54c12281030876 0x1400c82450042 0x47a010c43b02a6) (w 0xe6034803781b2 0x10dc4a040218042 0x3a417a82a7003e 0x3643aa82df01de)) (q (w 0x840488149003f 0x54c239843b000a 0x3ba010c07d01da 0x3640c6800d104e) (w 0x64010807d08e6 0x860a98784801b 0x3603e80ed0019 0x2f5a021c2750091))) (q (q (w 0x17f430b856507a2 0x15e18482d30bf6 0x82c0d7843503c9 0xffc002c4c3000a) (w 0x1ce0a9843b0986 0x143417a818d0131 0x1f423980d901de 0x3b4006807300d2)) (q (w 0x11cc00f407380fa 0x3b40a981490122 0x6403e807302b6 0x11e427984ca803f) (w 0x17ec2fe861707a2 0xc241698781065e 0x1d22006c01f001a 0x8400f800d0086)))))) (q (q (q (q (q (w 0x6c11e400d803e 0x1d3a00fc019001a 0x10bc0024043850e 0x7c2fa84c307fe) (w 0x10bc02b8584800b 0x1600f800d000a 0x1614538835d0589 0x7c00680050142)) (q (w 0x7e00f8027000b 0x1400f800700d1 0xee419885fc800b 0x1e1c3c0830905a6) (w 0x343b580190036 0x9e44704007800a 0x1c5450d82c90052 0x28c3a4806904ea))) (q (q (w 0x34002876b000e 0x2e042478696800f 0x1e043b5837b0052 0x1e1c184877f025a) (w 0x64006801b000a 0x16002800701f6 0x1c05080590b09 0x186a002c00d000a)) (q (w 0x2c0a003c00501b2 0xdec01482db034a 0x6a422687770f46 0x64002830911ca) (w 0x2b4c1e3889a801b 0x20442582cb094a 0xa41ac828c8037 0xb6c2c8801b06f6)))) (q (q (q (w 0x6a4226807f025a 0xc244728045138e 0x282c3d0401b800a 0x1ba446e815501fa) (w 0xdec252884b034a 0x3a4006801b0ee2 0x11b418481a9138e 0x113400c807f000e)) (q (w 0xe140e6400d800a 0x212c3748013009e 0x340c180f7094a 0x1f42368401089a) (w 0x286c3bc400d800a 0x113400682d3034e 0x3600380050802 0x1b448c84bb0d09))) (q (q (w 0x4c05e80fd051a 0x1d44236884b0dd2 0x10043a787570256 0x129407b87550032) (w 0xf3a00dc005001a 0x17e40d780f7055a 0x1d5c00d84910416 0x343a3874f0ea2)) (q (w 0x640028401089a 0x324080400d800e 0x109c374853702e6 0x142368791000a) (w 0x16cc21986488037 0xb8c146800112d2 0x1c37480bd0036 0x11405b812b00fe))))) (q (q (q (q (w 0x344e380e90612 0x1d5200dc005089a 0x3400d874b009a 0x1340ce401b800a) (w 0x1134006801b0306 0x11340d3401b800a 0x1364019401f800a 0x11ac18580f7004f)) (q (w 0x6c006801f0e96 0xc04041401f800a 0x2f41bd80f709b2 0x65c0ce83f508d6) (w 0x3400d801f0ef2 0x14200844d000e 0x6443e8184800f 0x129407a8ad2801b))) (q (q (w 0x11b43bb876f1096 0x4b403f80008037 0x11b403e800d0036 0x1422683090a92) (w 0x324080880c8003 0x129429b86e911ba 0x3dc425846d00fa 0x1400c80010f46)) (q (w 0x14a000c0070a8e 0xf5c236807d01ea 0x1d540028019027a 0x1852000c0070002) (w 0x20c402183090a5e 0x3600080070032 0x6e0b981430181 0x12440cf80f70261)))) (q (q (q (w 0x7fc282401f88da 0x7c3a58427099e 0x4f415a80f50c62 0xf5c2a4846d00fa) (w 0x64000800d0e9e 0x60038547000a 0x11341dc884b0305 0x28a400d400d800a)) (q (w 0x20542138abd099e 0x340ce87450346 0x1de407a813d0026 0x2da4081846d00fa) (w 0x1c2a38001032e 0x14200844d0032 0x40cc80048003 0x1d1c23186d28003))) (q (q (w 0x40d98bc4800b 0x3cc06486e8800f 0x1c03a806b003a 0x3dc37f400788da) (w 0x4c417808e801b 0x6623f81c701b2 0x43d185d10f35 0x11b400c80068037)) (q (w 0x7200fc4a501ee 0x2d7448c81470242 0x4c2e085cb09c6 0x4ec2ad83010056) (w 0x43d1801b14ce 0x129407b846d0802 0x212c37180128067 0x372021c4a5000e))))))) (q (q (q (q (q (q (w 0xe540a38bc50676 0x116400e82170242 0x172c2718b5d1232 0x156c01580130b82) (w 0x11b420080010276 0x116252800701ee 0x42a986c90edd 0x8941ef8138809f)) (q (w 0x107c44685b9067e 0x184c009839f0b1e 0x2bc25d84e30b9a 0x44c08c80b30176) (w 0x1142528537003a 0x424376882f08a2 0x2f407b846d000e 0x10c019820b009e))) (q (q (w 0x1e22003c045003e 0x114003878b0ba2 0x1140dc40078002 0x113400387a50ba2) (w 0x1e00684010002 0x11b400380270615 0x17441a7400781ee 0x1c000801b02b6)) (q (w 0x364452889c8037 0x40d9847302a6 0xa2c16e828e803f 0x130c31184370006) (w 0x2e2c0038091121a 0xc8c01080278002 0x2010c0070876 0x36401087af01e2)))) (q (q (q (w 0xe200fc153003e 0x1b1200fc01f000e 0x31405684db007a 0x1b543be81610e0e) (w 0xfd444287310516 0x1c3a480d905a6 0x45ad86eb0876 0x2a7c0b480b08043)) (q (w 0xce000890d07ea 0x11cc4528b1b01dd 0xcc06c80010366 0x7c00081b30042) (w 0xdc438b40218876 0xb4c3f3877d0e36 0x4003874901b2 0xc400e403388e2))) (q (q (w 0xc0568a110222 0x36418383030516 0x11c400083ed05a6 0x2c6a001c00700d2) (w 0x11c408581110062 0x6cc019800301b2 0x1a400f80010dd6 0x2d1a001c0070042)) (q (w 0xf9c2ca40218362 0x15cc09489b31326 0x17443988b2b0592 0x11cc081847f0efa) (w 0x19dc35c867f01b2 0x1e045c5843b0042 0x32c0008b5b000e 0x49a018c323000e))))) (q (q (q (q (w 0xa8c21a845300c6 0x19ec0b886430ad6 0x130c0c38021086e 0x13c45ad8b8b15f2) (w 0x4a019c001121a 0x1ee4431847308fe 0x62021c151007b 0x244c3d284731662)) (q (w 0xa942b68193049e 0x29448f80e904b2 0x1b240c882c90126 0x10c0b585d10e62) (w 0xc4019800116b6 0x19d2018c43b0646 0xc600080310206 0x1c0188a0d00d1))) (q (q (w 0x23b2001c01f0006 0x428e83e303a2 0x1c3b5800f0492 0x299c1808202803f) (w 0x18d4069812502b6 0x284000801f0b0a 0x2c944bb401f800e 0x56408a8bb31326)) (q (w 0x1b8c31a80b501aa 0xb241bd85850602 0x5ac39886c907c6 0x1dac00f801b069e) (w 0x28400782490002 0x9a00dc003000e 0x92400d842f14e2 0x1c0018069001e)))) (q (q (q (w 0x41414485528037 0xd6c0b782a90082 0x1c345c585fd0866 0x1dac3c38491026e) (w 0x6c5ad800f0f02 0x4003800300d2 0x10bc0198778804f 0x3c034801b004e)) (q (w 0x3ea00dc0070006 0x1474476821d000e 0x13c400080a1002e 0xc007801b0492) (w 0x69c0514017800e 0xc007801b0492 0x184a013c017000e 0x156c25d8bc1036a))) (q (q (w 0x1f6444f872913e6 0x1c007824909e2 0x228c5e040318c72 0x1f6444f842713e6) (w 0x161431c84f1000e 0x5c013842f00ae 0x3c00d84f10492 0x1df2001c0070006)) (q (w 0xc2a780070206 0xf9c00c40178002 0x8407482b50d6a 0x151c204828716b6) (w 0x11cc4d4843b0a9a 0x5c22086530986 0x153c08181530292 0x2f4200bc0010006)))))) (q (q (q (q (q (w 0xb4c0d9888501b2 0x11cc0a981490646 0x6600080030a9e 0xad431780ab00e1) (w 0x5442f1843b0032 0x40c4d4854f002e 0x1c01c80030002 0x1bea00cc01f002f)) (q (w 0xdac0c580eb040e 0xdf431184090612 0x642618af900aa 0x56c04885471716) (w 0x74c00080030a9a 0x6600380170142 0x1d141be804b0629 0x2840ad801900d2))) (q (q (w 0x4001854d000e 0x24340b74019802e 0x22c105870d0882 0x1dc43bf87a50f3e) (w 0x42fa80030a9a 0x6e0038017001e 0x4c20383fb0b71 0x24240a5809d049e)) (q (w 0x10425d814f037e 0xf1c1ff833701d2 0x73c1af803f0cce 0xc0415082890ae2) (w 0x17e4219816f0cee 0x82c5c58029033e 0x286c3868491026e 0x1e043b587870772)))) (q (q (q (w 0x4001854f0a8e 0x7e0038017001e 0x4c2be841f0045 0x17e42438135022e) (w 0x73c1f380bd0592 0xffc35a817101d6 0x194c21b86230812 0x61c1058b8b0986)) (q (w 0xc2a6854f0a8e 0x7c00d800109e2 0x3c00f823d0032 0xc200dc019002e) (w 0x100c0518585085e 0x6400d80690492 0x5c0078001000e 0x4001854f11a2))) (q (q (w 0x1c4a000c007002e 0x722001c00105ce 0x400a40078002 0x660008266802f) (w 0x19408e8aa300f5 0x18417a8019003a 0x443180e50172 0x1e9402386db0037)) (q (w 0x2a4046401f8f3e 0x860008051099a 0xac2011c1770bf1 0x15344e640278002) (w 0x26c42e5802a8053 0x13340434031877e 0x407b846d01ae 0x275c03d88928067))))) (q (q (q (q (w 0x417d80d70186 0x18ec24881f88073 0xfe00084f101be 0xa40ad8ab31661) (w 0x1bc172824f02c2 0x249c30589930136 0x17d423b80d70842 0x10ac44980a70af6)) (q (w 0x10ac01f800100f2 0x118c36a83090ab6 0xc8c00b800f0f0e 0xa601981030ed6) (w 0x1d1c04480231435 0x8e00084f10206 0x5840e089bf0609 0x66c2fc80230426))) (q (q (w 0x1d3c0448a1b0a9a 0x2400687470ea2 0x4081855b09e2 0x14d2011c00101be) (w 0x26e448c801d0242 0x70c02f80f50026 0x129401881610312 0x11b43a7854d0336)) (q (w 0x8c0008009001a 0x243a44023802e 0xa401180318002 0x3c538823c8047) (w 0x1d1a014c0230206 0x40818009085e 0x52011c0290046 0x243a381750a3a)))) (q (q (q (w 0x46a00ac0010206 0x2cc45498bc10592 0x1412014c1930376 0xc243ec842713f6) (w 0x1db40ba80090e8e 0xfe01180010206 0x8ec46084fd0b79 0xe0459881ab0486)) (q (w 0x4c2cd84190dce 0x1db401f84ad093a 0x40c3b885510046 0xa7a00ac015002e) (w 0x4072403f8002 0x11600080ce8087 0xa0a025c00101c1 0x41f7404f8002))) (q (q (w 0x14e000844480a3 0xbea02ac00108ed 0x440540578002 0x17e000880880b3) (w 0x140a030c0010999 0x42c140638002 0x1b600085a280cb 0x2ab2038c0010b51)) (q (w 0x405f40738002 0x1de000865080eb 0x198a03dc00105f1 0x406f40818002) (w 0x21e00084d08107 0xb92044c00101ad 0x4073408b8002 0x260008008811b)))))))) (q (q (q (q (q (q (w 0xe42047c00102f9 0x411a40918002 0xd600080348127 0x6b2008c0010021) (w 0x1ec04d40018002 0x68c11f804f008a 0xe001831515a2 0x243a5851d0339)) (q (w 0x1ee00b80230016 0x1612030c0610345 0x66c00782491062 0x1840818009012b) (w 0x7200bc01700f6 0x17445282f51682 0x1e2c006806880bb 0xa006c0170046))) (q (q (w 0x10bc15b80830c66 0xb5414e40038106 0x1bcc30b8615059a 0x186030800c8047) (w 0xb240e08161007d 0x8c3798251032a 0x1274014403f8612 0x9240c98b310026)) (q (w 0x740048585001e 0x274408440298dce 0x62034c4750612 0x3c124806901fe) (w 0x7404380090b0a 0x1d1404681030dce 0x74027803f0052 0x1b9c43b8745010e)))) (q (q (q (w 0x3c124800300aa 0x1e0408180090b0a 0x10bc030877f000e 0xe00b800d002a) (w 0x672003c00f0f0d 0x1734032400d8016 0x423380f70056 0x3e00180530086)) (q (w 0x5603684650041 0x14743b880250009 0x267c1c28ada800b 0x11b403e818d021a) (w 0x41a00bc003004e 0x1400b40218342 0xbd2002c01501ee 0x10ac41783af06d2))) (q (q (w 0x10c23980790aaa 0x14743bf84630daa 0x11cc02e401780be 0x16002876b002e) (w 0x43c1ba89bb0e9d 0x3c4dc8459004e 0x1d24000846701ee 0xc002874d0e8e)) (q (w 0x1dec00a876c8003 0x10403940018002 0x6542b682ab038a 0xb40118975079e) (w 0x1fc2488b090bf2 0x267a002c51d0612 0x434022804b0202 0xc236818d00fa))))) (q (q (q (q (w 0x2444138020801f 0x224013805700ee 0x1f404881e0802b 0x540508a1b0592) (w 0x1dec013843b0112 0xcc3f68748802b 0x2f0425b8038802f 0x2f02010c90916ee)) (q (w 0x30c59884b70946 0x10ac49388930022 0x153c533877f00a2 0x30a008c0030efa) (w 0x10ac449806f0946 0x440104025849e 0x5940448079004a 0xc2404180170976))) (q (q (w 0x10ec00a84630daa 0xcc000877b0e92 0x442a780048023 0x43a4877d002a) (w 0x600180330ef6 0x2002c08f0039 0x1fb42c240018012 0x54c00084c3089a)) (q (w 0x29c400040118106 0x10c0298aa6802b 0x185c11b8081090e 0x400a84c30c26) (w 0x542c240118022 0x24000844d0022 0x12000c0010016 0x3c1c2805b01e6)))) (q (q (q (w 0x109c0b9818d00fa 0x1474013846b036e 0xd4000877d0a5a 0x9c07c40058006) (w 0x1e52005c00108d6 0x1df40008005013e 0xdc3b740058006 0xc0028001085e)) (q (w 0x3e01b8000800b 0x4601181951061 0x3ec041804d0001 0x17200ac00109e2) (w 0x9c00084f10fb6 0xc2404a8010802f 0x5c03f80150646 0x1d3a008c00f0066))) (q (q (w 0xc2c1ba8907013e 0xc4002800b0a9e 0x2e00880090002 0x282008c0930001) (w 0x1134000800f06ba 0x16404b40158016 0xb3404280e9032a 0xb6c4e380230992)) (q (w 0x147418487ed0752 0x75c000842f09e2 0x1dcc002800b0a9e 0x4400a842f001e) (w 0x242c240018016 0x4005844d001e 0x1601380488003 0x11cc0868071104d)))))) (q (q (q (w 0x1d2005c04300fa 0x48c25a801309ca 0x3e2ac862700c6 0x2a008c0010499) (w 0xcc003400b804e 0x2e000800b000f 0x2524008c6770021 0x2e5a00ac93913be)) (q (w 0x5e24385f70c0e 0x5d2010c58d0b75 0x4005842f000a 0x53400b8014800b) (w 0x153c3d58047110a 0x43ce819b02ce 0x82005c003000a 0x1b8403c80db124e))) (q (q (w 0x11fc46c858f0016 0x11cc00487570f3a 0x2e00280010006 0x1e942aa8b45103d) (w 0x60400984150016 0x20c31d847f0116 0x24239805302a6 0x1e4c3bc802f0076)) (w 0x4c0010006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,229),(2,40),(3,14228111446),(4,17047486548),(6,15033417824),(7,17114833109),(8,262474724200227230274124365868),(9,14631420108),(12,10067542163),(13,17114505361),(14,9798992004),(15,4665481609382395232804715358593065),(29,139647976980564),(30,17114505409),(33,1745045),(35,37782843009597785107669009),(41,2007253),(51,17114603733),(65,2064508),(143,15101239444),(179,463926289976598566),(186,14228111444),(188,126452293746774),(192,1098998720098902164),(203,105561572687936),(213,95668719894569),(220,125352782102614),(229,9408884439713310146750),(249,623993719446414914264226988207),(416,134154713989213),(462,436884902143926289),(512,2089175),(523,8560329700476303057032),(575,14497259725),(631,563003284902903825),(667,14496743557),(844,1824016129241759820),(1001,10134560784),(1046,118761551667348),(1047,118757323341969),(1095,16912310364),(1113,1819512527936544812),(1297,563000535318634528),(1363,134155184283796),(1367,8560329700476370673800),(1370,1237030),(1432,15503843494),(1446,1044952225498579079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x2e004800f0105 0x1a62007c00102e9 0x13dc51188b3097a 0xf9c1ce814d09de) (w 0x2a9c00986d9090e 0x6e441681810036 0x1e5c3a6804308e6 0x4001800500a6)) (q (w 0xc1c1818010802b 0x3a441786d48023 0x59c00882ab073a 0x142a787810336) (w 0x6ac11d81f28023 0x15545988381169a 0x10542cf801102f2 0x60423f801307ce))) (q (q (w 0x17d4029819708e6 0x1400184010086 0x6400e40038002 0x10c29b810900d6) (w 0x66c55a801188e6 0x223a00bc00f000a 0x17d402980470682 0x72a00cc0050086)) (q (w 0xe045a681ab0482 0x643a785551662 0x60423f8013082a 0x14021805308e6) (w 0x1f4c2aa8aae8033 0x4c20a8011003e 0x11fc02180530302 0x16000800508e6)))) (q (q (w 0x1b3c2aa8079082d 0x11fc00980050e9e 0x10c02984730302 0x5400180170032) (w 0x24007800b001e 0x3c01e8001001a 0xec08f40038012 0xa002c0010006)) (q (w 0xe007800500ce 0x10bc00340058876 0x80050006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h14 h15 h27 h28 h41 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2743594 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1069 85),(R u101 Z1997 101),Z3196⟩,⟨Z285,(R u121 Z1268 121),(R u101 Z2311 101),Z3525⟩,⟨(R u76 Z600 76),Z1553,Z2475,Z4002⟩,⟨Z925,(R u100 Z1797 100),(R u120 Z2793 120),Z4127⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1110 85),(R u100 Z2050 100),Z3261⟩,⟨Z392,Z1340,(R u78 Z2362 78),Z3670⟩,⟨(R u79 Z657 79),(R Z1601 u91 91),Z2588,Z4025⟩,⟨(R u27 Z956 27),(R u100 Z1855 100),(R u120 Z2841 120),Z4149⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),Z2161,Z3319⟩,⟨Z479,(R u85 Z1484 85),Z2387,Z3854⟩,⟨(R u79 Z769 79),Z1647,Z2644,Z4048⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1898 101),(R u121 Z2930 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z153,Z1214,(R Z2222 u105 105),Z3428⟩,⟨(R u78 Z502 78),(R u78 Z1529 78),Z2420,Z3917⟩,⟨Z883,(R u100 Z1749 100),(R u120 (R u100 Z2692 100) 120),Z4090⟩,⟨Z1036,(R u101 Z1940 101),(R u121 Z2982 121),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1077 21),Z2009,Z3208⟩,⟨(R u78 Z290 78),Z1305,Z2330,Z3609⟩,⟨(R (R u76 Z613 76) u80 80),(R u27 Z1560 27),(R Z2485 u80 80),Z4006⟩,⟨Z929,Z1808,Z2798,Z4133⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),(R u100 Z2055 100),Z3293⟩,⟨(R Z404 u80 80),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3703⟩,⟨(R u78 Z706 78),Z1614,Z2592,Z4029⟩,⟨Z972,(R u100 Z1867 100),Z2858,Z4159⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2167 u105 105),Z3325⟩,⟨(R u78 (R u76 Z486 76) 78),Z1500,Z2399,Z3899⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1655 u80 80),(R u60 Z2649 60),Z4069⟩,⟨Z1016,(R u37 Z1907 37),(R u121 Z2935 121),Z1016⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1218 120),(R u100 Z2254 100),Z3475⟩,⟨Z512,(R u78 Z1536 78),(R u79 Z2426 79),Z3984⟩,⟨Z897,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z4102⟩,⟨Z1040,(R u37 Z1959 37),(R u121 Z3132 121),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1083 21),(R (R Z2034 u36 36) u56 56),Z3231⟩,⟨(R u79 Z331 79),Z1322,Z2341,Z3639⟩,⟨(R (R u76 Z617 76) u80 80),(R Z1577 u15 15),Z2541,Z4014⟩,⟨Z934,(R u100 Z1845 100),Z2823,Z4139⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1141 21),(R u57 (R u41 Z2070 41) 57),Z3300⟩,⟨(R u41 (R u1 Z415 1) 41),(R u76 Z1434 76),Z2372,Z3757⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z1630 u64 64) u160 160),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4037⟩,⟨(R Z988 u91 91),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2903 120),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1187,Z2188,Z3351⟩,⟨(R u78 Z492 78),Z1511,Z2411,Z3905⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z4073⟩,⟨Z1021,(R u37 Z1913 37),(R u121 Z2941 121),Z1021⟩⟩,⟨⟨(R u100 Z180 100),Z1222,(R u76 Z2262 76),Z3500⟩,⟨(R u79 (R u76 Z539 76) 79),(R u78 Z1540 78),Z2435,Z3992⟩,⟨Z903,Z1758,Z2753,Z4117⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u121 Z3144 121),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1106 85),(R u120 Z2045 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z346 79),Z1336,Z2356,Z3663⟩,⟨(R u78 Z650 78),Z1588,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4019⟩,⟨(R u27 Z944 27),(R u100 Z1850 100),(R u120 Z2837 120),Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R Z1154 u151 151),(R u41 (R Z2086 u33 33) 41),(R u120 Z3310 120)⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2376,Z3820⟩,⟨(R (R u78 Z723 78) u80 80),Z1637,Z2640,Z4042⟩,⟨Z993,(R u101 Z1892 101),(R u120 Z2908 120),Z993⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R Z2218 u105 105),Z3417⟩,⟨(R u78 (R u76 Z498 76) 78),(R Z1521 u14 14),(R u79 Z2415 79),Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),Z1729,(R u100 Z2683 100),Z4082⟩,⟨Z1028,(R u101 Z1936 101),(R u121 Z2978 121),Z1028⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u120 Z1226 120),(R u37 Z2278 37),Z3519⟩,⟨(R u76 Z547 76),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3998⟩,⟨Z921,Z1784,(R Z2777 u56 56),Z4123⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1073 85),(R u101 Z1998 101),Z3205⟩,⟨Z286,(R u121 Z1271 121),(R u101 Z2317 101),Z3546⟩,⟨(R u76 Z605 76),(R u27 Z1554 27),Z2482,Z4003⟩,⟨Z926,(R u100 Z1799 100),(R u120 Z2794 120),Z4128⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R u120 Z2051 120),Z3262⟩,⟨(R Z400 u80 80),(R u27 Z1358 27),(R u78 Z2365 78),Z3689⟩,⟨(R u79 Z660 79),Z1606,Z2589,Z4026⟩,⟨Z959,(R u100 Z1857 100),(R u120 Z2842 120),Z4152⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R Z2164 u105 105),Z3321⟩,⟨(R (R Z480 u12 12) u14 14),(R u85 Z1487 85),Z2388,Z3866⟩,⟨(R (R u79 Z771 79) u80 80),Z1650,Z2645,Z4049⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1901 101),(R u121 Z2931 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u120 Z1215 120),Z2250,Z3430⟩,⟨(R u78 Z503 78),Z1530,(R u79 Z2421 79),Z3981⟩,⟨Z894,(R u100 Z1750 100),Z2700,Z4093⟩,⟨Z1037,(R u101 Z1941 101),(R u121 Z3036 121),Z1037⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1078 21),Z2011,Z3209⟩,⟨(R u78 Z291 78),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2332,Z3610⟩,⟨(R (R u76 Z614 76) u80 80),Z1562,(R Z2486 u80 80),Z4007⟩,⟨Z930,Z1809,Z2799,Z4134⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R u120 (R u100 Z2056 100) 120),Z3294⟩,⟨(R Z405 u80 80),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2369,Z3742⟩,⟨(R u78 Z714 78),Z1620,Z2593,Z4032⟩,⟨(R Z983 u91 91),(R u100 Z1868 100),(R u120 Z2888 120),Z4160⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1171 85),(R Z2168 u105 105),Z3326⟩,⟨(R u76 Z488 76),Z1501,(R Z2404 u15 15),Z3900⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1656 u80 80),Z2651,Z4070⟩,⟨Z1017,(R u37 Z1908 37),(R u121 Z2936 121),Z1017⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1219,(R u76 Z2256 76),Z3488⟩,⟨(R u27 Z528 27),Z1537,(R u79 Z2427 79),Z3987⟩,⟨Z898,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z4114⟩,⟨Z1041,(R u37 Z1960 37),(R u121 Z3137 121),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1085 21),(R u100 Z2042 100),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u79 Z334 79),Z1325,Z2343,Z3644⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1582 79),Z2560,Z4015⟩,⟨Z936,(R u100 Z1846 100),Z2824,Z4140⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R u57 (R u41 Z2074 41) 57),(R u120 Z3304 120)⟩,⟨(R u41 (R u1 Z421 1) 41),(R u76 Z1437 76),(R u78 Z2373 78),Z3810⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4039⟩,⟨Z989,(R u101 Z1889 101),(R u120 Z2905 120),Z989⟩⟩,⟨⟨(R u65 Z126 65),Z1188,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨Z495,Z1513,(R u79 Z2412 79),Z3907⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u100 Z2676 100),Z4074⟩,⟨Z1022,(R u101 Z1932 101),(R u121 Z2943 121),Z1022⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1223 120),(R u100 (R u76 Z2264 76) 100),Z3501⟩,⟨(R u76 Z542 76),Z1541,Z2439,Z3995⟩,⟨Z906,Z1763,Z2770,Z4118⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z3150 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1107 85),(R u120 Z2047 120),Z3258⟩,⟨(R Z349 u69 69),Z1337,Z2358,Z3665⟩,⟨(R u78 Z651 78),(R u79 Z1589 79),(R (R Z2567 u58 58) u178 178),Z4021⟩,⟨(R u27 Z945 27),(R u100 Z1851 100),(R u120 Z2838 120),Z4146⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2117,(R Z3313 u124 124)⟩,⟨(R Z455 u105 105),(R u85 Z1475 85),Z2382,Z3821⟩,⟨(R u79 Z764 79),Z1639,Z2641,Z4043⟩,⟨Z996,(R u101 Z1894 101),(R u120 Z2909 120),Z996⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R Z2219 u105 105),Z3418⟩,⟨(R u76 Z499 76),(R Z1524 u14 14),Z2416,Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),Z1732,(R u120 (R u100 Z2685 100) 120),Z4084⟩,⟨Z1029,(R u101 Z1937 101),(R u121 Z2979 121),Z1029⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1227 120),(R u41 (R u37 Z2281 37) 41),Z3521⟩,⟨(R u79 Z551 79),(R u78 Z1545 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3999⟩,⟨Z922,Z1785,(R u120 Z2790 120),Z4124⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z3206⟩,⟨(R u78 Z287 78),(R u121 Z1280 121),(R Z2325 u105 105),Z3598⟩,⟨(R u76 Z607 76),Z1557,(R Z2483 u80 80),Z4004⟩,⟨Z927,(R u100 Z1800 100),(R u120 Z2795 120),Z4131⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1112 85),(R u120 Z2053 120),Z3263⟩,⟨(R Z401 u80 80),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2366,Z3694⟩,⟨(R u78 Z704 78),Z1608,Z2590,Z4027⟩,⟨Z968,(R u100 Z1865 100),Z2849,Z4153⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R Z2165 u105 105),Z3322⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1488 85),Z2390,Z3868⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1653 u80 80),Z2646,Z4066⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z172 76),Z1216,(R u100 Z2251 100),Z3469⟩,⟨(R u78 Z504 78),(R u78 Z1532 78),(R u79 Z2424 79),Z3982⟩,⟨Z895,(R u100 Z1751 100),(R u37 (R u21 Z2710 21) 37),Z4094⟩,⟨Z1038,Z1957,(R u121 Z3037 121),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),Z2020,Z3210⟩,⟨(R u78 Z293 78),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2335,Z3613⟩,⟨(R u76 Z615 76),(R u27 Z1566 27),(R Z2487 u80 80),Z4008⟩,⟨Z932,Z1811,Z2804,Z4135⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),(R u120 Z2057 120),(R u120 Z3298 120)⟩,⟨Z406,Z1431,(R u78 Z2370 78),Z3752⟩,⟨(R u78 Z715 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z4033⟩,⟨(R Z984 u91 91),(R u100 Z1869 100),(R u120 Z2899 120),Z4161⟩⟩,⟨⟨(R u65 Z116 65),Z1180,Z2170,Z3327⟩,⟨(R u76 Z489 76),Z1504,(R Z2408 u15 15),Z3901⟩,⟨Z797,(R Z1657 u80 80),(R u60 Z2656 60),Z4071⟩,⟨Z1018,(R u37 Z1910 37),(R u121 Z2938 121),Z1018⟩⟩,⟨⟨(R u100 Z177 100),Z1220,(R u100 (R u76 Z2258 76) 100),Z3491⟩,⟨(R u27 Z532 27),(R u78 Z1538 78),(R u79 Z2428 79),Z3988⟩,⟨Z899,Z1756,(R u101 (R u85 Z2745 85) 101),Z4115⟩,⟨(R u21 Z1049 21),(R u37 Z1961 37),(R u121 Z3138 121),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),(R u120 (R u100 Z2043 100) 120),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u79 Z335 79),Z1331,Z2346,Z3649⟩,⟨(R u79 (R u78 Z647 78) 79),Z1583,(R (R (R Z2562 u49 49) u58 58) u178 178),Z4016⟩,⟨(R u27 Z941 27),(R u100 Z1848 100),(R Z2829 u56 56),Z4141⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),(R u57 (R u41 Z2076 41) 57),(R u120 Z3305 120)⟩,⟨(R u65 Z434 65),(R (R Z1442 u91 91) u124 124),(R u78 Z2374 78),Z3816⟩,⟨(R (R u78 Z720 78) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4040⟩,⟨Z990,(R u101 Z1890 101),(R u120 Z2906 120),Z990⟩⟩,⟨⟨(R u65 Z127 65),Z1190,Z2201,Z3412⟩,⟨(R u78 (R u76 Z496 76) 78),Z1515,Z2413,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2679 100) 120),Z4077⟩,⟨Z1026,(R u101 Z1933 101),(R u121 (R Z2945 u105 105) 121),Z1026⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u120 Z1224 120),(R u100 (R u76 Z2267 76) 100),Z3505⟩,⟨(R u79 (R u76 Z543 76) 79),(R u78 Z1542 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3996⟩,⟨Z908,Z1765,Z2771,Z4119⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),Z3158,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1108 85),(R u100 Z2048 100),Z3259⟩,⟨Z353,Z1338,(R u78 Z2359 78),Z3666⟩,⟨(R u78 Z654 78),(R u79 Z1595 79),Z2583,Z4023⟩,⟨Z946,(R u100 Z1852 100),(R u120 Z2839 120),Z4147⟩⟩,⟨⟨Z87,(R u85 Z1157 85),(R u41 Z2124 41),Z3317⟩,⟨Z459,(R u85 Z1478 85),Z2383,Z3823⟩,⟨(R u79 Z765 79),Z1641,Z2642,Z4044⟩,⟨Z1002,(R u101 Z1895 101),(R u120 Z2910 120),Z1002⟩⟩,⟨⟨Z139,(R Z1205 u56 56),(R Z2220 u105 105),Z3424⟩,⟨(R u76 Z500 76),(R Z1525 u14 14),(R u79 Z2417 79),Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1734 u33 33) u36 36),(R u120 Z2686 120),Z4086⟩,⟨Z1030,(R u101 Z1938 101),(R u121 Z2980 121),Z1030⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u120 Z1228 120),(R u101 Z2304 101),Z3522⟩,⟨(R u79 Z556 79),(R u78 Z1546 78),Z2464,Z4000⟩,⟨Z923,(R (R Z1787 u33 33) u36 36),(R u120 Z2791 120),Z4125⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1076,(R u101 Z2000 101),Z3207⟩,⟨(R u78 Z288 78),Z1288,Z2329,Z3601⟩,⟨(R (R u76 Z612 76) u80 80),(R u27 Z1558 27),(R Z2484 u80 80),Z4005⟩,⟨Z928,(R u100 Z1801 100),Z2796,Z4132⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R u120 (R u100 Z2054 100) 120),(R u120 Z3292 120)⟩,⟨(R Z403 u80 80),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2367,Z3697⟩,⟨(R u78 Z705 78),Z1609,Z2591,Z4028⟩,⟨Z969,(R u100 Z1866 100),Z2850,Z4158⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R Z2166 u105 105),Z3323⟩,⟨(R Z483 u12 12),Z1496,Z2394,Z3898⟩,⟨(R (R u79 Z773 79) u80 80),Z1654,Z2647,Z4068⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,(R u121 Z2934 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z174 100),(R u120 Z1217 120),(R u76 Z2253 76),Z3470⟩,⟨Z505,Z1533,Z2425,Z3983⟩,⟨Z896,(R u100 Z1752 100),(R u37 (R u21 Z2716 21) 37),Z4100⟩,⟨Z1039,Z1958,(R u121 Z3039 121),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1081 21),Z2026,Z3211⟩,⟨(R Z296 u69 69),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2340,Z3637⟩,⟨(R (R u76 Z616 76) u80 80),(R u27 Z1571 27),(R u121 Z2516 121),Z4013⟩,⟨Z933,Z1817,Z2806,Z4136⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1140 21),(R u57 (R u41 Z2067 41) 57),(R u120 Z3299 120)⟩,⟨(R u1 Z408 1),(R u76 Z1432 76),(R u78 Z2371 78),Z3756⟩,⟨(R u78 Z717 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2601,Z4035⟩,⟨Z985,(R u100 Z1870 100),(R u120 Z2900 120),Z4167⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u41 Z2183 41),Z3328⟩,⟨(R u78 Z491 78),Z1507,Z2409,Z3903⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R Z1658 u80 80),(R u60 Z2662 60),Z4072⟩,⟨Z1020,(R u37 Z1911 37),(R u121 Z2939 121),Z1020⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1221 120),(R u100 Z2260 100),Z3495⟩,⟨(R (R Z534 u12 12) u15 15),Z1539,Z2429,Z3990⟩,⟨Z901,Z1757,(R u101 (R u85 Z2746 85) 101),Z4116⟩,⟨(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z3143 121),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R u100 Z2044 100),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u79 Z344 79),Z1335,(R Z2351 u14 14),Z3661⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1587 79),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4017⟩,⟨Z943,(R u100 Z1849 100),(R Z2830 u56 56),Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),(R u57 (R u41 Z2080 41) 57),Z3306⟩,⟨(R u65 Z437 65),Z1447,(R u78 Z2375 78),Z3817⟩,⟨(R (R u78 Z721 78) u80 80),Z1634,(R (R Z2619 u59 59) u179 179),Z4041⟩,⟨Z992,(R u101 Z1891 101),(R u120 Z2907 120),Z992⟩⟩,⟨⟨(R u65 Z128 65),Z1193,(R Z2217 u105 105),Z3415⟩,⟨(R u78 (R u76 Z497 76) 78),Z1518,Z2414,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u120 Z2680 120),Z4078⟩,⟨Z1027,(R u101 Z1934 101),(R u121 Z2977 121),Z1027⟩⟩,⟨⟨(R u76 Z184 76),Z1225,Z2276,Z3517⟩,⟨(R u79 (R u76 Z545 76) 79),(R u78 Z1543 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3997⟩,⟨Z920,Z1782,(R Z2776 u56 56),Z4122⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),Z3178,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1109 85),(R u120 (R u100 Z2049 100) 120),Z3260⟩,⟨Z386,Z1339,Z2361,Z3668⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),Z2586,Z4024⟩,⟨(R u27 Z954 27),(R u100 Z1854 100),(R u120 Z2840 120),Z4148⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z469,(R u85 Z1481 85),Z2385,Z3825⟩,⟨(R u79 Z767 79),Z1645,Z2643,Z4045⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2911 120),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z141,Z1213,Z2221,Z3427⟩,⟨(R u76 Z501 76),Z1527,(R u79 Z2418 79),Z3916⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1735 u33 33) u36 36),(R u100 Z2689 100),Z4088⟩,⟨Z1032,(R u101 Z1939 101),(R u121 Z2981 121),Z1032⟩⟩,⟨⟨(R u78 Z284 78),Z1229,(R u101 Z2310 101),Z3524⟩,⟨(R u76 Z599 76),Z1548,Z2472,Z4001⟩,⟨Z924,(R u100 Z1796 100),(R u120 Z2792 120),Z4126⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
