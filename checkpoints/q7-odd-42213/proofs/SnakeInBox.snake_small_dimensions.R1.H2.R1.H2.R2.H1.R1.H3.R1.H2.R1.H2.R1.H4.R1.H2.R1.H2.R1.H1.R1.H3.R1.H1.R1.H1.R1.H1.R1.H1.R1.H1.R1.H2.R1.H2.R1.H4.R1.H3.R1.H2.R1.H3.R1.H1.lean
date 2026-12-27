import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s2725057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436374118) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 118211393151111) (lf 13503516619794991923246)) (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 7315234853) (lf 16040714383) (lf 68727731888189)) (node (lf 47830433718279) (lf 12416622771) (lf 16846135515) (lf 3211569)) (node (lf 14966841487) (lf 68723570810925) (lf 9445746397716005126304) (lf 85771570872336))) (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 647235) (lf 130857723101360)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 14027432081) (lf 69827243663455)) (node (lf 12282159251) (lf 135801968320663) (lf 15101305051) (lf 3293509)) (node (lf 6509830169) (lf 4228309039) (lf 125909249589412) (lf 10200834072))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 6241787981) (lf 2056403)) (node (node (lf 7674638256168252850312) (lf 138555109113976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 1810629) (lf 3252619)) (node (lf 101715094462601) (lf 136901614182553) (lf 1826911) (lf 3260753)) (node (lf 1351843) (lf 4161142816) (lf 1108016365720617126) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876603) (lf 6376005711) (lf 140754200477880)) (node (lf 1286291) (lf 3959873587) (lf 1108007568553951382) (lf 3178789)) (node (lf 414364153214640154) (lf 12819325083) (lf 14967070935) (lf 3178861)) (node (lf 99517413531813) (lf 1613957) (lf 68726792429645) (lf 11274616867)))) (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 14027382921) (lf 16040714415)) (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 11879686285) (lf 53331750395921) (lf 68727664771132)) (node (lf 10256632912558071889926) (lf 12685058213) (lf 16846119067) (lf 3277107)) (node (lf 999903581619568782) (lf 139100906021045) (lf 6913040483) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 136350717116456) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 1695949) (lf 1007715)) (node (node (lf 13892706439) (lf 15301853284) (lf 13892706439) (lf 13892706439)) (lf 7449600047) (lf 15101206673) (lf 69827176546366)) (node (lf 14429642887) (lf 9076626847213796245654) (lf 14832853149) (lf 3227975)) (node (lf 15100813469) (lf 69823216672815) (lf 61029942616135) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 7315497029) (lf 1728691)) (node (lf 3422740499) (lf 3288670225) (lf 48934106587159) (lf 3326211)) (node (lf 1270046982634954770) (lf 1116994424628641944) (lf 69825498701911) (lf 3277139)) (node (lf 1351717) (lf 581699) (lf 66527500754985) (lf 100066027552796))) (node (node (node (lf 13745036271621) (lf 15435874371) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 5302181903) (lf 8523849851)) (node (lf 1286297) (lf 12282405043) (lf 66526963769431) (lf 3211559)) (node (lf 12684861595) (lf 4094124085) (lf 53332690051105) (lf 3309933)) (node (lf 125906229469349) (lf 1630279) (lf 13429788191944845393964) (lf 12214255651)))) (node (node (node (node (lf 1106053) (lf 1032227) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 114362498449544) (lf 16040960209)) (node (node (lf 42333143965709) (lf 125359358771296) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 14027448465) (lf 139105067180221)) (node (lf 100615582834835) (lf 34638307581975) (lf 53332555816989) (lf 3309885)) (node (lf 18143888220177) (lf 139100905906333) (lf 1876069) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 1695939) (lf 811059)) (node (node (lf 44533509398537) (lf 138553901154406) (lf 44533509398537) (lf 44533509398537)) (lf 16040468655) (lf 12470404365078690807826) (lf 141304224751841)) (node (lf 1253401) (lf 101717107974297) (lf 15101304989) (lf 3195211)) (node (lf 123705863938193) (lf 105015844192430) (lf 495453140528414758) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 828759099802173604) (lf 15906513101) (lf 16712130743)) (node (lf 1269907) (lf 11879686313) (lf 423386749323591750) (lf 3244301)) (node (lf 120409073885339) (lf 4094124083) (lf 12913153249393756520526) (lf 3293533)) (node (lf 55528894308389) (lf 1630403) (lf 909419) (lf 123155772080156))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 14027448519) (lf 8523833403)) (node (lf 1286277) (lf 6863008549520194945170) (lf 1794139) (lf 3326247)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 436900846807679008) (lf 3285391)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 16980484301) (lf 1335363)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 647245) (lf 15906513073)) (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 15101206733) (lf 1153060609606910140)) (node (lf 14429659287) (lf 34088551759894) (lf 68725987057693) (lf 3350935)) (node (lf 53328528777233) (lf 1135011022027194524) (lf 486444291670442020) (lf 136349106503696))) (node (node (node (lf 1351813) (lf 125356405981236) (lf 1351813) (lf 1351813)) (lf 468400752277356552) (lf 1925339) (lf 2023651)) (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 14698602707) (lf 3162371)) (node (lf 48380189523976) (lf 136901614297241) (lf 16980353229) (lf 3342667)) (node (lf 303139) (lf 4094042145) (lf 1108016365720846534) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 828759099802157192) (lf 15906611405) (lf 2039929)) (node (lf 10537345171) (lf 1466419) (lf 423386199232135190) (lf 3277079)) (node (lf 51129505521691) (lf 4501284810151336230938) (lf 15101321435) (lf 3244383)) (node (lf 55528894275589) (lf 1459208065340948484) (lf 1958123) (lf 15771861020))) (node (node (node (lf 10268778631) (lf 16912449603) (lf 10268778631) (lf 10268778631)) (lf 3288703013) (lf 14966972615) (lf 16846119099)) (node (lf 1237015) (lf 4026966066) (lf 6241869851) (lf 3260715)) (node (lf 14966595727) (lf 8389107765) (lf 141302345474209) (lf 3187075)) (node (lf 8412526040113556504708) (lf 15503909063) (lf 9298226494919463764140) (lf 15033720928))))) (node (node (node (node (node (lf 155653) (lf 1925155) (lf 155653) (lf 155653)) (lf 56628540153895) (lf 127008023044231) (lf 13503584176538449985582)) (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 7315365933) (lf 8781650092566125265038) (lf 68726792364093)) (node (lf 47832447000599) (lf 103916265447589) (lf 14832853147) (lf 3244337)) (node (lf 855771900466610318) (lf 68723570810909) (lf 1153045214564843680) (lf 9663963152))) (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707362447522) (lf 745551) (lf 1153052362329948336)) (node (node (lf 9731956871) (lf 15772450916) (lf 9731956871) (lf 9731956871)) (lf 3154436111) (lf 1843409) (lf 69827243532351)) (node (lf 14429642899) (lf 7010591510958326464662) (lf 139103322218715) (lf 3342661)) (node (lf 6509830161) (lf 8523341879) (lf 1062975421309026468) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 97318121824393) (lf 7315529805) (lf 2056371)) (node (node (lf 7674638256168252833928) (lf 16644030584) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 14765670596) (lf 3260675)) (node (lf 12416458905) (lf 833265998702641304) (lf 53332690034775) (lf 3293521)) (node (lf 1368227) (lf 4026925088) (lf 9076870067985174806694) (lf 10940022812))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 7449747535) (lf 16712122552)) (node (lf 1482899) (lf 3691405331) (lf 1108003719927611542) (lf 3227941)) (node (lf 414364153214640140) (lf 16845889723) (lf 14967038159) (lf 3195245)) (node (lf 95119098552453) (lf 15369543813) (lf 68726792429613) (lf 11275624488)))) (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (lf 88858040197222780681601030) (lf 14027366537) (lf 131407143362735)) (node (node (lf 11342651529) (lf 136353804124246) (lf 11342651529) (lf 11342651529)) (lf 15906250925) (lf 1513254010252525584) (lf 563017030879117372)) (node (lf 10256777027746147745798) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3309875)) (node (lf 999903581619536014) (lf 139100906021021) (lf 106993846205060452603936802) (lf 100065222246416))) (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 1679555) (lf 1007699)) (node (node (lf 13892968591) (lf 15435915366) (lf 13892968591) (lf 13892968591)) (lf 4058562945784431820814) (lf 1728595) (lf 69827176415294)) (node (lf 14429905047) (lf 9076653869361651826838) (lf 139103053766813) (lf 3293511)) (node (lf 10805780625) (lf 11732696719070832541742) (lf 61029808365639) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 101716168319113) (lf 7315628109) (lf 1126035161941164210)) (node (lf 5570224147) (lf 11215841098488869093392) (lf 52232775720983) (lf 3350935)) (node (lf 1270064576834265106) (lf 1116994424494424216) (lf 69825498701903) (lf 3342675)) (node (lf 29140078370853) (lf 680003) (lf 66527500738601) (lf 10469531676))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 1925293) (lf 7449862223) (lf 8389615707)) (node (lf 12147957893) (lf 12148170899) (lf 53332287348761) (lf 3227943)) (node (lf 12684894365) (lf 4094124061) (lf 53332555800609) (lf 3342701)) (node (lf 125905424130181) (lf 56630687948871) (lf 16980484325) (lf 12215148598)))) (node (node (node (node (lf 1204357) (lf 1335422) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 13289160840) (lf 17248936145)) (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 15101206735) (lf 141304224653533)) (node (lf 118207768879251) (lf 34088551858214) (lf 68725718605853) (lf 3211583)) (node (lf 2214830105) (lf 851282596235411612) (lf 486445941139456068) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 468400752277372964) (lf 1794255) (lf 679987)) (node (node (lf 88520417992845) (lf 15436071014) (lf 88520417992845) (lf 88520417992845)) (lf 12819226791) (lf 1761491) (lf 17249050849)) (node (lf 48930482233367) (lf 136901614297269) (lf 139103322218701) (lf 3244363)) (node (lf 123705863905425) (lf 4228358193) (lf 468430992672604198) (lf 125354526933016))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 14027432077) (lf 16577781975)) (node (lf 1466515) (lf 11879686289) (lf 423386749323591702) (lf 3326221)) (node (lf 14698111123) (lf 8254890043) (lf 12913288357932669026382) (lf 3342685)) (node (lf 55528088969221) (lf 1728707) (lf 876643) (lf 125354795368476))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 14966989007) (lf 114248139091603012690067514)) (node (lf 1482909) (lf 1482805) (lf 6376104027) (lf 3162411)) (node (lf 12819112091) (lf 68723570860061) (lf 436899747296051232) (lf 3309935)) (node (lf 8412526040113757855906) (lf 14430101703) (lf 16980484269) (lf 1597603)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 630851) (lf 17248690353)) (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1712333) (lf 1153060609606779068)) (node (lf 100615582834823) (lf 101717107957927) (lf 68725718491165) (lf 3178821)) (node (lf 6509830173) (lf 1564735) (lf 486445941139210276) (lf 138548129792016))) (node (node (node (lf 1613957) (lf 126455917625396) (lf 1613957) (lf 1613957)) (lf 97318121824421) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 14430134419) (lf 3187075)) (node (lf 396334361072549896) (lf 101716973658265) (lf 14832738461) (lf 3178833)) (node (lf 319523) (lf 4161241136) (lf 1108016365720846502) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 12214845494) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 14832738445) (lf 141303956299961)) (node (lf 12147957907) (lf 3691421747) (lf 135804653068487) (lf 3293463)) (node (lf 51131384602653) (lf 12819341499) (lf 123710025162959) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 1679557) (lf 1925347) (lf 136349911810076))) (node (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 4094042157) (lf 16040714439) (lf 1135045110511911098)) (node (lf 30238247673875) (lf 3557179428) (lf 6376087579) (lf 3309867)) (node (lf 14966841505) (lf 4094009373) (lf 1153045214564942032) (lf 3219847)) (node (lf 1368103) (lf 14430036103) (lf 1957999) (lf 15301640227))))) (node (node (node (node (node (lf 286725) (lf 1335403) (lf 286725) (lf 286725)) (lf 56627600613383) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 1712209) (lf 68727664902236)) (node (lf 47832446984211) (lf 12685090997) (lf 16846151899) (lf 3326257)) (node (lf 999887088542466190) (lf 95509714816837451367415836) (lf 1153045214430625952) (lf 10939924496))) (node (node (node (lf 1089541) (lf 11275165736) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 745539) (lf 140753461969072)) (node (node (lf 11745239183) (lf 136354743648356) (lf 11745239183) (lf 11745239183)) (lf 7449468967) (lf 15101206673) (lf 69826438225983)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 123709890977949) (lf 3162439)) (node (lf 10805813401) (lf 8523341871) (lf 129757741613220) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 12080627764) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 5436448781) (lf 1859795)) (node (node (lf 1204243) (lf 16912466044) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 1761367) (lf 3293443)) (node (lf 12416393353) (lf 1116994424628740264) (lf 69825498701915) (lf 3342673)) (node (lf 1466531) (lf 1597507) (lf 66527500755045) (lf 92369446043676))) (node (node (node (lf 13745036271623) (lf 15301640259) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 6375989319) (lf 17181909176)) (node (lf 10537345157) (lf 3959840787) (lf 1108007568553853078) (lf 3309861)) (node (lf 103914654638235) (lf 9224227824150620029082) (lf 1008928926708973774) (lf 3244397)) (node (lf 125905692598437) (lf 15369609413) (lf 59930162339885) (lf 12080021539)))) (node (node (node (node (lf 548883) (lf 16912449571) (lf 548883) (lf 548883)) (lf 88859811084653856798556166) (lf 13960265924) (lf 1076488969238724782)) (node (node (lf 6198790635083801870468) (lf 138552827412566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 15101206735) (lf 68726725247036)) (node (lf 10256777044238822162438) (lf 1499191) (lf 1810525) (lf 3178813)) (node (lf 999903581216882830) (lf 103915996946589) (lf 15504023779) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 11275321384) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 1794253) (lf 1007667)) (node (node (lf 927837190414786694) (lf 15772467302) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702695) (lf 6107619411) (lf 69826371108926)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 15101305037) (lf 3342663)) (node (lf 15100813465) (lf 12819325111) (lf 61029808136231) (lf 13087473688))) (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 101716705222793) (lf 14027432133) (lf 16712130791)) (node (lf 369322658980085779) (lf 11879702697) (lf 52232641470487) (lf 3211529)) (node (lf 12550643867) (lf 1531963) (lf 69825364451415) (lf 3178845)) (node (lf 55528357437477) (lf 811075) (lf 1925227) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 876611) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 7449731087) (lf 8389615675)) (node (lf 1253509) (lf 12550856883) (lf 66526426882073) (lf 3260711)) (node (lf 12684861581) (lf 8389107771) (lf 436900847076180048) (lf 3211631)) (node (lf 125906229502117) (lf 56630687883271) (lf 15906676941) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 13960265864) (lf 17248919761)) (node (node (lf 86321394720901) (lf 15033262176) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 123709085573265) (lf 141304224522429)) (node (lf 10268893319) (lf 34088551858198) (lf 68725987057741) (lf 3277119)) (node (lf 53328528777241) (lf 1135011022429913244) (lf 486445941139456036) (lf 126453501706256))) (node (node (node (lf 1155205) (lf 117659824472116) (lf 1155205) (lf 1155205)) (lf 468396903785332744) (lf 1925327) (lf 67076786634802)) (node (node (lf 97317584773263) (lf 16643981419) (lf 97317584773263) (lf 97317584773263)) (lf 11745419407) (lf 1794259) (lf 17249018081)) (node (lf 17593863946248) (lf 101717107875993) (lf 123709890863261) (lf 3260747)) (node (lf 1008894837687255184) (lf 4228358177) (lf 131407143526567) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 15772074038) (lf 10134610055) (lf 10134610055)) (lf 828755251310133384) (lf 14832738501) (lf 16577781943)) (node (lf 1728659) (lf 11879653521) (lf 396364601467912214) (lf 3162391)) (node (lf 981886983818403986) (lf 4228341811) (lf 12913288357382577635406) (lf 3162463)) (node (lf 55528894341157) (lf 1859779) (lf 1007723) (lf 126454307012636))) (node (node (node (lf 9731907719) (lf 16643981379) (lf 9731907719) (lf 9731907719)) (lf 1053944579064430754) (lf 16040730831) (lf 16980599003)) (node (lf 1482885) (lf 33538661834789) (lf 6241869907) (lf 3195179)) (node (lf 14966595739) (lf 4094074925) (lf 123710025113761) (lf 3342703)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 139104127590605) (lf 14362001443)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 745549) (lf 140753462198480)) (node (node (lf 112711552868493) (lf 15033417824) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 14027432081) (lf 1139548160517701820)) (node (lf 118207768879239) (lf 105015777091751) (lf 12839366271999406604316) (lf 3195205)) (node (lf 2214797329) (lf 4228341815) (lf 129757741859012) (lf 9664708624))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 1679437) (lf 2023603)) (node (node (lf 7674638247921714299016) (lf 1032299) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 14832787653) (lf 3195139)) (node (lf 48380659310600) (lf 136901614280873) (lf 16980353181) (lf 3211601)) (node (lf 417827) (lf 4161241120) (lf 1071983720075411622) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 876589) (lf 1695823) (lf 17181909238)) (node (lf 1253523) (lf 3959857203) (lf 1108007568553951430) (lf 3277083)) (node (lf 270233571774644236) (lf 12685107355) (lf 15101321431) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 2056427) (lf 138548935098396))) (node (node (node (lf 9731907717) (lf 1032259) (lf 9731907717) (lf 9731907717)) (lf 7315267629) (lf 13893165199) (lf 2072701)) (node (lf 47830433718291) (lf 4026966052) (lf 4501428942933745877018) (lf 3326251)) (node (lf 14966546583) (lf 8389107757) (lf 1013431976714698912) (lf 3277179)) (node (lf 30239724216359) (lf 15503777927) (lf 69826438291535) (lf 15302156388))))) (node (node (node (node (node (lf 548869) (lf 1925283) (lf 548869) (lf 548869)) (lf 56628540203047) (lf 14027382981) (lf 16040911023)) (node (node (lf 10268844169) (lf 14362173526) (lf 10268844169) (lf 10268844169)) (lf 12685025453) (lf 53331750412305) (lf 68727664902204)) (node (lf 47832446984199) (lf 12416622757) (lf 14967070875) (lf 3227955)) (node (lf 999903581619568790) (lf 103916399665309) (lf 1859683) (lf 92368640737296))) (node (node (node (lf 872488965) (lf 15771959336) (lf 872488965) (lf 872488965)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 140753327751344)) (node (node (lf 13892722831) (lf 138553766936676) (lf 13892722831) (lf 13892722831)) (lf 4228243471) (lf 1712273) (lf 69827176546398)) (node (lf 12282159239) (lf 9076653869361651925142) (lf 16980353243) (lf 3211591)) (node (lf 10805813393) (lf 69823216705591) (lf 1892455) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 101716705222821) (lf 6241755205) (lf 1859763)) (node (lf 1812127763) (lf 3288702993) (lf 52232775721043) (lf 3318163)) (node (lf 828750302635278472) (lf 1116994424628740248) (lf 53332690001999) (lf 3162451)) (node (lf 1859747) (lf 565315) (lf 57731273498665) (lf 98966515908636))) (node (node (node (lf 22541666164743) (lf 15302418532) (lf 22541666164743) (lf 22541666164743)) (lf 1417379) (lf 7449731143) (lf 2056315)) (node (lf 12147990681) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 3162407)) (node (lf 121506840682651) (lf 1548349) (lf 1843297) (lf 3260781)) (node (lf 99517145063557) (lf 15369543813) (lf 13429720636300764741676) (lf 12080930868)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912769148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 114362498449544) (lf 17248936173)) (node (node (lf 15944059559941) (lf 14362329174) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 1712335) (lf 141304224768221)) (node (lf 10268893331) (lf 34638307680279) (lf 68725987057755) (lf 3277117)) (node (lf 1318945) (lf 139100905971885) (lf 8634112179769926238370) (lf 117657408552976))) (node (node (node (lf 1122437) (lf 100067638165556) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 1925325) (lf 811091)) (node (node (lf 26939175837705) (lf 136354877866086) (lf 26939175837705) (lf 26939175837705)) (lf 12819243183) (lf 5839151123) (lf 17249050873)) (node (lf 7896026202252887867526) (lf 101717107974313) (lf 16980386013) (lf 3162443)) (node (lf 15100813457) (lf 12819292335) (lf 495453140528414790) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 14832771277) (lf 16712130775)) (node (lf 1237139) (lf 11879702673) (lf 52232641372183) (lf 3293449)) (node (lf 14698127515) (lf 4228358203) (lf 69825364418639) (lf 3277149)) (node (lf 29139809902597) (lf 1614019) (lf 893035) (lf 117658213859356))) (node (node (node (lf 9740061023700435124228) (lf 1925187) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925295) (lf 4058707078566841466894) (lf 8523833435)) (node (lf 1482905) (lf 12282388627) (lf 66526963769369) (lf 3309863)) (node (lf 14832345229) (lf 33539064504349) (lf 436900847076180000) (lf 3244399)) (node (lf 125906229436549) (lf 12027664488512300269574) (lf 15906676909) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 100616656707719) (lf 13960249480) (lf 17248919729)) (node (node (lf 95117487743109) (lf 15772418144) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 14027448465) (lf 1153060609606910172)) (node (lf 12282175639) (lf 30239925518358) (lf 53332555702301) (lf 3326271)) (node (lf 2214830097) (lf 1135011022429847708) (lf 468429893160960036) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 468400752277372936) (lf 1794243) (lf 2056439)) (node (node (lf 97317584773257) (lf 16644923512) (lf 97317584773257) (lf 97317584773257)) (lf 16040452263) (lf 1728659) (lf 141304157634784)) (node (lf 48380659310614) (lf 136901614297257) (lf 139103322218653) (lf 3293515)) (node (lf 1335331) (lf 4228259873) (lf 127008828350631) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 828759099802173576) (lf 15906480325) (lf 16577650871)) (node (lf 12013756563) (lf 797232803100295312) (lf 423386749323493398) (lf 3211543)) (node (lf 1286173) (lf 4228341787) (lf 123710025195735) (lf 3211615)) (node (lf 55528357404677) (lf 1613893) (lf 1941739) (lf 10469859356))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 14027448463) (lf 16980598971)) (node (lf 810733705035399300) (lf 32988906012708) (lf 8255152219) (lf 3244331)) (node (lf 14966595735) (lf 4094074909) (lf 141302345474257) (lf 3252619)) (node (lf 8412526037914533249156) (lf 13893165191) (lf 139104127590573) (lf 14362632278)))) (node (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 876621) (lf 140753462198448)) (node (node (lf 918820095555379332) (lf 126459138850916) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449485359) (lf 15101206733) (lf 1153060608667254972)) (node (lf 118209782161559) (lf 105015642742935) (lf 12839492372788972978204) (lf 3227973)) (node (lf 53328528744465) (lf 8523341883) (lf 129757741858980) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 5436448837) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 1925246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 1728709) (lf 3227907)) (node (lf 10805780631) (lf 136901614280857) (lf 9298167940976811278492) (lf 3244369)) (node (lf 811043) (lf 34088887386144) (lf 1108012517094375590) (lf 10201579544))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 5436465223) (lf 140754200477880)) (node (lf 12147990675) (lf 3557187603) (lf 999917328870719638) (lf 3293467)) (node (lf 414348759850500108) (lf 16845873339) (lf 15101321423) (lf 3342691)) (node (lf 88255274414894044026257412) (lf 1876165) (lf 1941613) (lf 10470015004))) (node (node (node (lf 92919001325701) (lf 1597566) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 16040845519) (lf 68727732019293)) (node (lf 30238247673863) (lf 101716973740197) (lf 14967087323) (lf 3178801)) (node (lf 12819062927) (lf 8389107741) (lf 1153045214564941984) (lf 83572547584016)) (node (lf 56628003282983) (lf 127008023109831) (lf 69826438291503) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342339c5d50ce5 0x1f6a463c3eb0a8e 0xd9c1bb869d0a7a 0xc8c31e832a9193) (w 0xcae17483268647 0x1aaa465c6690d55 0x14542b748cd8c56 0x19c035800e919f)) (q (w 0xea40fe831291a3 0x1b8437b81dd04c6 0x1ae435f86bb0d82 0xaec05648d3801e) (w 0x18f432385ba8577 0x235e316831491ab 0x23662af85590875 0x8a46dc63309a5))) (q (q (w 0x2376261803b01c2 0x1a2246fc2db0629 0x45401148e18cd2 0x18ec27248e3821e) (w 0x156c1f984df89be 0x23961bb82f889cb 0xbb40aa48e78c66 0x1dc437648e985de)) (q (w 0x210c2f588388ddb 0x23b631b869691d7 0x16ba477c1ad028d 0x1dec39848f18b12) (w 0x1d9e3b8876691e7 0x198a47ac4a30af5 0xcfc41448f78c9a 0x13a42b848f98676)))) (q (q (q (w 0x23f62f5859c91f7 0xfe427148ff87be 0x240e2ae84e09203 0x1344482c62b0d4d) (w 0x24261ed84c2920f 0x23e440a83411081 0x7a4451827491f3 0x137a485c1c103c2)) (q (w 0xe8c355490d87f6 0x244619e8664921f 0x1f1a489c5c51121 0xa8c189491581de) (w 0x128c2c242a3854e 0x245e16d82fa854f 0xeaa48cc5df0d39 0x246e31682dd0d4e))) (q (q (w 0x205248ec64f111d 0x1944331491f81de 0x248e2f5869e9243 0x2112363c6c70db5) (w 0x1d6c39b46db81de 0x249613184270df6 0x1982493c2170651 0x38c01149298ca2)) (q (w 0x11a423689069257 0x11b61fd802288d3 0x1bf2483c39b064d 0x134237ec2630d96) (w 0x85c191492d919a 0x24c63188596925f 0x10ea48ac0e91229 0x1052499c5290a76))))) (q (q (q (q (w 0x9d249ac413089a 0x21dc0114937850a 0xfec27148779016 0x24ee17780229273) (w 0x24f610c86550b81 0x11b249fc2110645 0x70c12a446d87a2 0x177c34f49418382)) (q (w 0x25162ab890c9287 0xca24a3c66f0d55 0x142a4a4c63b0c92 0x1bec131494b8cea) (w 0x207c1a088988df7 0x253e10d8256929b 0x18724a8c47b0c19 0x24ec194495388ae))) (q (q (w 0x24ee10c865507fa 0x11e427f84550875 0x189a4aac5830b0a 0x134a4abc5f305a2) (w 0x217c4714959919a 0xca2471c1190fee 0x7143f5895b8cae 0x13a426b495d8386)) (q (w 0x14641c1868892bf 0x237649988dc92c3 0x223a495c0f51255 0xbe2499c3bd0746) (w 0x2596425896385b6 0x146434449678432 0x25ae0e882fc92d3 0x7c24b3c967103a)))) (q (q (q (w 0x168411e82910072 0x259c44183df0b3a 0x198c0e1883506ee 0x70c49589678c9a) (w 0x12dc078802292db 0x25b43e788dd91ba 0xf441fa83f91112 0x25b62db805f0386)) (q (w 0xf4407680dd0045 0x105a4b7c05f0386 0x1a224b8c48500c6 0x141433d49738a1a) (w 0xc4a4bac26f04da 0xccc3d449778746 0xcfc41749798f4e 0x1efa4bcc9790672))) (q (q (w 0x1ea44bdc2db12ee 0x25b4275896f03f6 0x25fe1ef85a092fb 0x26060e481d10f66) (w 0x1ee41bb88dd0f3d 0x260c4c082fc9307 0xf444be83370f4a 0x198c2db805f0386)) (q (w 0x13ac4b783f50c9a 0x126c20b497d92da 0xc4a4c2c3db1307 0x24ac3d3498785b6) (w 0x17c0e183d112fa 0x25b64b684eb12de 0x25f64c0838305ed 0x25ee3d381fb12f5)))))) (q (q (q (q (q (w 0x25f6357897d0f79 0x25f44c0c62d0d11 0xddc35787bd0a32 0x25ec3d483370f4a) (w 0x25ee32e86630f4e 0x25ec495c1c31255 0xf441fa88dd0f3e 0x16dc02f81c30c9a)) (q (w 0x23cc3b6497b8f72 0x2626300897d884e 0x18b4487498b874a 0x15244c7c977131b) (w 0x264e3bb86be9323 0x9d24cac00f0dee 0x1cca4cbc389071e 0x69c47449939326))) (q (q (w 0x2666193818b031a 0xbda4cdc37f0d11 0x1ddc399499d85b6 0x264e4c98426933f) (w 0x142a4d0c54909a1 0x16724d1c14f0a56 0x17d42cf49a58bea 0xe2c1c88274934f)) (q (w 0x6141b083b08717 0x1b2c36449a98316 0x1b2e03e84168d93 0x8ca4d5c6670d55) (w 0xbb413a49ad83a2 0x26c61d18986935f 0x18724d9c6750c95 0x17e4145c6250516)))) (q (q (q (w 0x90411049b58c3a 0xde41e149b7855a 0x152408184d69373 0x26f6326865c9377) (w 0x3a4dfc4850ae5 0x1dd24e0c6c10d7e 0x3e409b49c38dfa 0x271e2248684938b)) (q (w 0x70c10e89af064d 0x2726174830a935f 0x26bc17683630c95 0x272e10e81c304ea) (w 0x9d24e6c2e9107d 0xe6c35449cf842a 0x26564ca826293a3 0x98a4e9c5df0d09))) (q (q (w 0x18a42c946f78dee 0x1cce399842693ab 0xe1e1c6838704e9 0x142a1c6c6af1189) (w 0x35c17849d7829e 0x27660d0857081af 0x23424edc3331391 0xcaa35fc6c10d7e)) (q (w 0x17dc2cf46c18666 0x277e31686aa93bb 0x1ae635d86b9001d 0x135a35dc10309a9) (w 0x3fc09d49e181f2 0x53e0a7843a93c7 0x270a4dbc1c3136d 0x1aac1548601073e))))) (q (q (q (q (w 0x1de437049c38d4e 0x17c1e8892a93cb 0x279e35789bc9257 0x27a626a8633062d) (w 0x13524f5c3e70b41 0xccc33149ed8c66 0x22344dd885893df 0x27ce0fd89b093e3)) (q (w 0x17c0e183d111b9 0x19ec06b864a91bb 0x11f423c818d029a 0x25843e488dd0866) (w 0x232c25580f90736 0x212c2a489a109ae 0x27c433489f310aa 0x70c32683e907f2))) (q (q (w 0x279c4bd896d0b6e 0x260417c40d79256 0x27ce16c82f893e3 0xbe24fac0d710b5) (w 0x27d44fbc2db06f2 0x258206bc0d7071a 0xb6419349f58cd2 0xf7c4b588a693f3)) (q (w 0x1b43cd84a7082e 0xddc0d0813d00c6 0x25b41fa88dd0fba 0x86441588bb12f6) (w 0x130a4fdc9e701ae 0x199c32083db12e6 0xf7c4b587d292e7 0x25cc21d85010986)))) (q (q (q (w 0xde41e888dd0f8a 0x8641fa86410bba 0x20b24b9c9fb01ae 0x192a4fec81d0a92) (w 0x21124ffc4b705de 0x40c4f44a018a92 0x35c417883513d3 0x25ec4b683e903f6)) (q (w 0x19341fc865d1256 0x1464500856e81af 0x20fc46e81a10f8e 0x24ac4bd896d106a) (w 0x2342500c3f907ea 0x22f4408887d1326 0x13ec222854713fa 0x58c2b9856f01fa))) (q (q (w 0x27d409e813702c2 0x25b42db851912ce 0x35c19b83f91256 0x198c1bc897b0342) (w 0x1f7a0b0ca010c9a 0x1f3c32584ab1342 0xfa446e816112e6 0xc6c1fc896d0b6e)) (q (w 0x198c1fa865d01ae 0x22fa0b0ca010c9a 0x222432584ab1342 0x16dc1f481610bba) (w 0x35c18d83f912da 0x210a06bc64d0cc6 0x24ac32e80d713f6 0x35e4b7864d13ce))))))) (q (q (q (q (q (q (w 0x3020b0c3390cc5 0x1abc31245b7810a 0x2376357865c91a3 0x24ae3ad87430915) (w 0x13824b3c3410cc5 0x23cc3ab496d8966 0x25be2aa88f3884e 0xf0a4b9c0f909a9)) (q (w 0xcfc331497b8592 0x16de16a85b69327 0x9a61ca82690731 0x62c0c3847d029d) (w 0x15f20a7c3d111b2 0x1ad444e43958aba 0xf0a1ccc9bd01ae 0x16524fdc37f0326))) (q (q (w 0x187a500c2fb0c62 0x302501c62508a2 0x16342df4a05814a 0x156c26e4a078c9a) (w 0x77c4f286f29413 0x155c26e41df84c6 0x12ec27149e58972 0x283632b81251417)) (q (w 0x1cf438ec77b0e39 0x17402f8328941f 0x17f42ff89249423 0x28562c685ba9427) (w 0xc9c50bc2b30449 0x51a50cc6491292 0x284450b4a1b80a2 0x47c2718329064e)))) (q (q (q (w 0x287631984d8942f 0x14cc50fc4990b09 0x288e2ef86989443 0x2366419883f11b1) (w 0x2572512c4930b05 0x285e50b895d823e 0x289e249855b0b05 0x28a62fd83e90b85)) (q (w 0x1992515c02f028d 0x29415e4a2d8d6a 0x28c610e8324945f 0x1a620a6c14d06c9) (w 0xabc49b4a338bd6 0x28d602985be926f 0x137a364c6c9001d 0x194c2df4a378aae))) (q (q (w 0x28ee05180c09473 0xca251ec26d072d 0x28fe174832b0566 0x290631b867704ea) (w 0xcaa521c5890b61 0x12a40614a458caa 0x29262c485b2948f 0x1052525c0a70905)) (q (w 0x16c1924a4d8946 0x2576186895c949f 0x2932528c6690d51 0xdfc3e44a5387fa) (w 0xdfc3ea4a5590b2 0x267c38f4a579162 0x18fc2d1499f884e 0x120415d4a598d2e))))) (q (q (q (q (w 0x88e0e182228577 0x19ea178c1c505e1 0x1764306467b8bba 0x10161e884048c1b) (w 0x8822c7c3d50b1d 0x70c11342218386 0x8960e18224844f 0x7d22fcc5d70bf1)) (q (w 0x7040f841f58382 0x7de0e081f683e3 0x7ca0fcc1c103f1 0x17644a841f38382) (w 0x1b0632886c092a3 0x198a52dc64f0cb9 0x70449b4a5d8c9e 0x17a62e785e8926f))) (q (q (w 0x82a2f3c5cf0bcd 0x6ec107420b8376 0x8360dd820c841f 0x12c2173c1bd05cd) (w 0xf241f744b18796 0xfc61e483f087df 0x180a0edc1b903b5 0xf1c1ec46038ba2)) (q (w 0x18062e8860087b3 0x7722c5c5d30b15 0x1ec4a741dd8372 0x297e19b8920929f) (w 0x26ba4aac3cf12a9 0x6a40a749af8caa 0x286631d8a18829f 0x11a249dc3d11275)))) (q (q (q (w 0x174450944698a9e 0x272e32a89ca9427 0x246a50bc30d142d 0x6e4469491b85b6) (w 0x1b16362800e91a7 0x3a35ec6bd001d 0x1bcc131400f8d86 0x1bce37a82628d87)) (q (w 0xb9a131c6f904c5 0x1c2417346f58e0e 0xb9e38582e68df3 0x109a383c72f084d) (w 0x1cd421347098e62 0x1cbe39b84268e17 0x12c2213c739084d 0x1d2c25847318e92))) (q (q (w 0x12c63a384b08e6b 0x19ca2c5c75f0b15 0x1de436a46738efa 0x1b9e3bc86e68dab) (w 0x1d52392c7790e49 0x1de436147378ef2 0x1c1e3bc87068d87 0x1d8a258c7790961)) (q (w 0x1dec35e47398ef6 0x1bce3bd86f28d7b 0x1b8a384c77b0e11 0x1ddc37546e38eee) (w 0x1c7e3bb871e8dd7 0x1bd2394c7770e51 0x1dc43a046f58eee 0x3e3b8800e8e83)))))) (q (q (q (q (q (w 0x1c2a131c77104c5 0x1d6c367470b8ee2 0x1b7e3ad86de8d9f 0x1caa390c75b0e41) (w 0x1d6c3a1472b8eb6 0x1d1e3ad87508e87 0x1cba362c75b0d89 0x1c6438b472f8eb6)) (q (w 0x1bc638c86f08e2f 0x1c12369c7190da5 0x21cc01147058e32 0x10c621880228e33) (w 0x8a1e9c3d30045 0x1fbc01143cf879e 0x1d2e43880228e93 0x8a1e2c3c50045))) (q (q (w 0xf5401143d187a2 0x10ae215802287ab 0x8a21bc4370045 0x219c01147519036) (w 0x1d6e43d80228eab 0x8a3afc87f0045 0x2124011476390be 0x1dde43580228ee3)) (q (w 0x8a3bcc7ad0045 0x20cc011477b90c6 0x1e363c680228efb 0x10ea011c7cd0045) (w 0x1fcc21d40218042 0x5e00b843a8f5b 0x1eb200ec01d0875 0x201c38c443b900e)))) (q (q (q (w 0x163e0e3858e8e33 0x1d2a3a4c1b70e91 0x1fc41e2474b900a 0xf560e383d4878b) (w 0x1d422c5c1bf0b15 0x1ff43aa47518fc6 0x1d6e407875a8eab 0x1d8a3afc8130ebd)) (q (w 0x1fac3b847638fee 0x1dde40087768ee3 0x1dea3bcc7a30ef1 0x1f9c3be477b8ff2) (w 0x1e163c2878c8efb 0xc8a011c7c30045 0x195c50b478d935e 0x1f3631882fa8f5b))) (q (q (w 0x166a3f7c1d11401 0x24c417b47f383a2 0x1e4529481b83a2 0xddc1bc87dc9067) (w 0xb7c16e89949093 0xbf417c81cf10bf 0x219e1ef841690c7 0x8443b486b8946)) (q (w 0x21c645b8017003a 0x21ce25183e3082d 0x21ee08d8111079d 0x21fe10c86550b7d) (w 0x253c12a828503f1 0xddc1e149318436 0x3740768750929f 0x9f42248924935f))))) (q (q (q (q (w 0x28062ca85970b9e 0x46c43d83d10825 0xdfc3e34a178222 0x124c2bd4a6186f2) (w 0x46c088877c94c7 0x299e10c85ba94cb 0x165a534c0390615 0x8144ca4a6b8392)) (q (w 0xa440fa499583fe 0x1a6c321830b0072 0x3ec4e04a6d8d3e 0x251e2a2894694df) (w 0x8da538c2031485 0x8ca539c13b0622 0x268a53ac1bb0372 0x268e33a85610972))) (q (q (w 0x29de086800f0db1 0x29e607d82e30629 0xc5253dc5450add 0x19dc34d4a7d8c66) (w 0xe14131870e94ff 0x29ee2888a7a9503 0x164c2ca81d307b1 0x4da542c6291507)) (q (w 0x1afc37b4a8781f6 0xf041ce83a114e6 0x2a1c53a83c306f6 0x2a261418a808d7f) (w 0x16ca545c12b09c1 0x3d41e24a8d8406 0x14e44844a8f81c6 0x158c2b088709523)))) (q (q (q (w 0x195c09584e11527 0xc4a54ac4b31522 0x80418b4a978c5a 0x5c00e875e8403) (w 0x1f40614a99917e 0x1d451d4095812a 0x6fc2ca87fa9477 0x3fc5374a9b8372)) (q (w 0x2a76096875e94df 0x21dc54fc1291219 0x175434388b89543 0x17543424aa38b9e) (w 0x24e60948938954b 0x166c553c06b07b1 0xb8431a4aa98472 0x2ab62b184de9557))) (q (q (w 0xdcc557c66d0d11 0x25451d887686e7 0x48c09488769563 0xa7414f86a89567) (w 0xa7414f86ac956b 0x2ae62fd8622956f 0x19c09d80470469 0x1c1c3b085e89577)) (q (w 0x173c13e8443157b 0x2af62e78abc957f 0x2a5c55a4ac184fa 0x1bfa54bc29d0536) (w 0x1c1c39d4ac38d86 0xe9c1894ac58916 0x1c241e68a82958f 0x2b26245873d0e3a)))))))) (q (q (q (q (q (q (q (w 0x2b2e32983f909b9 0x2b1a566c27d0bd1 0x165c361822b05c2 0x1fb41e383cd0ec2) (w 0x2b1e2e78abd0bd2 0x2b3e1ec86c90e45 0x2b3456485d31505 0x122c39e871d0e72)) (q (w 0x28be1d78a2e9593 0x4f2568c65712d9 0x2b562cd8ad38462 0x2b5e564843f0886) (w 0x2b5c56cc06d0279 0x2b5e23084ef0a8a 0x2b6e32b812b12d9 0xc5a56ec54110b6))) (q (q (w 0x4f256fc13b045e 0x3fc35e8ae180d6 0x2a0c3188adf01f6 0x1c7439c8acd1536) (w 0x122c564873d084a 0x1af43ab855495c7 0x74c56f80fb01fe 0x164c2cd8a9b0c62)) (q (w 0x106c20e843f0886 0x11842778add15c6 0x15bc2b98ad70592 0x165256bc4ef0342) (w 0x1bd437b4add8ba6 0x18043544adf86aa 0x2b9631885b295c7 0x1aa2552c5cf1549)))) (q (q (q (w 0xafc1d986b71572 0x18d255cc6690cfa 0x177c55c4ae78b12 0x159c33488e10d0a) (w 0x2ae62778573090a 0x178c574c27b0d19 0x2abe1b68aae95d7 0x178421f89d50d09)) (q (w 0x2a9449586fa95db 0x2abc2b98aed08c2 0x283c2454aef89de 0x6fc2cb83d9141f) (w 0xb0457780050372 0x15cc576846115d6 0x25b2575c4ef0342 0x2bc64598aef8ca6))) (q (q (w 0x2b5e56b82c915d5 0x2b5c575c1a10add 0x1242d94ad789de 0xa7c14d8a4295e7) (w 0x2bde2c4859495eb 0x2be6232846b0b5d 0x2bca57dc72307b1 0x27043814af3808e)) (q (w 0x2bf621f83d88e07 0x164a51cc3f91471 0x10742454aff8b12 0x112c55e441d8846) (w 0x96e500859504b6 0x2c06223844b0b35 0x432581c12b0659 0x2b0236ac7610daa))))) (q (q (q (q (w 0x6845694b058896 0xe7c3b68ae2960f 0x18a42e989250e12 0x2b8e580859515ee) (w 0x152c5828a9b160e 0xb042778ad709e6 0x1bf43b54b09858a 0x2c362e78acd1617)) (q (w 0x2c3e2ea85d10d4d 0x251a583c4ef160d 0x2c165868b05073e 0x165457b86291385) (w 0x1652582cb0f160a 0x1a9c1cf8629161a 0x110458284630d5a 0x1da439083d8960b))) (q (q (w 0x6fc54d8597159a 0x11045838b05000a 0x13bc56b8b090ae2 0x1616282c10342) (w 0x1aa430085891505 0x1db438f839f0ce2 0x2a0e3848733124a 0xe7c54dc6710d55)) (q (w 0x15c45838b049613 0x2b1c36a813a960b 0x165c2c98231159a 0xf1c1e6841b084a) (w 0x14210800b001a 0x13bc0d082c1058a 0x1b56279896e800b 0x2bca4b7c3f90b71)))) (q (q (q (w 0x174c12d4ac78b12 0x96e58084f30daa 0x1ce41ec8acd0b35 0x15c4245873d0e3a) (w 0x4da12dcb0104b6 0x2bdc10746d589de 0x1ce625384108e3b 0x2c46459879d07f2)) (q (w 0x24c28f836b02b9 0x1dac3b486d30e8e 0x2c42589cacd161a 0x2c04589859b07ae) (w 0x2c4e1b383bc9623 0x29dc0638a491621 0x2c5621184651623 0x2c542b8845f1621))) (q (q (w 0x18c117825b0846 0x13bc55d82c5027a 0x68416482c10daa 0x1456b8b0715c2) (w 0x166a12dc4ef0342 0x1b243b58acd159e 0x1b5407d8ae11602 0x2b5c12d8ad31576)) (q (w 0x204443e84ef0342 0x118c3534005800a 0x2b7212dc54b0ae2 0x9ec34346d58b9e) (w 0xe7c1de4acd8bc6 0x2b8c492868315bb 0x68412d8ad30daa 0x2b3455a850f0a2a)))))) (q (q (q (q (q (w 0x1f2a566c4ef0cd2 0x3cc3e04ad381e6 0x27564ea868695c7 0x2c462aa848b0ae1) (w 0xf3a58ac05f09bd 0x1a0c2cd4b17807a 0x1c6c1d583d9077a 0x1b5437986c30e26)) (q (w 0x2c6e24286269633 0x2bc42a085710d6e 0x177c573867d0ace 0x2c641b6866d0d0e) (w 0x145453b80cb0192 0x2aec28c8ae315a6 0x2b8407c84ef0342 0x68409b84ef0342))) (q (q (w 0xe741894a7789de 0x165c37d822f0c62 0x1b5456786c5027a 0x2b8407d82c50582) (w 0xb1455d8a77026e 0x145415f81a10582 0x14645698ae3159a 0x2b5c0028b0709de)) (q (w 0x8be07987d2800b 0x3d41fd80e30ea9 0x29de07c84b309c6 0x13bc09b884f0cae) (w 0x1b141b586fa959b 0x4f41d1806b077a 0x21943fd88a11152 0x1f4c09b80ff01f6)))) (q (q (q (w 0x13bc16082c501e6 0x19c4f14acd959a 0x140d08acc93c7 0x8400e8754800b) (w 0x6541174acd802e 0x2b3e13e8ae8845f 0x1bcc389825b0755 0xf041a78a75124a)) (q (w 0x1f7a56bc4ef0786 0x2b9e1d28ae381e6 0xf0c1be83c115ae 0x2ba607987d695af) (w 0x143c28c868115ae 0x1c72340c3c30a2a 0x73414182331576 0x1c4c38a86f30dda))) (q (q (w 0x2a1412d46ed94ea 0x144428b872f0bd2 0x1c3438d8761070a 0xeac53a86c30df6) (w 0xf041e1834f0dda 0x1bc439146ed89de 0x2aec57b8aa9041e 0x73414182331602)) (q (w 0x1bb627783c30dda 0x1c760e9806b0471 0x1a0628c8ad30d01 0x164c25983d70985) (w 0x15c2542c5cf0ba6 0x15c255dc4f3083a 0x147c20c84410aaa 0x1cdc3a087471576))))) (q (q (q (q (w 0xe14386870f0e22 0x22cc25989008e23 0x290c4e2885b0cae 0xf0415483a50542) (w 0x2c2c2f44abb89de 0x106c569859306f6 0x2aec37683c7079a 0x14341798681150a)) (q (w 0xf0c1e0834f14ea 0x2aee11683168d03 0x1b1455482e301f6 0x29d436186fb0e36) (w 0xdf45698ae90e3a 0x1a0e28a85190d06 0x7341198311026d 0x1d742108b108623))) (q (q (w 0x144435f85170e76 0xc4438886c30dfa 0xe8c0368683150a 0x1a044f18a730742) (w 0xd3c53a850d05e6 0x1427783c30782 0x1a0607a875a8623 0x1aaa188c1a10621)) (q (w 0x70458b46838736 0x3e42a084de8d7f 0xf0a39dc56f0e23 0xb4c311475d86ce) (w 0x29ce2a586aa93c7 0x2abc1be8ae70de5 0x2a9453a83c30782 0x2bb4245873d000a)))) (q (q (q (w 0xc442b9856f08c2 0xdfc1e14a8589de 0x2a160368005150a 0x2a14554c4ef0279) (w 0x2bf421f8a0e950b 0x166c1508a88941f 0xd3c53a82330daa 0x107c1d28a808dab)) (q (w 0x1d0420e848b0aaa 0xe14386870f0e6e 0x118453a86d5039a 0x1b4c3a24385869e) (w 0x107e22280930916 0x1d04007841b0915 0x31c27d814b0dba 0xdec09b841f02be))) (q (q (w 0x19c0368a0f070a 0xf0c1e0834f027a 0x118438e8a7505e6 0x3e27785730ade) (w 0x31e5428311000a 0x278a0afc6710d51 0x68406343118bf6 0xe162fd89d0818f)) (q (w 0x107e3c0853d0f35 0xf42222ca77026d 0x9fc0ef44fb8042 0xcb403581fb0466) (w 0x195c174812b027a 0x22a41d183a5109e 0xf0c1e0839b069e 0x1427782f30342))))))) (q (q (q (q (q (q (w 0x1606387fb1142 0x179a063c4ef0889 0x18020efc72f0ed2 0x28ec3aa44458eea) (w 0x31a2aac4a7012a 0x172c2e4889f0ca6 0x69c2aa40c7800a 0x172c11780c68aab)) (q (w 0x3cc3e74005800a 0x8be1b68adc818f 0x1b4e16082c50df5 0xf041be83a51249) (w 0x8bc36983c30dab 0x1454287825b0e5e 0x172c58246dd8cd2 0x1c3616282c109de))) (q (q (w 0xb042e58ac11505 0x145c063470f858a 0x13cc2a5870e8e6f 0x1c3627786dd0e1a) (w 0xf041d183a50dd9 0xbcc36e87370e1a 0x172c443885d0fea 0xe941e046dd89de)) (q (w 0x2bb455c86d48ddb 0x21743fa88e1155e 0x15142b98461110e 0x1444185cb0ade) (w 0x8742dd46d589de 0x10fc56a470d8c0e 0x3c1648abf1592 0x15cc23085450daa)))) (q (q (q (w 0x217444786dd0ade 0x13bc00288830b96 0x5c00e8762800b 0x12007c8890042) (w 0x69c55840058342 0x1b7638a83aa8dab 0x3d42a080e31541 0xfec09684e28e1f)) (q (w 0x38c43b47158cae 0x1cde25980f50e2a 0x230c3a2c669121d 0x222c387873710ae) (w 0x2c24492470f800a 0x2acc54984de8e6f 0x26364c6831493a3 0x38c43b83fb13a1))) (q (q (w 0x230425980f51522 0x16002888b0e1e 0x1802387c5890b2d 0x12cc56549e38ee6) (w 0x29d62fd86a6941f 0x21c253bc3f90829 0x1a62541c48f0936 0x181c2e04a858cee)) (q (w 0x2a8600e86be9513 0x266a558c63f0b71 0x1514397499b8a32 0x15143994ab98a96) (w 0xfd42e04abf8a96 0x8454c4ac98c0a 0x14342b74a99917e 0x2b5e334899a95ab))))) (q (q (q (q (w 0x15ca56ec5fb0d59 0x14642b74ae78912 0x7140e0830a95d3 0x139c32285be95db) (w 0x3cc07a802295e3 0xfcc1fd84fa960b 0x2c1e2a0890e89f7 0xf42585c37f0779)) (q (w 0x158c26e4b1181c6 0x1dc258cc3f3162f 0x12cc07a80e31272 0x2c7e03a8414963b) (w 0x2632582c0e31609 0x48c3af898d8746 0x1374271854101f2 0x2b5c3ad4b218c9e))) (q (q (w 0x2c1407a80e30ebe 0x2c8e32784b31272 0xf440e289b30875 0x2a4407189b387aa) (w 0x2c6449c8b211646 0x2c8632784b301ea 0x129c591c07d0829 0x16e415b8220964b)) (q (w 0x129c20a42b78b7e 0x163a594c075164f 0xcc206458f8bb6 0x2c8458e4b2b882a) (w 0xe8c1e04b1d8c9e 0x141998b1c9643 0x2c76002864f0cc6 0x2cb607a83fb1621)))) (q (q (q (w 0x1a9a511c3671445 0xa1405c4b2f8cd2 0xb3c05280be9663 0x28c61d78a30814b) (w 0x212c599c3331241 0x31a59acb1d000a 0x223c58e86691336 0x1a6a063cb1d111a)) (q (w 0x19743328637060a 0x11ec260840c966f 0x123c3578b3711a2 0x2ce415f83c09673) (w 0xe8c5488527001e 0x1974447863b166e 0x1abc59a8b1d0342 0xf02002c005018e))) (q (q (w 0x86c12940c795ea 0x2be657c8570963b 0xb2a59ac04b07dd 0x18c1294ac39586) (w 0xe8410383129673 0x29bc10483169677 0x82637d86f70d8a 0x2cf6231845f0b5d)) (q (w 0xb1c1e14af995f2 0x2d0614081da967f 0x19ea5a1c3790d0d 0xf7c0fa4b4586c6) (w 0x30401680a083eb 0x157c512402d817e 0x2d2623e8404968f 0xd422d816f0141)))))) (q (q (q (q (q (w 0xd605d80c10512 0x1aaa0b7c4790809 0x1acc34b445b8a82 0x2d362f586969697) (w 0x28d2481c1191205 0x1abc3304a3580a2 0x2d4603c83d2969f 0x6ac5a9c115028d)) (q (w 0xf840fa4b5580e2 0x17bc0f6859e83eb 0x16e406b85ba96af 0x2d6e2c6859e96b3) (w 0x1d425aec58d0b39 0x138a5afc121024e 0x38c3a84b618966 0x1b025b2c0f516c7))) (q (q (w 0x293e1748651149e 0x2d625b3c05b0449 0x197a5b4c64d0b1a 0x11a4237465f8c9a) (w 0x11be1fc840c88d3 0x130a5b5c4b30985 0x14bc34f4b6d87be 0x2dc6251862696df)) (q (w 0x15ba5b9c12d16c1 0xf0a5bac50f0a86 0x160a567c37d159e 0xf2435d4b778946) (w 0x16343254b798796 0x2df61f084c296f7 0x15ca5bfc3a310f9 0x65409b4b81832a)))) (q (q (q (w 0x2e160d081369707 0x258a5bcc4ed16f1 0xf7c4324b878706 0xbe41bb87ca9713) (w 0x20c40788b8b85b6 0x2e360688a8f078a 0xe7413c82630ce5 0xbdc1e183a10746)) (q (w 0x1fb41bb819b077a 0x19ce16d842510da 0x2dfe1b38b7f0779 0x1acc47a4b8f8d3a) (w 0x2e4e28185071723 0x2e5635984a90b01 0x21f45cbc6690c69 0xb6c5ccc3cd0796))) (q (q (w 0x2e761fa85b89737 0x26825cfc5cb0b2d 0x13a45d0c3cb0792 0x2e961a98aaa9747) (w 0xf341e582db0c69 0x2ea6246857c974f 0xf124b7c65312dd 0x124c5d5c021002e)) (q (w 0x2ebe1bf88e0975b 0x11dc0c54bb18f96 0x2ece0e8870e88ef 0x2e7a5dac65309c5) (w 0x2e7e1e683c703a2 0xa440f84bb790ca 0x240632989009773 0x2a361e683c91519))))) (q (q (q (q (w 0x21a25d6c49f1759 0x29244344bbb9202 0x2efe1fc8412977b 0x1a6a5e0c53d0d39) (w 0x199c31a4bc38a72 0xbe25e2c3cd0796 0x2de442e4bc78706 0x2f2e2c6897e9793)) (q (w 0x211a5e6c2db11c9 0xfcc2714b8d971a 0xf2c1e484d4979f 0x2f4e32784e097a3) (w 0xef25eac53d0f95 0x40c26c4bd786ee 0x2f6e38082ca97b3 0x24d25eec2c90781))) (q (q (w 0x21bc5d64bdf87f2 0x2f865d38830975b 0x19825f1c74510f9 0x14345d84be58d6a) (w 0x1ad42c1857b02ce 0xf2c1e48bd882cf 0x2f662ae885c9763 0x13825f3c5411762)) (q (w 0x24e25f4c4dd00ba 0x2fae5c684b30c9e 0x4a4200c40109bd 0x2fbe2998bed803a) (w 0x2fc632784b317d1 0x725f9c64f11b9 0x138c26f84730972 0x16c3278415126a)))) (q (q (q (w 0x1ad432e4bf580a2 0x167a5fcc64f17ef 0x2fd42df4bfb8bd6 0x2ff602d84e297eb) (w 0x1f2c5ffc19b17ad 0x264c41883a301d2 0x19342a48bb10f56 0x2ec435a88609763)) (q (w 0x217442389bd10fa 0x1d1443c4bb197d6 0x14bc59b4c018d5e 0x300e181859e966f) (w 0x1362602c49f0039 0x1eac08181670a82 0xf242518a2d067e 0x59e3348be10796))) (q (q (w 0x6b420a8955082d 0x14bc2bd4be180f2 0x293420b895502ea 0x128c5f0834300f6) (w 0x199459b8b8d10de 0x218435a816710f2 0x21f44238beb10ba 0x5d62758ba082cf)) (q (w 0x26c24aac3df0b39 0x20c440c8be18406 0x5d43d5833f0682 0x21740bac66510fa) (w 0x2ec4434884717d6 0x15243a24bb182ce 0x21f42a48c00980f 0x2fac42e81671762))))))))) (q (q (q (q (q (q (q (q (w 0x2e2c4184167908e 0x2fae0778bb181d2 0x59c43a8b790f56 0x150454f4c01908e) (w 0x21d42778b849813 0x72605c7ab02ce 0x12cc5484c0d8ac6 0x302660488ca981f)) (q (w 0x19a4604830f0c69 0x158c00e8c0f10f2 0xf2c4378a9f0a0e 0x552187c87d079a) (w 0x302a284c6770a12 0x211c600885d061e 0x141c606430f971a 0x1adc1fd8c0f09be))) (q (q (w 0x21742b3886f023a 0x59c5c68c01061e 0x30062478416861f 0x125f5cbeb108d) (w 0x2dac42e4c0996f2 0x13bc2b7850d16f2 0x30362b18a9e9817 0x2b4a608c66910f9)) (q (w 0x20c443e86691336 0x2b4e43c88471736 0x190431b83fb09cd 0x21f458384e78252) (w 0x5a434d4b078cce 0x2f0c00e41698a7a 0x5a40aa856306ba 0x5a600c886f0a0e)))) (q (q (q (w 0x1a64281845917d9 0x6845bf886f0d36 0x1eac5698b0702d2 0x2e34423830f17d6) (w 0x21d45f587ab1792 0x5520b4c84702ce 0x142434d835d1726 0xff4209430f8a5e)) (q (w 0x64359830e88b3 0x3a40b48861171a 0xc3c5bc87aa861f 0xc3e423816710ea) (w 0x1a662ae850317dd 0x5541ae86b30d35 0x21bc34c80190a12 0x1acc43045099726))) (q (q (w 0x15fc0b2869a8d33 0x142427386990a6e 0x5a4430830f10ba 0x5a4430855d171a) (w 0x15f20b2c30f10ba 0x64c1de430f8946 0x2b4e2ae8a9e8a13 0x258a583cb7910ba)) (q (w 0x3bc074883114c2 0x21e458387ab16ff 0x5a4430816510ea 0x5964238b8d02ce) (w 0x103425b805307a5 0xf7c5b6897f0062 0x59e3f884a310d6 0x21e20b4c4b316d9))))) (q (q (q (q (w 0x16142a086b317c6 0x745d64b078afa 0x59c3228b6c971b 0x2e4e0d68b0682cf) (w 0x725d6c4a3108e 0x10524a2c4e5128a 0xf6c1fd8945009e 0x128c25984c3151e)) (q (w 0x2eb43d584ed10ba 0x6b43d5494590de 0x2c1c1e583c90d76 0xd3413a4bad8946) (w 0x1b8416882cd0d86 0x17ec15281db0c42 0x16bc2d985df0502 0x2a3440c85970b26))) (q (q (w 0x217453b88690b8a 0x21bc3f883c9175a 0xf1c003886d0fda 0x1e25182f3079a) (w 0x2514003807b151d 0x2eb6423816710ca 0x21745e1c4b31201 0x1eac09d86bb01f2)) (q (w 0x172c5468b9310d2 0x1c0318bad1032 0x59c43283cb0792 0x25142518b07031e) (w 0x238443e4007908e 0x21e429887cb06fe 0x21a20b3c50d0a5e 0x59c0034945941e)))) (q (q (q (w 0x59e00e8baa800f 0x2e32542c5eb1509 0x59a546c49310de 0x204439416790de) (w 0x2e4e2af857c971b 0x2eae24f8535160d 0x21725d6c3a30775 0x15042ab8be389a2)) (q (w 0xf245d386670a16 0x2a3425a81650796 0x6a45d58531160e 0x2a3642380071062) (w 0x2c1e2af855902cd 0xf242a0855d17c5 0x2a345c54bab8796 0x2a3642380071062))) (q (q (w 0x2e2e1e683cb172d 0xb6c2978b9910f1 0x2e2c34c8878972f 0xb6c2b3857b10fa) (w 0x157c4188b970926 0x211c0038bb08d33 0x2f6454684ed0f56 0x130c32086969733)) (q (w 0x252a5d8c44d08a2 0x20c25ecc167096a 0x2f8e42380071736 0x1eac24c81ad0af9) (w 0x21725f5cb9709da 0x21e45ec8beb181e 0x59434c8b9917c6 0x1c4188a8d172e)))))) (q (q (q (q (q (w 0x6b42c24007908e 0x211a34cc52d0d6a 0x1ad4296857b17ce 0x1c43a86990f56) (w 0x14d40d4857c8d33 0x2a361d183148a6b 0x6a43e54b9985b6 0x2cdc43c88e106fe)) (q (w 0x2e6c43c4b3790fa 0x211c5cb88309737 0x15ec2c1850d166e 0x1c43a8699160e) (w 0x1e00388750d6a 0x1a34cc0dd0789 0xde417b40078946 0x2cde25d8900960f))) (q (q (w 0xfe43278bf5056d 0x2f660768698972f 0x2a3a5f1c58d172d 0x2f9e32784b31272) (w 0x20c452d86af1735 0x21825cdc84717ce 0x21f44238007180e 0x21a25f3cb9b10ba)) (q (w 0x211c32e81750c9a 0x2e6c42e800710c2 0x5d65f388790d5e 0x2e6e250809b0185) (w 0x1fb643687ed1585 0x7b40fa83fb0825 0x21d442388191812 0x2a3c003886102ea)))) (q (q (q (w 0x165c2e28bba83eb 0x18c0fa81e910ca 0x7245c2813d01f2 0x21d427783cd078e) (w 0x1c43081a102ea 0x139c28541f58966 0x15c40b3850d0a82 0x1054242848f0ae6)) (q (w 0x5941fd807b126a 0x13bc259800710c2 0x21840d0817510ea 0x2fa20b2ca8f000e) (w 0x25fc60586390a82 0x59440c8c0907be 0x5d443a884703ea 0x12cc00388610342))) (q (q (w 0xf7c5ae4165951e 0x211c0b28bc883eb 0x2e3a0b2c17510ea 0x19f42f5867317aa) (w 0x199c0038861108e 0x139c608887889cf 0x1c4308ba70342 0x139e42381651062)) (q (w 0x59c2e285631289 0x2e3c2ef85f10b26 0x19cc3e5853d1346 0x139c4328c1110f2) (w 0x199c0d083cd078e 0x21845bc885d174e 0x21d40b28831000e 0x130a0b2c84702ea))))) (q (q (q (q (w 0xf7c20644e78a7a 0x25161f9848f0ce7 0x59a547c6090c3d 0x2b0e29c8527128a) (w 0x20c459580db0789 0x1e40458819173e 0x1eac1f9848f082a 0x21940ba887502ca)) (q (w 0x14e429381671586 0x2de61fa84149587 0xf2c1e489a110f9 0xef25c7c00710c2) (w 0x2e3c42e4ba78336 0x11cc2074ac39586 0x10c408e84df00f2 0xfcc07680dd0982))) (q (q (w 0x2eee03c8430971f 0x2b0c2748b8f10b9 0x1fc4293853902ce 0x5d443a800710c2) (w 0x211a561c1650f56 0x21e40b287ab16fe 0xf12561cac316ff 0x9525c7c07700fe)) (q (w 0x8842dd4bc98436 0x2f9e1fe85b897ab 0x21845d1cba310f9 0x1e0ba8875000e) (w 0xf341e385c50b25 0x7ec4bb887c97d7 0xfe453b86110b82 0x206443486530116)))) (q (q (q (w 0x5943d58b9f17d6 0x211c16d800710ba 0x5d62ef817510ea 0x2dfc5618bc50d39) (w 0x5d60ba884705b6 0xb6c0ba836705f1 0x3bc4184175908e 0x1eac4328175108f)) (q (w 0x2b0c0b4416582ca 0x1e0b2800710ba 0x59c5068bbb0825 0x1c43787f109f6) (w 0x22c0a287ac82cb 0x1a620bac11f1202 0x1c0b284b90e2a 0x12ec0ba41659306))) (q (q (w 0x59403c83c505de 0x12e42704165800e 0x12e42b084e082eb 0x1eb600386570d33) (w 0x11c43d6849b02cd 0x47c04084170826 0x16720b2c165000e 0x19143d6c5a11772)) (q (w 0x2dfe25184169587 0x21845dcc19b129d 0x17242d9852f0456 0x1634345886910f2) (w 0x7242d285a10bbe 0xf2417c82fd0c5a 0x1a2e1bb850d079a 0x206407484c30f96))))))) (q (q (q (q (q (q (w 0x20c419c8875066a 0x2b0a5ddc0070662 0xcc419a8bbb01da 0x2e8c42e4bbb800e) (w 0xf120b2c86102ca 0x1c08d811110e6 0x21ce0b28bbb11de 0x2064561868b0985)) (q (w 0x3740748b8f0f96 0x59417981ad1456 0x59642388731776 0x13c08880810789) (w 0x596003887302ca 0x21d2345c21904a9 0x2eec0b288739242 0x195c1964165800e))) (q (q (w 0x2eee1528602971f 0x2ef60fd82191779 0x21d45e2c921000d 0x2e7c40c4ba39746) (w 0xcd4418887517d7 0x1c5d183310672 0x2f625d1c16510ca 0x12cc0038bed8e2a)) (q (w 0x20625d1cba310ba 0x17142e588690432 0x19445f24bef800e 0xce45d1886117cb) (w 0x22c20b4bf5800e 0x21d40458bea9813 0x2fae0b2886517ea 0x206a605c11b17b1)))) (q (q (q (w 0x206e40c83790b96 0x23ba608c52f0985 0x2fac5cf8819066a 0x21d45d18861000e) (w 0x302c0b2886517ea 0x8641944165800e 0x5960b288469747 0xf8443d807911dd)) (q (w 0x2f640b287f1000e 0x5941ef8bb697b3 0xcc441883351032 0x2fb25dbc00717b2) (w 0x2184274885d0966 0x2f125dbc007176e 0x1c5db88750672 0x5863288160976f))) (q (q (w 0xcd4418881b10e9 0x1c1e383310672 0x1c5cf88729037 0xf245de48739036) (w 0xafc1dd4bbd800e 0xc8c1288bc58736 0xf1c2cb81c9177a 0xca25dec007079a)) (q (w 0x195443f8bd98c8e 0x171443483e11276 0x248443a8bbd17de 0x1c3f888731032) (w 0x206e423881b02ca 0x2452423c54115a1 0x206c439c37906fe 0x2ef62a0857c9037))))) (q (q (q (q (w 0x206e0b2881b1711 0x20625c4cbb71755 0x21940a38b9f066a 0x6b42be83df0816) (w 0x2e242978165000e 0x3bc418881b10f2 0x158c1ed81669713 0x195c25984e10ac2)) (q (w 0xf2443e89a110ba 0x21840b280070796 0x2d3a0b3cbb71712 0x21d45c4c6510672) (w 0x206c43c800702ce 0x59c1f0887a82cf 0x5960b280070fe2 0x7c20b3c08b028d))) (q (q (w 0x163447f481b851e 0x2ede04182549757 0xc5a5f5c3790779 0x19541924bed91b6) (w 0x2fd63268b4e97df 0x105c23d80530809 0x13cc2134c0b881a 0xea44924c138896)) (q (w 0xf40f84c15874e 0x16cc152820a982f 0xcdc3324c198b5e 0x292e2488a4a9837) (w 0x5c00e80210ef1 0xd840aa4c1d8f72 0x30162468c04983f 0x15ba610c8db0629)))) (q (q (q (w 0xc041784c2389d2 0x45c19142f181a6 0x217e42f82f88603 0xfc2612c52d1211) (w 0x15244ac4c2788be 0x3d43a44c298746 0x30b608f84e29857 0x249a617c50d11c1)) (q (w 0x267c57e4927825a 0x30c60958328933f 0xca410b80e31855 0x2eda619c32f05d2) (w 0x49c3a44bb783ce 0xcbc18f8bb7976e 0x16c615431f819e 0x30cc067831f064a))) (q (q (w 0x2eda18fc32f05d2 0xc7c19780cf0642 0xafc03182588643 0x1f040c983c3027a) (w 0x13b440181b7070e 0x3bc3d086570fea 0xc2c1b38b331012 0xe1e19782e9063e)) (q (w 0x84419182af04a1 0xe1e190832f070e 0x1f0610883af0645 0xd9410b80d10e91) (w 0x1f0413a83ad0646 0xe1c01c830903c2 0x6dc18f86370642 0x6de19782e91006)))))) (q (q (q (q (q (w 0x28c218fc21d1429 0x13b409b43218caa 0x1d262ef8594870f 0x20323e0c7290edd) (w 0x14344e947f591fe 0x12ac1ef8b6d0b3a 0x6f440886690c6a 0x17243ff858d037e)) (q (w 0x6dc3f085cb0ff6 0x16343fa8b331012 0x17243ff85cb0ff6 0x2ccc40481b70fc2) (w 0x12a40d980c08feb 0x200e48284d28fff 0xf5c1ef85970ff5 0x129c0df81b9082e))) (q (q (w 0x1e84036878300c6 0x6e40dd823501de 0x6de0db87e10fea 0x27720dfc6b10cc9) (w 0x19144bf478383da 0x6f40dd89768f43 0x19a42a486a68377 0x1fd62a4890e8fc3)) (q (w 0x20423fdc50d1845 0x6de0db87e90376 0x4f20ddc2151511 0xd9c4a142158322) (w 0x6e40de82fa8fd3 0x1a6a0dbc1b70fca 0x11cc2c241b98a7a 0x1f962a4856e837b)))) (q (q (q (w 0x308a404c4410a3d 0x2682406c5490342 0x204612d845f0c56 0x53218fc655063d) (w 0x121447d414d85da 0x250e0d083c291ff 0x18324e9c113166d 0x285630f862708ea)) (q (w 0x162a0b2c1650f55 0xccc527458b879a 0x28c62598bd28f57 0x290a524c5c51491) (w 0x17145634a4f8b8a 0x2b1e3268b589513 0x2dca599c44f1761 0x195c4934b378cae))) (q (q (w 0x2d6619a8920924f 0x2bda5b9c5cf1825 0x444984bb18b8a 0x2ede0ce8bdc9263) (w 0x1c3a538c5c714e1 0x15242b84bd38b8e 0x16f431c85c09827 0x170603d89308b7b)) (q (w 0x24c62e485cb113d 0x30ae3c985c50f29 0x30ce414807b10ed 0x245a505c0cf1415) (w 0x845504c3583a2 0xac22483d89543 0x1ccc38f83d8986f 0x30e60ec82fa8e3f))))) (q (q (q (q (w 0x30ee10280670469 0x30f62f982d30c4d 0x192a61fc203062d 0x115c34f4c418b1e) (w 0x24a619989289887 0x1992622c4a50b09 0x3f426a4c47867e 0x1fb43814c49895e)) (q (w 0xc4a381c1b70596 0x4e21a8c34f06a2 0x228c56647ed8206 0x312e0c9813c959b) (w 0x31362f9838f0d3d 0x952627c0fd09a5 0x1d7a628c077042e 0x154a629c11d0226))) (q (q (w 0x21f445e87090eae 0x1d5e07a8b108aa7 0x13b4588c10317d9 0x315e27484d298ab) (w 0x165c2c982810bd1 0x1e1262dc62f18b3 0x1e5c00e80170042 0x6f60de857e98bb)) (q (w 0x2cfa62fc5370d39 0x11c0854c61833a 0x2c52085c3150626 0x14c26f4b1580b6) (w 0xfe44f24c63809e 0x153435349e58ca6 0x235c3544c658cde 0x319e39683f091af)))) (q (q (q (w 0x6dc2a6854f1249 0x15c4220856e98d3 0x270e0db89c28883 0x218a509c1b71425) (w 0x6dc4ca4863836e 0x28060db8a00932b 0x1af235cc1b70d71 0x6dc36446bd836e)) (q (w 0x27060db89c08d93 0x1bea362c1b70d89 0x6dc37e46fb836e 0x1bde0db86f68dfb) (w 0x1bca361c1b70d85 0x6dc13146f3836e 0x1cde0db873684c7 0x2b7a492c1b71249))) (q (q (w 0x6dc3694adf836e 0x2a060db8a808da7 0x29ba586c1b71619 0x6dc1044a6f836e) (w 0x30560db8c148413 0x2c6a0dbc1b710bd 0xb1c245485f857e 0x1cf638489250e7a)) (q (w 0x2c6e03b821704ad 0x306a635c0e90fa9 0xf842094c6d8d5e 0x1b14377820c98df) (w 0x213c2e288508ddf 0x31ce385874e98e3 0x2f2c4424c759012 0x1b1437d4c779106)))))))) (q (q (q (q (q (q (q (w 0x220c0e8881c98f3 0x188424080bc98f7 0x17a2240c5f3051e 0x16245d985950892) (w 0xa143104c7d83a2 0x1bac1054c7f8522 0x19344594c818dee 0x5c00e877a9907)) (q (w 0x1872642c8970042 0x109a643c5f10936 0xe743694c898d92 0x2ba2645c3bd0786) (w 0x13a44d04c8d8336 0xc5c31885b0991f 0x195c09284e09923 0x115462144bb8976))) (q (q (w 0x310e0e882fa88ab 0x273a649c6430d2d 0x1d3428e49cf8386 0x9b41c94c958e0e) (w 0xcbc4e44c9784ca 0x151c2a187329933 0x327614f86009937 0x2d3a5d1c6551745)) (q (w 0x40c18a4b4f8ca2 0x8642e14c9f85b6 0x1764251861c9943 0x175c4aa4ca38bae) (w 0x15244654ca58bb6 0x32a6361871a994f 0x2f9a533c65514cd 0x1c625f3c5db0bb2)))) (q (q (q (w 0x1774534864b01aa 0x1ca41f84cab8bb6 0x47c1944cad8e66 0xb6c1018312995f) (w 0x32ce0e88acc9963 0x32ca65ac0cf028d 0x10bc16c82fb0b3e 0x176c2eb8439086a)) (q (w 0x32e61018236996f 0x26b262ac20318a9 0x2d9c1934cbb8406 0x1a9418c4b67864a) (w 0x12cc32b864a997b 0x32fe17485db0bba 0x1764276896f001d 0x176c21c8435085e))) (q (q (w 0x330e1f485bc9983 0x1a12633c6c918cd 0xfa44f04cc58cd2 0x2f043ec49e1865a) (w 0x18cc35d4cc79176 0x2b1c6424cc9862e 0x167c60b859c9997 0x176c2eb826b182f)) (q (w 0x333e08284d2999b 0xff406d80eb0e31 0x334e06e83d099a3 0x3356286869d1175) (w 0x32d250dc05b1435 0x2dfc1f083d1035a 0x335e40384e9112e 0x335c66cc3f91111))))) (q (q (q (q (w 0x33043dc82430482 0x17642dc8be70b76 0xf846694cdb8bb6 0xb5c04384a7082e) (w 0x9ac5f385b919b6 0x176c13788070bb2 0xd12669ccc10f72 0x20cc20a8cd701de)) (q (w 0x9ac16b84a5010e 0x195466087b904de 0x194c44484e9112e 0x2eb266dc8b719a6) (w 0xcec45d883f06f2 0xafc6518cd70d66 0xff404584e9112e 0x336c32a8855117e))) (q (q (w 0x194c4448cc10f72 0x22c52688b719a6 0x2224274889719b6 0x33043dc8cd30ca6) (w 0x28b444b4ca3916e 0x17642dd8ac70482 0x3306651864d0bb6 0x225c35a84a90c39)) (q (w 0x330416b8cd3958e 0x9bc2ec826b1946 0x334a651c5db0bae 0x33062ed85d70bb2) (w 0x1344669c4ab0c95 0x15f42a0855d1112 0xf0c344818f0a1a 0x19a415f85db0bba)))) (q (q (q (w 0x176c2ee8cd299af 0x336e298857c99a7 0x6c466984d10a82 0xfa466b837f0fb2) (w 0x187435988bb117e 0xb5c2ec85d70952 0xc6c66c826f04d6 0x9bc5f382211946)) (q (w 0x334e2ec85db0b76 0xba466b83671955 0x18cc17c4cd787d2 0x14342be854109a2) (w 0x335c41f83790d12 0x334c1fc8889035e 0x176c2dd8be70442 0x328c35988bb0cd2))) (q (q (w 0x175c254861d117e 0x9bc13582d70bb2 0x14c43ec4cd387d2 0x15040c7837f0afa) (w 0xe8c3a283c10776 0xafc669865510aa 0x187445f86b31176 0xb5c2ec85d70952)) (q (w 0x26a2669c26f04d6 0x15c1e08541031e 0x8841d1874500b6 0x16e42de865510aa) (w 0x1acc45d82bf0bb6 0x175c254861d117e 0x9bc13582d70bb2 0x17402c89a899af)))))) (q (q (q (q (q (w 0x334e6698cd699b3 0x5560c681a702a9 0x16c02b818d8316 0xec411085650032) (w 0x16e42de86550ca6 0x10e421a82730bb2 0x9ac16b8cd30bb6 0x55466c4cd784de)) (q (w 0x10e400c805d00b2 0x55613782730762 0x336615f818f1641 0x337601d80d107a1) (w 0x135a66fc1a11641 0x33740c34ce18a92 0x21c20b8ce101f2 0x129c66c8cdf0f72))) (q (q (w 0x201c262856502aa 0x328c15f8439086a 0x9ac16b8cd3112e 0x215445f8cd707d2) (w 0xec613782730762 0x2224329840317a9 0x176c13785d90762 0xfe466b43b199ae)) (q (w 0x337418e818697ab 0x45c0d58417028e 0x1fec34e4cd9810e 0x1d740d085d70bba) (w 0x33643dc81a1057e 0x129c2a488b7100e 0x1adc137826b05ae 0x22242b284a70c3a)))) (q (q (q (w 0x19542dd8be717aa 0x10d42ec88bf0762 0x225c2ed85d70872 0x9ac16b8cc119a6) (w 0xf421d8ccd704de 0x22223aec0e501b2 0x225c45f8549141e 0x175c2ee86968ff7)) (q (w 0x228c485859e97ab 0x176c2eb827304de 0x176c2ec8a669217 0x16f40aa875c94cf) (w 0x1ee40cd87d9100e 0xf040d187970342 0x22fc53388550746 0xec444b82bf0bb2))) (q (q (w 0x1d764ef831282ab 0x22fc1d1815503f6 0xec453388550ff6 0xd9c16c830a82ab) (w 0x8ec45f8bad12ee 0xec415f81fb0482 0x40c53e86ba8ff7 0x1aec66887b88d77)) (q (w 0xfa445f88890746 0x1fec2dd85bd0ca6 0x1fee65185db0bb2 0xddc45d8c5f0fb1) (w 0x17741dd836706f2 0x2f9e15f85d714fb 0x20fa660c3a3117d 0x33040aa87fb17ce))))) (q (q (q (q (w 0x1fee2598c1082ab 0xec40aa8a6710a9 0x22fc1d1892c82ab 0x176432a8ca0925b) (w 0x17642de4be78bb6 0x7ec4c788be9943 0xec45f388551942 0x21524c7c1550a82)) (q (w 0xfe45338889125a 0x5542a0898f07d2 0x23ba0aacca30762 0xb543cb43b1822e) (w 0x24b644b81a311df 0x39c45d8379107d 0x6743ec87b918be 0xb543cb898f832e))) (q (q (w 0x2eb41e08367125a 0xafc2eb85dd0746 0x175c2ee898e94cf 0x263e15f83c106ce) (w 0x152461188cb19a9 0xd9c4c78897125a 0x195c44485d70bba 0x215415f88ef0776)) (q (w 0xcd4180492d94ce 0x23be0ce88ee931f 0xf0c1cd898f0f72 0x14344064be7857e) (w 0x22ec62f869d112e 0x17741bb83790fb2 0xc8a62fc3670bae 0x317c41f832f138a)))) (q (q (q (w 0x263c3dc8be7076a 0x195c444892d0736 0x4da496ca6710aa 0x3bc3dc8a678206) (w 0x3bc3dc4be7876a 0x32861e088ef18bf 0x331a651c8ef0785 0x17741b3837706f2)) (q (w 0x24b445f4cc78bae 0x1ee46638ca2925b 0xafc1d18855131e 0x175c53e88bf0736) (w 0x331c1dd4a7d857e 0x1ee2668c2bf1947 0x258c0d08855131e 0x33441cd8cc70786))) (q (q (w 0x29f615f8a7d112e 0xc92668c1e70e31 0x2eb442a832f05d2 0x24b415f88bf178a) (w 0xc625e2ca7d107e 0x12fc2094cd3899e 0x32ac32582491422 0x177419782e91392)) (q (w 0x23bc1e04cab8bb6 0xafc0778be70f72 0x2f141b38cab10aa 0x24b453e883f1112) (w 0x9fc141859491df 0xafc6608ca0978b 0x952650c83f17cf 0xcbc174892719a2))))))) (q (q (q (q (q (q (w 0xcbc1748329024a 0x20fc4968ca110aa 0x30c2493c8ef14fa 0x6743cb4ca185d2) (w 0x39c38c87b900e6 0x2143dc407381be 0x1f640cb81930f2e 0xf04039c02f00e6)) (q (w 0x93465088551982 0x29f441f88ef124e 0x1ee206fc2bf125a 0xc2a073c4ed0116) (w 0x20c1b3871905d6 0x92403983c300f6 0x104a039c2bf049a 0x330442a42eb965a))) (q (q (w 0xf0c1e083671932 0x3cc3ec48ef857e 0x165c0e488ef0326 0x13b444482eb07ae) (w 0x17140398589100e 0x1ce4858155115a 0x7e2175c0df18be 0x258c42a48ef8072)) (q (w 0x23bc12a83351217 0x39c3dc8cc7194a 0x37c135888909da 0xc8a073c2eb107e) (w 0x330442a811f066a 0x23be15f83bb0736 0x249e2e28ca51145 0x195c44b855d1515)))) (q (q (q (w 0x33043dc885509de 0x12cc66383bb11de 0xbac41f80df057e 0xaa449240df81ce) (w 0xda41ba86fc81cf 0x23be651883e85d7 0x24b642a83a3057e 0x337c53ec6b5112d)) (q (w 0x24b419e86651517 0x22fc15f8a5f10aa 0x23ba496c0df116e 0x297c42a83a301de) (w 0x22dc49687b9057e 0x2eb206fc8bf01be 0x317a477c2bf198e 0x199435a889719be))) (q (q (w 0x225a496cccd057e 0x222430e84eb0952 0x175c2ec864f0cb6 0x32862598888965b) (w 0x2cb4545ca8b0cb9 0x3334496833f0f72 0x9bc13582d7057e 0xafc54587b8925b)) (q (w 0x32ae2e38cba9947 0xcfc3dc8b2d1945 0x20fc137826b05ae 0x209c49688a31956) (w 0x2cb615f8155115a 0x225c44484eb18bd 0x199433186b50c9e 0x228c655883f165a))))) (q (q (q (q (w 0x55445682bf125a 0x21c20a492d904e 0x225c4c88888965b 0x199433186b50c9e) (w 0x225c2a489d898bf 0x222430e84850952 0x328c4ecc64f0cb6 0x20fc62f833f0f72)) (q (w 0x175c2ec88a31956 0x9bc13582d7057e 0x209c0aa88ad0406 0x17644ec4ca3925a) (w 0xcfc3dc8a8b0bae 0x24b46518ccd18be 0x55445682bf0406 0x9bc13582d7104e))) (q (q (w 0x22ec0d089b8925b 0xafc35a86af112e 0x1ee432e89d9907e 0x215432883390666) (w 0x21543288663125a 0x25da496c0df125a 0x1cb2545c20315ca 0x133c23383ef0d92)) (q (w 0x1aa4020802905c6 0x25dc54582330632 0x80c1d187451972 0xf3a171c5c90cd2) (w 0x10345928a0d1652 0x12ee2ae84ba95cb 0x1b2c1fd83e10e31 0x2b941fd84bb0e32)))) (q (q (q (w 0x22ec1718855100e 0xb5c254861d0d66 0x9bc13585d90bae 0x209c49688b7112e) (w 0xafc0aa88ad01be 0xf8420842e390de 0x10d4008807d080a 0x38c41f44bb82aa)) (q (w 0xf5c65288a31766 0x10340aa88ad0b92 0x55421a84050e32 0x3cc41f4b258976) (w 0xf5c65288a31766 0x28c05d80a116fe 0x6bc25d8b2500ea 0x10bc44b84a905c6))) (q (q (w 0x1724137826b05ae 0x55445680df104e 0x2652171c92d116e 0x17346478a49095e) (w 0x30a442a442f90de 0x28c03080f9024e 0x17fc37b44bb80ea 0x3144ca89c11486)) (q (w 0xfa425d83ed0e32 0x165c0e681d3085e 0x32941f088a30b12 0x9ac16b886f0b9a) (w 0x13a42a48b0904de 0x55445688270b92 0xb8c49688b701be 0x129c206442f87ae)))))) (q (q (q (q (q (w 0x37c137826b05ae 0x632217c889085e 0x6405188cd0736 0xfa4202805d191e) (w 0x22242b28549085e 0xb5c21c843504e6 0x55406f826f04d6 0xb8c2b3892d116e)) (q (w 0x253c4e68b8e831b 0xafc0cd83c10736 0x33340f98cb6885f 0x9ac5c782e9107e) (w 0xfec38c41f3904e 0x1ee406c80e515ca 0x7cc1cd83c10342 0x2154095842f0fb2))) (q (q (w 0x172415f88071516 0x22dc0aa88ad104e 0xb5c25382e3125a 0x634137826b01be) (w 0x215409581f2885f 0x6841e0839b0746 0x10bc1f48b2d0f72 0xb5c15f84a7031a)) (q (w 0xb8c06f826f04d6 0xe6c07c832c81bf 0x37e06f88be831b 0x26420f9c1a10781) (w 0x46426f42e38406 0xc2e31e830a885f 0x1f6221cc2030631 0x1d7225dc19b01d2)))) (q (q (q (w 0x80c1d18a8b19a6 0x286c08f82268c7b 0x331c1e147d9828e 0x1e5c41f819d100f) (w 0x1ce15f82d500e6 0x1cc11287150445 0x9bc27688890966 0xb5a039c0df02aa)) (q (w 0x89402f826b1652 0x9ae06f815504de 0x63c0778807107d 0x37c15f826f0fb2) (w 0x17c20247d982aa 0x22242748897149a 0x9ac1218155086a 0x90c12087d901be))) (q (q (w 0x37c03987b904d6 0x144121822480e7 0x88c02f8b368483 0x17c5fe4243844a) (w 0x175c11d859e886b 0x293211dc0df0bb6 0x9040fd8a4907d2 0x55445680df04de)) (q (w 0x1f66135823b1146 0x180c403c6fd0ee9 0xf041a78bc50552 0x17343cb81a30786) (w 0x290c2338589057e 0x249c3ec88971492 0x22b4135823b1146 0xb5406f81fb02aa))))) (q (q (q (q (w 0xdb41df47d984d6 0x112c3528a13157a 0x15cc2b8828109e6 0xf5c24285970b26) (w 0x21bc0d18413082a 0x1cc1378241057e 0x29241f485fd0b12 0x249c52182d50f2e)) (q (w 0x8ec45180df03f6 0x9ac0aa88ad0fb2 0x1cc526889680e7 0x8ec4518a4907d2) (w 0x37c12081fb04d6 0x1ce0aa88ad04de 0x5541378a5f044d 0x8ee06f8073116e))) (q (q (w 0x8ec10b8be710a9 0x23bc45f423b81be 0x1cc45b8a5f10aa 0x88a11dc23b107e) (w 0x55406f826f1242 0x9ae11d8073116e 0x1ee4135833313b1 0x88c03988b702c2)) (q (w 0x55406f826f0476 0x1f66328865c84d7 0x37c137823b0446 0x9ac03988b702aa) (w 0x176c2eb859e80e7 0x556334868681bf 0x1cc2eb85d90c3d 0x15241d186ac8447)))) (q (q (w 0x9ae35782228477 0x15243a2816110a9 0x9ac45d8a5d1112 0x26c445f48ef917e) (w 0x2154413883f0406 0x23bc19c8341067e 0x176c2ec8ac7115a 0x29f2477c22314fa)) (w 0x193c42a88890fea 0x22fc33486630ca2 0x24b613588bb0446 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,1491011),(7,981902380337037398),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(22,515044718053547161499015979150),(26,8154397717272777048200),(57,1925297),(74,7674638256169058181253),(82,936844940499099788),(99,3837386693622704234528),(107,1121523314164293729),(111,15772459172),(115,2251609936497372893390938420232236),(133,84023517582450822507331602),(166,9224227824150620070045),(167,70730462401132714161053846),(170,69827377856572),(175,69826370846779),(176,16711606425),(178,548888),(179,828755250907390102),(180,15369732311),(183,1035950524204638342),(186,1108007568822427798),(198,9076622340864583655447),(219,262463237818372264577114095620),(220,1153060609606516893),(221,1108012515215138985),(222,1153045214430617760),(223,139104932864184),(237,10773132750418941878276),(238,10773348923201055662084),(239,269902968788186869195566759980),(248,810742502202318980),(249,53330475089945),(250,15839584485),(251,1026919682362613892),(252,1026919682631049348),(256,247725470047715335),(260,144296838723706290810476723457673614475268),(261,10846928735012546469894),(262,10847144907794660253702),(263,10847144912193109417990),(266,396332711805067272),(272,819750800968704134),(273,2097387),(274,1035923583082487942),(275,1035927981531652230),(279,69827377455136),(285,572017632325853239),(288,1035925232752582793),(289,1035946123473518759),(301,4686022487208985485344),(305,1806001728584532012),(308,138551150149788),(309,16980582635),(325,140753461969069),(337,30239925592079),(339,140752589652128),(347,74357461319984127709347974),(349,131401304367238),(369,4685936918815998140457),(371,14905230450026009223186),(373,1842030525804879918),(376,102266998014131),(384,855785096552431769),(389,1112492474403037348),(391,123709958095008),(392,9445795929612170174575),(399,1071983720276615343),(400,1040432681274720431),(401,855785096552431766),(405,9076653869361651949718),(424,33539064520742),(441,68725651234845),(450,131404458352762),(451,544983385815326742),(453,9335106447525364908189),(454,141303955308668),(458,1013430876867526816),(460,1121523314164293758),(472,1013411083510292616),(482,80273342496835),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,178125984538628),(503,1468220762757849094),(504,1468229558850871302),(512,999917328668999815),(514,1035945575865442438),(526,184724061036560),(527,995374690807808016),(531,15053020595190753755202),(533,923326993851793540),(535,122060220711065),(536,932334193106534532),(538,1108003719927357575),(539,986377388634980484),(540,463904850170945558),(541,119860593524899),(544,436900846807654432),(546,1837529677708247086),(554,1153060606586691772),(556,127006747459719),(557,122604070322238),(564,314470018906910242585411444806),(566,968383332164452484),(567,127008023118020),(571,8191295734861366821014),(576,626460531658767154985043107976),(600,1751949738842415122),(605,129202884714529),(623,122060220711062),(626,123709488226454),(627,139102315380893),(637,70730204196258027511496836),(644,34088887230489),(666,1013431975909367965),(681,4649011904371877331020),(682,8412508017467434606692),(709,224307217989731),(711,15436906723),(731,7674606730971398152334),(734,130857387475110),(736,8523422683936004055175),(755,1639370194458083372),(756,1639378441399271468),(764,1135037413527748780),(768,1648378493358686254),(769,1648386740299874350),(774,131407076245678),(798,4685941425714160394281),(815,140754200355000),(825,15369633990),(829,138555311210682),(832,1135006621698670716),(833,105011884277854),(837,8523224525001905701000),(844,135254628819094),(860,1751936540138848260),(861,3247018808627530489881),(862,1769950938648330244),(863,108312969494662),(864,1121500773102297238),(865,1751958533056086060),(866,1823994134176776196),(867,3318039),(868,1842008532686258180),(869,114362363814021),(871,3318025),(873,1819512527466668073),(874,74961075454361527884324984),(877,10268688436),(878,14757962747159199006766),(879,3318043),(881,3252517),(883,3186983),(885,3252519),(886,69822209974304),(887,252559716987521837668862312452),(888,3350823),(889,1769972931565568044),(890,14646976032994075500562),(891,1783483730447679532),(892,14757656497436332810258),(893,1819512527466643500),(894,1842030525603495980),(897,1176501089039917271056484411686916),(898,3350833),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(902,1108012517094252719),(903,468430992873914404),(904,118210788319255),(906,118211594346631),(907,3350847),(908,129202415255684),(910,3837377657284981891077),(911,32039854985043497856811012),(912,3318085),(914,3187015),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,1801489334743490578),(921,14610298737421724516418),(922,1837518131762454546),(923,2576128491365168170659189658861612),(924,108864805675144),(925,64987068151839254418554903),(926,2150158271677774314969489413120046),(928,3285329),(929,3318097),(930,69827377741879),(931,3318109),(932,1067410293070250020),(933,80273342496875),(936,756685010740740136),(938,1026900988382969956),(939,109413554995334),(941,1134987379439861884),(942,572008833883758630),(943,80273342496894),(945,963850593599782998),(947,3285357),(952,819735405523927094),(955,1035908187637710950),(956,684627416702812184),(957,1008886589873487968),(958,810728206269186100),(961,1139536614974202029),(962,657604719426961424),(966,70730683699002957085638806),(976,15369658532),(981,1121500773102297223),(982,8449626707038980866180),(992,3006791),(998,6644211748),(1004,17181909175),(1008,572025879535558743),(1010,4685909894469522219040),(1012,1153060607592603709),(1014,396364599655604232),(1015,486445941139087401),(1017,3984965149812410720297),(1018,572024229395619895),(1021,139103322169540),(1023,8301827550826086908040),(1025,4685968442364189663254),(1027,1652879341253935148),(1028,12839492372788973019164),(1030,4686017983609626615833),(1032,38386973837479377350811680),(1037,810740302977540228),(1049,127008693756039),(1059,118209782136927),(1060,138548934582325),(1071,140753326710833),(1073,262463237818372264577114382342),(1075,15369633928),(1077,15369773192),(1080,1117012568181407864),(1081,10268680253),(1083,1116972980930379896),(1085,7268841412844082880644),(1087,1040455772025577641),(1123,3800466176732373336143),(1124,76473782579684608089497653),(1125,69827377741886),(1126,69825297276990),(1127,4612122919274195558432),(1128,1139547610896007344),(1129,1416241616446957777358985134688689933623803908),(1130,130857387319462),(1131,572017629976780822),(1132,1013432525396541492),(1133,423386749323337750),(1134,16980582646),(1135,34088551882774),(1136,69827377725500),(1137,84122774044758),(1138,3557179421),(1139,5570469917),(1140,981885336094474395),(1141,1067452076055625780),(1142,1153060609405583580),(1143,16712032409),(1144,495453140528439366),(1145,12950091770787864870978),(1146,140752589668572),(1147,16711999672),(1148,833250051756556328),(1149,4464548966684452061216),(1150,139103590695108),(1151,7711284011698127298592),(1152,127008023134358),(1153,1108009217821393049),(1154,69826371108947),(1155,9076626847213796114495),(1156,14765670605),(1157,129204830568501),(1158,122060220317831),(1159,69827176415287),(1160,140754199945385),(1161,8412724170455587283040),(1162,10268082204),(1163,3691421732),(1164,1139548159443697773),(1165,96113661366432238636785710),(1166,136905774579798),(1167,92369244815400),(1168,16711614647),(1169,1153060608197492924),(1170,262470492037476332793191841836),(1171,129200737296487),(1172,140754199961781),(1173,1824002384541089808),(1174,16712032440),(1175,7010591510957722353799),(1176,1035953266741813289),(1177,963817603284262944),(1178,13758939272),(1179,1053947328648847525),(1180,135254360342663),(1181,571988448998597585581366231172),(1182,1071983718196240553),(1183,7010591510958125162646),(1184,101166412488840),(1185,53330340872217),(1186,15369691343),(1187,69825498669118),(1188,950360688727212182),(1189,9335052421375286984858),(1190,8264974595073636040744),(1191,29140279623709),(1192,131407076188334),(1193,1153052360450875589),(1194,15839568098),(1195,1153060606787821737),(1196,4685896381471549538326),(1197,7932928714643804045462),(1198,968375087236669593),(1199,4464548966684451979286),(1200,563017030140600349),(1201,4026982453),(1202,963870381587267637),(1203,136905707823257),(1204,563017030140657693),(1205,55529364168745),(1206,135254830145686),(1207,130857387704535),(1208,13154000905),(1209,680091928083710022),(1210,138555311251631),(1211,69822679760934),(1212,1121498015665127448),(1213,32988100558865),(1214,13540387581146570522690),(1215,15369781412),(1216,68725651243059),(1217,13758922888),(1218,1679496),(1219,34088551882790),(1220,274854729019115366590001463342),(1221,2576140874392781259207890914787391),(1222,69825297047574),(1223,855784545857093785),(1225,136905707921561),(1227,9335106447525834768546),(1228,4990022473769221393641325496246414),(1229,68727664812061),(1230,32989040255012),(1231,262470492148165809933000392708),(1232,4685909892270431813702),(1233,139102919516317),(1234,1139536614974398660),(1235,1139536614974398628),(1236,8191174119527472611470),(1237,137997232881726),(1238,3837377660034230853670),(1239,92369245487144),(1240,69822679785510),(1241,5132058759699407531524040141357188),(1242,77380550686334786272362700),(1243,833265998501306502),(1244,68723033899040),(1245,38386973837479376612417561),(1246,17181909223),(1247,941305654609117216),(1248,1787965337157812228),(1249,38387896255756103330676780),(1250,83019033739289),(1251,563017029805252677),(1252,846777897297813668),(1253,4746655843864697994391114873102486),(1255,8634116660276118233255),(1256,9150553446643296927864),(1257,127008022667411),(1258,4612172464368527114300),(1259,9224371956933029675165),(1261,1121499673590669476),(1262,1139536614974136484),(1263,69825297104947),(1264,4989965520064675247398296608243799),(1265,1819515279198765102),(1266,127008694296791),(1267,16980582631),(1268,3247018808627060588569),(1269,125909249327237),(1270,396364600662450198),(1271,136905707937973),(1272,68725651243061),(1273,12012978229),(1274,572025878662783005),(1275,8389058613),(1276,9076653869361651695667),(1277,68722698199065),(1278,963862685744357416),(1279,1126035161940942995),(1280,17282012711237326575327518455906025508),(1281,140753461944496),(1282,7674638264415596716168),(1283,1121523316177813670),(1284,9076811512392852299974),(1285,135254360244371),(1286,118210789040275),(1287,15503966423),(1288,9076694401758298259591),(1289,314470321470415540720478142508),(1290,1153051262415405230),(1291,6752237998240103989380),(1292,569516195697485668369336287366),(1294,423386198426673174),(1295,1153045214430601376),(1296,1153060607928934560),(1297,1153060609605869629),(1298,1153045214564835488),(1299,1153045214095073440),(1300,9076838540034976899143),(1301,828750302635278469),(1302,16711950520),(1303,8781474434586324025489),(1304,136904097587350),(1305,1153060609606852796),(1306,1108012517093875847),(1307,1013430327111630998),(1308,127008761372838),(1309,936845490254913671),(1310,1135011021691650204),(1311,9076626847213997645974),(1312,5132071146352543551689834926194838),(1313,495453140528439334),(1314,8523251547150365401238),(1315,8301827554674377588872),(1316,544992186539229222),(1317,1071978770998018193),(1318,15101116552),(1319,544996034964398118),(1320,69827377872958),(1321,127008693616775),(1322,1135007172124975158),(1323,1135033560404377661),(1324,77380587570812985120686244),(1325,17181909207),(1326,16711868600),(1327,16711606441),(1328,98966516506685),(1329,1153045214564942031),(1330,6752319063033396625460),(1331,396364599655661593),(1332,846777897163571333),(1333,743151119899574340),(1334,633901773084911518939671339176),(1335,14647012062339038109700),(1336,495452590638030889),(1337,572024229395554366),(1338,131400163344478),(1339,127008023117960),(1340,34088551653395),(1341,4685909893919765954589),(1342,141303956201568),(1343,1153060607593251003),(1344,307041168527758110209454997532),(1345,136354073288824),(1346,1153060608197230779),(1347,396347005926055955),(1348,544992186538844167),(1349,4685941425713019543593),(1350,69822679760918),(1351,1153051260871901359),(1352,16980263117),(1353,1117015317564457080),(1354,1139547059596484728),(1355,69822679752751),(1356,119860593524862),(1357,69825297104955),(1358,7932924193449842868350),(1359,14899929223),(1360,8634058124478226407589),(1361,16912310332),(1362,8389484636),(1363,11953832471271372431369),(1364,544988883373465608),(1365,549493036112371767),(1366,118211393142934),(1367,8389361723),(1368,1130538762374013126),(1369,1117010915222388856),(1370,69827176046639),(1371,69825296998447),(1372,122408425186410819356295234),(1373,2029367050631890780169),(1374,37480722203628425615786028),(1375,119688342092277903713206338),(1376,37480722203628425615786033),(1377,8449559153044570308740),(1378,32039854998555396720312336),(1379,1121527164602957921),(1380,135255434059942),(1381,127008492937426),(1382,1026940575633997924),(1383,68725651120160),(1384,122060220588182),(1385,15101255815),(1386,995348850271780896),(1387,69827377766429),(1388,396339309344661521),(1389,14899929271),(1390,131400163115070),(1391,262462330902642123870004674578),(1392,396339309344661509),(1393,12147736604),(1395,3579082729849050365969),(1396,4612122919274195189789),(1397,436900847076179993),(1398,103366442524835),(1399,127008492937366),(1400,74357461301979076122427542),(1401,468430992672219143),(1402,468430992873758767),(1403,486445941273698340),(1404,31435871780665638412476448),(1405,224305472905220),(1406,178126320082948),(1407,486445941273698372),(1408,468429892825489444),(1409,9076766462650871070886),(1410,12147802140),(1411,68723033915428),(1412,8523595835),(1413,68723637747741),(1414,37480722140567033904218156),(1415,8523702366),(1416,3468384250457051414553),(1417,12684083232),(1418,122060220457095),(1419,1108003719927685318),(1420,135254360342735),(1421,6789226074625289691271),(1422,8523188488507969568903),(1423,114362498031751),(1424,69822679744544),(1425,114362498031749),(1427,13288743048),(1428,13288743047),(1429,13960265861),(1431,69827377872990),(1432,52292129844532700460974216),(1433,140754468610253),(1434,1468220762757849127),(1435,118210789040263),(1436,792726454291169289),(1437,56628540227631),(1438,468430992672694351),(1439,32988368994321),(1440,10773389459995748507652),(1441,68727664902197),(1442,138555311210687),(1443,140752589545632),(1444,1035945575395221638),(1445,1139548160517742812),(1446,1153060609606852828),(1447,139104932528311),(1448,7785255666367503343748),(1449,828750302635163783),(1450,101165338599559),(1451,125909249466541),(1452,136901479964825),(1453,129757876101284),(1454,129757876101316),(1455,824251100920053800),(1456,135254360244374),(1457,815243900524462120),(1458,99517077700648),(1459,609136019573626447386241253544),(1460,1121527164602982497),(1461,14765711556),(1462,15369732306),(1463,1153060608667295932),(1464,140753327890608),(1465,15053034108739421585474),(1466,4612122917624928198688),(1467,140752589668512),(1468,127007553347720),(1469,9224480049372071608498),(1470,14765670533),(1471,15101100168),(1472,3579082729849251667993),(1473,436897544312922134),(1474,53332219731990),(1475,68723168157725),(1476,139104932520089),(1477,69827377520690),(1478,125909182128261),(1479,7932955736241568268438),(1480,139103322226908),(1481,1013430876397756576),(1482,9335065933273747423377),(1483,75264266387692935362035880),(1484,69822679785494),(1485,7563957791726800871560),(1486,1108016365720846543),(1487,544991084745760809),(1488,572010484896292931),(1489,8523224525002509721750),(1490,441397847553171511),(1491,53330475188253),(1492,1013431976714690720),(1493,16980435173),(1494,69823015346224),(1495,69827377725469),(1496,544994935452770340),(1497,3837386693623106936873),(1498,1040449725517054102),(1499,34087612129297),(1500,53329871110173),(1501,1648386740299874343),(1502,1013430876397371487),(1503,127008023019656),(1504,1139548160517439645),(1505,15503909014),(1506,468429893160902701),(1507,68723033915421),(1508,8523224517304988532871),(1509,15504023716),(1510,3691421725),(1511,1108003719927685270),(1512,48384350642198),(1513,463926291520102436),(1514,140754468823260),(1515,34088417493021),(1516,9076820502547864535190),(1517,14462468055461750177808),(1518,34087612186641),(1519,127008023093384),(1520,572013781216305193),(1521,75264266387694584629477544),(1522,136904298660023),(1524,1108007568553951367),(1525,68723637919776),(1526,3468384250457051414550),(1527,8523251547150365376678),(1528,136904097587335),(1529,16980582615),(1530,139104932913336),(1531,16712122593),(1532,16711950551),(1533,139103590695076),(1535,53330475130909),(1536,13893140616),(1537,8707894651363075236021),(1538,1053966022494265479),(1539,572025878663061559),(1540,114362364010649),(1541,1076486769141743812),(1542,14430101639),(1543,16980304077),(1544,139103322128580),(1545,4685909892270431797280),(1546,2576128490155799620174094440783916),(1547,8707894651362471149736),(1548,727940178971584252433408524294),(1549,140754199961769),(1550,981897982155882520),(1551,981889732597473426),(1552,3468384250457521315862),(1553,4464548966684787662880),(1554,15101214925),(1555,1468229559052197894),(1556,4685909892270431592470),(1557,8486529173794392449040),(1558,9076766473646994022553),(1559,121504558719036),(1560,9076766459352336187558),(1561,9150242661430939549736),(1562,55529028624425),(1563,178128199131145),(1564,55528894382085),(1565,3837386660635610390535),(1566,1153060606787821713),(1567,463901001544704022),(1568,9224480048822248685746),(1569,55528894382121),(1570,1153045214430232721),(1571,140754199945369),(1572,396364600662237203),(1573,48380457984008),(1574,1153060607593193645),(1575,3468384250458863247379),(1576,6789226070776663449735),(1577,968358042658701438),(1578,36573806496007914122453017),(1579,4464548966684452077590),(1580,110016824845891428028088388),(1581,110016824845891427021455428),(1582,981897982155816976),(1584,32988368936977),(1585,122060220211335),(1586,69826371084375),(1587,30830486412040401280090116),(1588,2576128491667288936085707345477676),(1589,126454105686044),(1590,139104932520105),(1591,13288669317),(1592,8486529194685113376822),(1593,12876304794493026664514),(1594,2515281262251981717995589676318748),(1595,963860487056687190),(1596,262463237744553761983627837444),(1597,8412679160296561352741),(1598,901257829137551587253078556713),(1599,130855843766437),(1600,262460819745340580137078677510),(1601,136905774579814),(1602,1008926177124515936),(1603,140754468847821),(1604,262470492037476332790507159556),(1605,14905446626106859135008),(1606,563003286044213277),(1607,4686017983609291030598),(1608,4058752127205888016406),(1609,1153060608667254963),(1610,262472305979671133941301526556),(1611,103915929854108),(1612,846777347407683748),(1613,119687567288493311217205314),(1614,1648378493358686257),(1615,391847256133115929),(1616,15772311638),(1618,1925349),(1619,572025878663061566),(1620,1463728156904374316),(1622,262474119257666047147430658054),(1623,74356870835014338048475289),(1624,463904850171043881),(1625,68916815426303677304217637),(1626,828750302635253896),(1628,3837386668332997222408),(1630,4685972946511357853718),(1631,129207046168757),(1632,15771099191),(1633,130857387212871),(1634,69827377856604),(1635,15771082805),(1636,26599578080272880341557270),(1637,616566079173800146065191190732),(1638,129207985668264),(1639,3468384250458863493139),(1645,1013431975908999325),(1646,896324638614970502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725057,get4 s2725057 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725057 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215441387f50009 0x23bc3dc8333067a 0x9ac45d8669125a 0x13ac6094991917e) (w 0x22fc47787b90342 0x17640398621090a 0x9cc17848ef8bae 0xbc62878a1284e7)) (q (w 0x209c4cac1d105ed 0x192c16c8273066e 0xde447788890966 0x17742c88991107e) (w 0x176c45d892d0cb6 0x3282139c22304d6 0xbfc42a864b0fea 0x24b432d85dd0666))) (q (q (w 0x9ac45d86690446 0x228c06f85db117e 0x267442a42ff84e6 0x20fc6668379066e) (w 0x228c06f81c905fe 0x24b413588bb04e6 0xbf206fc22314fa 0x15242b642238392)) (q (w 0x9ce1cd830084d7 0x164a17fca6f0ded 0x1a9a180c5971682 0xe522eec54b0bfa) (w 0x1b0c3b0465b8a62 0x73416282388feb 0x188425186b691df 0x19f403985d70bb2)))) (q (q (q (w 0xfb4524492d81be 0x24b430f4205840a 0x24b603985d70bb2 0x264606f8aa9116d) (w 0x3ec07c8ad110a9 0x173455f89c1026e 0x37c45b84ef10de 0x27362a488890a82)) (q (w 0x112c6528aff1145 0x1a403289cd088e 0x22244b788ad1322 0x15cc2b887970a92) (w 0x17643108485094e 0x13bc03985db0bae 0x68445f80df116e 0x228e45d86b3112e))) (q (q (w 0x176c4b789271159 0x22242ec80df116e 0x188424285710a92 0x225c0d084ef1146) (w 0x175c2ec86b3117e 0x22ec06f88b700e6 0x175c2ec892d0c3e 0x57a2edc7b900e6)) (q (w 0xa9437e461f873e 0x4f403586c48f73 0x3f408086c89147 0x249e2978bd4915b) (w 0x22fa496c1a117d5 0x10c664496f8a92 0x1ba24c8c103008a 0xe6c1de49cd8de6))))) (q (q (q (q (w 0x27364e6820c93b3 0x286e1d2839f0df5 0x249a53ec1970779 0x176a45dc8bb0d66) (w 0x22ec44b492781de 0x1c6406e85da9177 0xbf40e588628e33 0xeec1d2886f0b9a)) (q (w 0x2ad44314ad1807e 0x1c6401f8ad1058a 0x19a42e6c86f0b9a 0x209c493883f06f2) (w 0x176c07685db066a 0x209c51585cc90c7 0x45c43181ad0cd2 0x249c41f83790bb6))) (q (q (w 0x1c622e6c8971176 0x17340a38a2b00ee 0x176c08b81ad10c6 0xde448588971176) (w 0x1736493883f1176 0x22fa38cc1fb0631 0x68c3cb45cd8b9a 0x22dc24284a711f6)) (q (w 0x176431085cd01be 0x16c2039c0730bae 0x25bc03940df8c52 0x249c41f40738b9a) (w 0x176628a8ae68baf 0x16c23cbc1071381 0x2222413c2a10552 0x90a431c073197e)))) (q (q (q (w 0x27cc193832d066a 0x47c137839b1786 0x1cc44486570bb6 0xef2039c863107e) (w 0x176c2e6826f8976 0x8ac17b407380e6 0x9ba25dc3bb130e 0x176c03988551982)) (q (w 0x331c2eb40738b9a 0x1214207407380e6 0x17360d18bdc84df 0x4e22ebc0590309) (w 0x8da2edc0670202 0x20fe1f880450096 0x18d242ac37b1435 0x13dc31a46f98df2))) (q (q (w 0x21be2338b2e90c7 0x1012444c54f09a2 0x1044060847d0146 0x22de0d78584912f) (w 0x20fe26a8465107d 0x83a45dc5e30d0d 0x22fe11a82390536 0x1a1a485c04b0469)) (q (w 0x16b418c49278cda 0x26b2515c8d712df 0xddc17e4ad18b5a 0xb9a573c1d115cb) (w 0x75417e42e78d8a 0xdf445d4b2586ea 0x2cb6251840c9177 0x249a56ecadd0b79)))))) (q (q (q (q (q (w 0x1cc5204b4186da 0x2f5610f85be9483 0x18dc3338683064d 0x17542e986348d07) (w 0x72c1ba82fc8ba7 0xbf414185e897cf 0x234a5fec1d10fde 0x72e0e882db0396)) (q (w 0x1aaa469c0a300c1 0x1692609c671069e 0x88c52c4c5f8bd6 0x32862f5892306ce) (w 0x8d2485c0451215 0x242c26a80470082 0x1d964e08764846b 0x20da01bc0371035))) (q (q (w 0x24c0ae481b8d66 0x242e31f859c8127 0x7c2651c6b31099 0x1cc13a4ca58bee) (w 0x1e36039878c84eb 0xe2a4e5c0731395 0x1cc0a7438b80e6 0x26d603989b4829f)) (q (w 0x265a49bc073126d 0x1cc00b499780e6 0x76039801c802f 0x13ea010c0730041) (w 0x1cc5cb44fb80e6 0x2f8e0398be2972f 0x2a82602c0731809 0x1cc4e74aa180e6)))) (q (q (q (w 0x273e3368aaa80e7 0xc8a555c0170ef9 0xe8437d4cab824e 0x5c0108770996f) (w 0x28be3038a2e9977 0x1d6a65fc21d059e 0x301400b8cc18042 0x1dda663c499091a)) (q (w 0x332600b8021003a 0x2aaa666c08b16fd 0x167a555c021003a 0x334e0f28cd18bde) (w 0x33560f285ef0b49 0x335e00b80210ea1 0x1a3266ccaf31831 0x18b417b4cdf86f2))) (q (q (w 0x5c00e8cc099c3 0xda41ba86fa9983 0x33961bf87c499c7 0x1e02673cce10d11) (w 0x6b43e84ce9833a 0x6ac3c04ceb834a 0xdd44924ced834a 0x33c6032813a99df)) (q (w 0x9d2497c11b125d 0x3262679c2cd05a2 0xeb413a4cf583d2 0x18c1374cf7875e) (w 0x8a137c13d0ae2 0x33e600b8021003a 0xbda67dc4a30c49 0x2e8a67ec37503aa))))) (q (q (q (q (w 0x7466b4cff85de 0x32ee00e8cba99af 0x21fa680c2e91745 0x1d22681cba30c8e) (w 0x33c3be47498392 0x341e10b8caa9a0b 0x342609081270ef5 0x263a685c1210ef1)) (q (w 0x78467b4d0d99ee 0xeea687c9971932 0x1602688c6a9193a 0xeea689c6b30926) (w 0x17ac4854d15956a 0x24ec6814d17969a 0x340e1d689369277 0x3466093812110ed))) (q (q (w 0x306a68dc1210045 0x7944ee4d1d8d6a 0x277630385ba83cb 0x21c268fc6b31889) (w 0x1acc5a64d218abe 0x349608787709a47 0x1e42693c0770ebd 0x1abc3324d29832e)) (q (w 0x2f2603d8bc89a57 0x16922ebc05d0bad 0x2fea696c5ed07ba 0x1cc4ee4d2f8b1a) (w 0x14cc555407384ea 0xe9468a4d318a46 0x105c23884049a2b 0x17ec2de4d338826)))) (q (q (q (w 0x7ac1f185a49a6b 0x34e631c85a09a6f 0x1d7a692c1151a49 0x122a087c115021e) (w 0x28441e841158346 0x89e15682268917 0xc5a508c25904aa 0x1fd42f34d3b83f6)) (q (w 0x34f61d7832c8feb 0x199269fc3411459 0x7544924d418682 0xfb41f58c889a87) (w 0x34d61f48d349913 0xbe417d837503b9 0x351e3628a1a9a8b 0x32da6a4c2c30781))) (q (q (w 0x1a409e4cb7873a 0xbb44ee82749a97 0x195467b832d0c8e 0x353e01482fc9a9b) (w 0x1a6a6a8c5491185 0x7045fd4d538716 0x29d653a8ac69aab 0x30720e5c1cf0395)) (q (w 0x1652305c2750c16 0x35662c48d5783a2 0xbf26adc19f15b1 0x156465d4d5d86ce) (w 0xbf43f487ee9abf 0x358630285bc8fd3 0x20da6b1c28f017d 0x18143124d65945a))))))) (q (q (q (q (q (q (w 0x167465285a09acf 0xf8c0f785a0994b 0x207c2e5889087c7 0x172c5fd87fc9ad3) (w 0x2fee0e081c70fc6 0x20524a0c08b1281 0x34ba6b5c8390b96 0x17ac4274d2f83d2)) (q (w 0x35be03682149adb 0x35826b8c22917f5 0xf744d24d6187ea 0x359e2478d66934b) (w 0x18826b9c48f0c39 0x181454c4d75859a 0x35e62f982749aef 0x18fc33b870d0d3e))) (q (q (w 0xb3c5024d7b8d36 0x5460a8850a940b 0x9d25cec6051739 0x123c555414d829a) (w 0x2bde2e38af69afb 0x167a6bfc3a30779 0x18e45198c17051a 0x360635785eb0c6e)) (q (w 0x1a726c1c1930fa1 0x34d2295c6750a56 0xe7c5094d8583f6 0x19826c3c6ab0d4e) (w 0x29d2330c6510672 0x15ea53ac63f0cce 0x1e326c4c48d0abe 0x67409e4d8b99ee)))) (q (q (q (w 0x338a6c7c06d1b1b 0x33dc0a64d918d8a 0x286a0a6c69d0bee 0x246c17b45f78e5e) (w 0x364e0e582f69237 0x23626cac0670275 0x1b126cbc57f1442 0x34c46cb4d9981fa)) (q (w 0xb744924d97968e 0x36761ad83929b37 0x34f632a821d1a79 0x24ba120c2ad0481) (w 0xcbc680492f866a 0x349608b8d249a03 0x2eca628c33518a1 0xcd458d4bb38b8e))) (q (q (w 0x196e0d4865a9637 0x2dda6aac1c71aa9 0x19543864d9f8d6a 0x2c3613e8b0c8e1b) (w 0x32e23f6c4ed0fd9 0x194c5784cb98b92 0x319e1e48c6695e3 0x32b24ddc4eb1375)) (q (w 0xf246444cad8792 0x31f62e38c7c9913 0x1a0a240c2d30901 0x171c6ac46838c86) (w 0x270e58789c29ab3 0x532240c4970901 0x1ac44de414d8716 0x368e1c686649b43))))) (q (q (q (q (w 0x357e6c48d5f0af5 0x300e2f58c031465 0x36962ac85230af5 0x265a5a3c1ad168d) (w 0x19dc6bc4da78386 0x35e61c5869b0d3e 0x18fc33b81e504e9 0x34940a34da9829a)) (q (w 0xcdc3d44dab834a 0x302c30e4dad8682 0x18dc321832c9b5f 0x34862ac8d209b63) (w 0xb5a485c90b0d39 0x359c14582d79496 0x1e420a4db387ea 0x1f063e086009b6b))) (q (q (w 0x1e7a6dbc193026d 0x10426dcc19b0342 0x29c26ddc13b00c6 0x6a42c04dbd8bf6) (w 0x37062c488ae9b7f 0x370e0d48d210b01 0x24c441085c51045 0x207c2e488929263)) (q (w 0x20b42e488b29b8b 0x1d746c286ac9b8f 0x2b326e4c5491342 0x12345c94dcb9b4a) (w 0x205c2e5884e9727 0x37261d18dc89b9b 0x373e31c8647064d 0x16345ad828d182d)))) (q (q (q (w 0x374e1fe83d09ba3 0x375645485c51165 0x375e41c85c51075 0x1ab2489c9131125) (w 0x191c2fd832d0736 0xfa407c85bf0b7a 0x152432a89a109a6 0xcd443d893a9bb3)) (q (w 0x24ee2d484d090f7 0x1ed26edc1270ebd 0x9d26eec7b30b8a 0x200253fc99714fe) (w 0xf526efc7fd0b8a 0x378600e8021002e 0x319a6f1c63f0d35 0xe3432e4de58a9e))) (q (q (w 0x14f46bd4de79186 0x23743ed4de98caa 0x37b646e88989bd7 0x21044148ae71149) (w 0x20a462188a49bdf 0x8746ec4df19082 0x19546f38de90716 0x19746f74de78cfa)) (q (w 0xe2c34e4de99bd6 0x16fc303860f0c7e 0x21dc10f83fd0b7a 0x195429e80e101e2) (w 0x35746bd4def8d5e 0x22942978df383a2 0x37d66d088411052 0x37a26fbc8dd1015)))))) (q (q (q (q (q (w 0x379e32a8df71bce 0x379c319865d1be1 0x37d46f64de78caa 0x379e32a8df71bce) (w 0x379c32a8df71bdd 0x37a45728dea9bd3 0x2104452882903a2 0x379e32a8de70d5e)) (q (w 0x262a6f4c3691619 0x262e46686a704b6 0x35e26f5c6b30cb9 0x1e443e8853d197e) (w 0x1fa60e887e8997f 0x379c42b834317e9 0x379e16f82fa97eb 0x37b6316825b1385))) (q (q (w 0x4da6f7c0fd026d 0x7640db4df18202 0x13426facb2505fa 0x1cac3978c2709ea) (w 0x13d408084d2984f 0xef26fcc72f184e 0x37ac4484dfb9436 0x4843be4dfd914a)) (q (w 0x10c1074dff824e 0x19546f98dfc841f 0x226429786b31016 0x2fd427589e710ae) (w 0x20a46d0881e9be7 0x21046d088369bfb 0x2fd42758dfd1be6 0x2fd44f387ba97eb)))) (q (q (q (w 0x25fc01c8ca497eb 0x15f26f9c58d07be 0x2eac5fa4495892a 0x149c29c8cd697eb) (w 0x380603a88d29bfb 0x380e10f83fd024e 0x27aa702c6070c49 0x204c6c54e078072)) (q (w 0x149c29c8d770516 0x14344068573090a 0x8c417e4e0989d2 0x17c421d4e0b8786) (w 0x378c32a8d7b173a 0x383634d86750d3e 0x3832707c5490d05 0x3e47048e0b06ce))) (q (q (w 0x3826274813d026e 0x3e42538c3d1b15 0x1f9c6ad81370f12 0x216a704ce0909d2) (w 0x1b4c67183c1074a 0x382c07e86c506d2 0x176c09e813700d6 0x3824003882f10a6)) (q (w 0x20344164e0989d2 0x1a6c14a86969c23 0x3844286882d1c1e 0x205c09b80f91b16) (w 0x19641a58e090fc6 0x1f0a704cbf509d2 0x6847044e118a7a 0x384e40687de9c13))))) (q (q (q (q (w 0x150419388e9030d 0x61e09b856f01f2 0x5c5508ca503ed 0x2cc05a80a7052e) (w 0x61c6e781b51332 0x4dc07c86550ace 0x2112059c56f0a82 0x1e3205ac39b17ae)) (q (w 0x152470980b50166 0x15bc29c853d0a4e 0xd2c28686950d26 0x13a432c813701f2) (w 0x1df43f78754830f 0x190c2f98bc08fdf 0x19543c683270722 0x1b4a474c6590696))) (q (q (w 0xef40f986c506d2 0x383c42288bd10fa 0x17cc34e49998736 0xca270acd8b0716) (w 0x37ea70bc1c50386 0x20f441888450d8a 0x17cc34e836705f2 0x195419382d90c86)) (q (w 0x2c4c34e4e1984ee 0x38641cd89990be6 0x176c70481871b16 0x385c07e813d00d6) (w 0xd2c274813701f2 0x61e32a8bf50cb2 0x20343e280b50165 0x1a4c29c853d0a4e)))) (q (q (q (w 0x3e46c5850d0d2a 0x19641a584e9026e 0x383c70a40b38fc6 0x1f8c6c58265105a) (w 0xbe41cd89f8816b 0x2d43e28377077a 0x205409b80f90166 0x3824274834b030e)) (q (w 0x2ce32a8bf50cb2 0x117c12d862b191d 0x213a0c3c571016b 0x37cc1508dcd135a) (w 0xda467186d30782 0x20bc42988171c16 0x1ac07e86958d8a 0x205c2ed813d026e))) (q (q (w 0x2fd427480b3000e 0x87c1fe8e008167 0x27e616c832c9333 0x1eca059c1a10165) (w 0xa3417e8b5b03a2 0xa362f9869d06ce 0x1ab416084630e6d 0x1e341cd83c1128e)) (q (w 0x23ec220850d051a 0x1efc2a48e0f1846 0x2f9c3db816509d2 0x6e60dc879e851b) (w 0x1de2146c28d0f49 0x1dfc07080f11332 0xa340cd81a30f3e 0x233423380e6851b)))))))) (q (q (q (q (q (q (q (w 0x134c4af8803095a 0x13a42a48b090882 0x39e3db81650f7e 0x4843cf80f10ef1) (w 0x3e4073819b024e 0x1e9c1a58be7051a 0x2cc3d486590f4a 0x129445b40b397ea)) (q (w 0x39e44e879d0a5e 0x14f43e883771c15 0x17cc4e5428d8a5e 0x1e3632086430652) (w 0x19546f1869b0d3e 0xd2c1468e0b06ce 0x13b432c813d01f2 0x22de2f98b6e851b))) (q (q (w 0xa541de8c93120d 0x362c29788b706ce 0x3e470b828d103e 0xa3632c86550696) (w 0xf0245bc6b31139 0x1b141b48a1b0da6 0x22544308be71c16 0x3f403588b70d66)) (q (w 0xa34276813d0202 0x241c359881e920f 0xa365fa80b3051a 0x1e240d7881b1b2d) (w 0x205441b813d00da 0x2fd427680b3051a 0x205c0358694851b 0x10407e828d000e)))) (q (q (q (w 0x2fd4276813d026e 0x195470b8cbe851b 0x378c3c6869a8d2b 0x1e36297865516de) (w 0x174416087cb036d 0x87435483bb0716 0x73c19383290736 0xbe417e82d90c5a)) (q (w 0x39c34a878d06ce 0x385c5f3819d0326 0x1a5632c834b0caa 0x1dec05c863f1469) (w 0x3c40bf8e1505a6 0x2641c8826502e2 0x362c29e88e901c2 0xd2c70b87910fa2))) (q (q (w 0x64c35986550cb2 0x1a540c7819d0133 0xa3427685db0166 0x1df23c6cbf501f2) (w 0x1f1c07080f11332 0x1e340ce81930f12 0x34223c6c28d01f2 0x241e3e888e981e2)) (q (w 0x546b88df30fdd 0x19dc19085f304ea 0x2dbc34d85df0c86 0x379426a43218a5e) (w 0xbe431982df11b6 0x484073832106ce 0x64c48385a7024e 0xa341a580b30d2a))))) (q (q (q (q (w 0x4e4035806d0bb6 0x2fd427686590f1a 0x1b40c780988643 0xbec04d8cb28133) (w 0x15640be88db02e2 0x2e4c252857d0a82 0x5c4078878482e3 0x5c6036852f1be6)) (q (w 0x236c26a846518cd 0x1f4a0bec63305be 0x4840b846959be6 0x7441b38695024e) (w 0x241c0be82fb05f2 0x2cc19081930132 0x1ac2ed828d031e 0x13b42d3878d0272))) (q (q (w 0x12ac548409997ea 0x15f42a088d909a6 0x20dc3c4852f094a 0x1e3409c806d0132) (w 0x63c5fa84ed0166 0x26643a84099851a 0x2d7a09cc0e101e2 0x1e1c3e2813901e2)) (q (w 0xa3404c819d0326 0x328c2978c448133 0x264426819d0f16 0x266059828d031e) (w 0x4e62af80a70315 0xbf40e88df30f65 0x5f62978e0c82e3 0x2643d281710f4d)))) (q (q (q (w 0xd9c359817c82e3 0x2cc3d887a902e2 0xe6c4fc40998132 0x5c66a8856e8167) (w 0x2cc1de417d9836 0x195452f88c905f2 0x5f434786930432 0x68428684eb01f2)) (q (w 0x2ce27581a1026e 0x1b140ec85eb1149 0x17cc13a829919c6 0xbb434e82fb05f2) (w 0x19541968db105b2 0x5f64058875116a 0x15242f989ab0d39 0x5f41cd8cf71186))) (q (q (w 0x86407c80fd0202 0x98c36e417d9016 0x6840be8136851b 0x13ac04c80b314be) (w 0x149c29c88708167 0xc864ec832c82fb 0x1a3e17c82d9138a 0x1a3a157c2af04e9)) (q (w 0x68427582190caa 0x2ce04c80b306ce 0x2640598c6d1131 0x2cc63688408167) (w 0x279c42b40b38132 0x1ac460d40b38166 0x353425189568d1f 0x2a4443846958432)))))) (q (q (q (q (q (w 0xe4a36ec6410cea 0xbb443f8a91029e 0x33dc19686470c92 0x1b7434d8697052a) (w 0x202c10c86551b12 0x23d20a7c52f0d1e 0x53c0bbc2a702ee 0x2df46e9414f8a5e)) (q (w 0x191c32482ef10fe 0x132e2658134852b 0x215a0a7c6b3029d 0x264059814f1b42) (w 0x96c1d28cee8167 0x18ac25688cd05f2 0x376458484410c66 0x14e467c414f8a92))) (q (q (w 0x1a5e29e868f8a4e 0x1f4236ece0d1ac2 0x1e36286853d1c26 0x1fbe10c83770db9) (w 0x35ec0d0854915a9 0x13b43f38837108a 0x6341de48c98caa 0x1b740c6c1931b6e)) (q (w 0x23243f782f905b2 0x1fbe10c865509da 0xf0c09e82bf1671 0x6743fc8cbe9193) (w 0x7240c688c90342 0x195417c82fd05b2 0x27146a649078432 0x152447d848512ae)))) (q (q (q (w 0x1f9c41b88450342 0xd9c10c84ed120e 0xff443f47ef8fde 0x1a740f1863f0ebe) (w 0x38416885f304a6 0x86440987df1a9a 0x37641e5814e920f 0x241a0a7c549161e)) (q (w 0x4dc07c83770f1a 0x6840a7813d00c6 0x23220a7c4ed0432 0x6840a789078446) (w 0x16ea0a7c4ed0432 0x18fc3338db1070a 0x19546a685f30d3a 0x8643c687d111d2))) (q (q (w 0x6321c2c14f0ff2 0x22da0c6c37713e6 0x8640c6814f070a 0x28ba0a7c4ed0caa) (w 0x1f443c8838b05aa 0x23240d0819d0ff2 0x53c1b382fd0392 0x86432a84ed031a)) (q (w 0x18ac256898a829f 0x6842a484411bb2 0x20f44188837108a 0x86427685a7029e) (w 0x16340f589ea829f 0x2cc0a787ee83d7 0x23544f0414f8132 0x1a9c1cd85fb0b7a))))) (q (q (q (q (w 0x15246ec862b119a 0x86436e43858caa 0x63448383670d66 0x63627686550432) (w 0x31a236ec52f054d 0xf4443f47ef8892 0x1acc36e48c987aa 0x634474c18f0dbb)) (q (w 0x1acc3f38694831b 0x63429786b302ee 0x53e0a780990166 0x37d20c6cce31be9) (w 0x1bea34ac3a5076a 0x13f2483c36b06f6 0x13f62a684ad0cde 0x2d2a4afc02b0b2d))) (q (q (w 0x262e2f88a910c82 0x14bc35984a31abe 0x1bc16181f29357 0x1b14366818d1436) (w 0x30e2161cb250d7a 0x68459282c31bda 0xb0c5d5884e8587 0x214c00385a70a92)) (q (w 0x4dc08080fd027a 0x213442d84ed0342 0x53c41782291356 0xcb2059c0990166) (w 0xa541de839b02ee 0x1e8c3598d7b06ce 0x14bc3d482190caa 0x53e04c80b311d2)))) (q (q (q (w 0xbe214ac2190709 0xa543df42c385ba 0x53c3d884e90f52 0x2fba0a7c0b30132) (w 0x17ec1cd85c30c8e 0x135c40188cd07d2 0x1eea2e1c65509a6 0x2cc3d4814f18da)) (q (w 0x40c5cc40998132 0x17ec66186ba8167 0x1c64276810311ae 0x9520a7c3a30206) (w 0xc5c3f681fb00c6 0x40c16d89170392 0xc341a3814f108a 0x1bca366c0990cb2))) (q (q (w 0x1bbc37484af0ba6 0x264413f834f041a 0x1fb44b182a10052 0xb6c48b8c9f062e) (w 0x13b4081830d000e 0x2fb46c2880284ff 0x3843be43179376 0x245c55d827e8ba7)) (q (w 0x2632377c10305b6 0x211438cc4a5177a 0x63c5c288370a5e 0x1e2408184ed026e) (w 0x1fb4377881500da 0x1b3604c85a70d9a 0x2272377cda11185 0x942474c103170a))))))) (q (q (q (q (q (q (w 0x264615f83b30446 0xdd417e82790785 0x272e05980989357 0x1b344e586ef11d1) (w 0x40c18b49e18132 0x272c37743178a92 0x278427586cd1132 0x13ac5c246ef93ce)) (q (w 0x19346f588371397 0x26408186ef1082 0x2f243d246cd8d9a 0x41407881cb0ef2) (w 0x1efc0708b99020e 0x7243db830d000e 0x1bbe1bb879f06d2 0x27862a488cd1b91))) (q (q (w 0x27ce3df89eb8746 0x258a4fccbcb0f65 0xc341a389170dde 0x26636687a70132) (w 0x6e61b383770371 0x26435789bd0131 0x1b3629e8d528133 0x2db2377c52f11e9)) (q (w 0x841e74a2f8c82 0xf9c1f2843b003a 0x70c10e8d7887cb 0x2aee0d083bc87cf) (w 0x119c09d806718cd 0x3652033c4d71006 0x12d44eb48038202 0x30a259cc53d0cea)))) (q (q (q (w 0x1b4a5adc10309d6 0x2f261e183bd073e 0x2fb629385391555 0x134a558c6371561) (w 0x27e25f7c54d095a 0x333a4fcc1c903a2 0x34d44d04bf5895e 0x25dc46686ad03f6)) (q (w 0x261a622c3a30a92 0x13420fec3a903fa 0x44467f4a299452 0x28a43564c67866a) (w 0x3b43bd4a29919a 0x2f340114c9381ba 0x2ea659c7711947 0x11d400e4cbf8146))) (q (q (w 0xddc3e8444d889a 0x802661c0e912c6 0xddc6754201820e 0x17ac6ab8890999f) (w 0x25ac4484cef8bbe 0x1bf42224cff903e 0x34d616d8994888b 0x149c6a8c4b50985)) (q (w 0x355e6aa8dde9aa7 0x30fa6b8c1031705 0xd9c4b14c3f85b6 0x36162f58dd09af7) (w 0x168a61fc103187d 0xddc3e44d8b8982 0x36066c0865c9b2b 0xb6c6ac8a231329))))) (q (q (q (q (w 0x36861a08d2a9b2f 0x2d3468b867507c9 0x373629787e89a2f 0x30426e8c6410985) (w 0x5c01083cf07a6 0x64c5334dd9803a 0x379607787b109da 0x1e426f6c0ef0f61)) (q (w 0xafc1648623092e 0xa9c0c781369be7 0x6b436e4e018a5e 0x1f7a705c7bf1c13) (w 0x13b407981031b6e 0x3e469e88b29c1f 0x4f403680e69c27 0x3cc41687df0326))) (q (q (w 0x123c20a40e789da 0xe1e08183869c2b 0x386629385391909 0x7946798a8f04e9) (w 0x7962f5863f0cee 0x3622547cda51531 0x17cc1c94e1b8a5e 0x142c5a5869b06ba)) (q (w 0x38762978675096a 0x27a20f2c1e51a2d 0x33c07b49e98406 0x387e24c857a9a2f) (w 0x29fa710c43b07a5 0x2a42414e23989a 0x389e1d386fa9c4b 0x18cc714ccfd1901)))) (q (q (q (w 0x38b615289249c57 0x994717c2cf0059 0x322e4838c8a9c63 0xe84719c2c10781) (w 0x21541e14c8b9916 0x29ec39786d30782 0x38de48383c29c6b 0x109c56280690d91)) (q (w 0x29ec09e8def1be2 0x37c62a485710882 0x172c2b7850d0fd1 0x1e8c0ca87c29c73) (w 0x1fa429e87de9c77 0x38f641685cb15ce 0x2e1271fc0ef0f3d 0x3bc3df8e418206))) (q (q (w 0x384c26b4e43908a 0x384e231845f11e2 0x1cbc562890712f5 0x15bc22085111c26) (w 0x21f445e85cb11f6 0x293a709c2990336 0x293e57b822b8456 0x129c5278e051165)) (q (w 0xafc1648ac10f3a 0x1db448386030786 0x21f445e87090e5e 0x1c344594a4f8532) (w 0x110c2c985870b12 0x293c28b8573087e 0x172c70985470a86 0x209c483470d8336)))))) (q (q (q (q (q (w 0x2b1416485cd0786 0x164a527c19b0e5e 0x1624527843f0886 0x35dc6d94e138b96) (w 0x150c2428e131166 0x15cc54c85410a8e 0x143429385391846 0x1f7c0cd870d1c46)) (q (w 0x216c42282e901e6 0x20b445e887d1026 0x1c3633e8e3d1c86 0xa9423387c107e1) (w 0x277c1898c8f0b5a 0xe8c08388cd0d5a 0x350a083c5491852 0xc4e2c48bb115f2))) (q (q (w 0x1a442da89ff0ea1 0x189c31280ed043e 0x26432a8e0d070a 0x24c418988228b6b) (w 0xe9415f8b0d0b6a 0xddc53d83bd0786 0x2c245878ba10cfa 0x1104083881705e6)) (q (w 0x16d62a488fb090a 0xbd434f85df1761 0x18d40248df506ce 0x12b43378c8f18ae) (w 0x19f42c48af918ea 0x15bc47d8b0f1742 0xe12348c5490882 0x1a4441143e787ce)))) (q (q (q (w 0x35e414c83e71262 0x205c3f185b50f8a 0x3a43e245b5820e 0x6840cd87a50d23) (w 0x1f122dac5b50f83 0x143429e8c230336 0x25aa2dac5490b6a 0x1a544ef4b0d8772)) (q (w 0x26b411c80431886 0x172c0e88e39161a 0x15245878ba10b6a 0x1a561bd8c608b6b) (w 0x2d44d6cac5124a 0x3bc14c87a5161b 0x15bc220850d1c46 0x1f140cd8a7b11f6))) (q (q (w 0x2e843f1881501e6 0x30a62a48b09161e 0xb9c6a1c06b11dd 0x162431a8d7795be) (w 0x34f43cf87d501fa 0x1f0c71180ef05d2 0x36ce07c87c70f92 0xb9c0e6895f11dd)) (q (w 0x162431a80c915be 0x3cc41783e71076 0x315c1d280491b66 0x12b43378947191e) (w 0x143405a8e3518ea 0x19f447d856f0882 0x15245848b0f1742 0x41c2da8c290b96))))) (q (q (q (q (w 0x30a671f87c687cf 0x3cc6d9c9150f4d 0xf9c0d0819b1852 0x1f4a1f3c70d0b6a) (w 0x66c3d985b581d2 0xb24562470d8342 0x30a61bb8a7b0786 0x15541e182c90f25)) (q (w 0xc8c34d82ad06ce 0x384074834b0d06 0x251c62b839b01f2 0x1f4c63a8d79095a) (w 0x213c28680b51852 0x41c61188fb0882 0x228432c867d05e6 0x1c3441088650ffa))) (q (q (w 0x29ec5864c298a92 0x152458488fb0882 0x3bc3d98299161b 0x21943fe88a11c46) (w 0x20e438680f30fa6 0x22a42a48ad51852 0x32121f3c3e70e1a 0x1a6c6b38a030cea)) (q (w 0x224c1b382bf0c0e 0xe8c31e83bd0782 0x30a66f788a29407 0x19a6bcc6d31c6d) (w 0x2400082050202 0x65848d791852 0xe7c352822b1401 0x262c483c3077a)))) (q (q (q (w 0x2ec4267822d1491 0x1a7c2ef8137027a 0x15342a7800906ce 0x3d468440678002) (w 0x1ec403388931a7a 0x280c42682e901de 0x3cc71187d10532 0x225443087e9106e)) (q (w 0x22446b4881f0ff2 0x359a033c3e7113a 0x18f41e08893057e 0xe94719422b8746) (w 0x280e26781368d3f 0x87416b4c2991e2 0x359c6b083f50516 0x2802145c48f0c0a))) (q (q (w 0x1a9409e83c10462 0x1624004836b1852 0x15042a6828b1126 0x3bc3d8869f0002) (w 0x2b9c41b822b109a 0x14f470c87d108ba 0x207c44a886100ce 0xf9c44e88911ad2)) (q (w 0x1f440c98dec8013 0x19e3f4883701e6 0x1e4405380870069 0x123c0c981970f62) (w 0x19c29e8e190fa2 0x22446b48009031e 0x20da004c3e7103e 0x207c3f4803581de))))))))) (q (q (q (q (q (q (q (q (w 0x2b9c01a40679122 0x207c033853d0fa2 0x22446b484ed0f62 0x364a004c00909d2) (w 0xb6c1008bf5074e 0x8ae1ef8ca080cf 0x72a145c4850c39 0x19c17b82011536)) (q (w 0x19e58782db17ea 0xb605f82930059 0x36740e5c35d0305 0x45c01682d30726) (w 0x9d418886a68403 0xb5e5198a850cce 0xc461ef830914b1 0xd7649185eb108a))) (q (q (w 0xf0c15f88ff0c45 0x6840cd8db287cf 0x17ac35385fb07ce 0x248c1b38b4d0cce) (w 0xc44115835d0a92 0x15ca1aec5eb1246 0x66c1bb83c310be 0x143429e85eb0fbe)) (q (w 0x72a1f3c4e906ba 0x1f241c98d9d022e 0xd9c016806705a6 0x29c71882d705e6) (w 0x3844347879f083e 0x63c0cd81a30f8a 0x2e842b68c23090a 0x19f41f38549101a)))) (q (q (q (w 0x14f428684e90bd6 0x265a033c35d0a72 0x188a0e5c6091026 0x72c1e182bf137e) (w 0x14342f588451532 0x19c1b385390a4e 0x1f7a0e5c4e906ba 0x15ca16bc53d0336)) (q (w 0x9d430484e90516 0x2a644228d8b03da 0x28cc542863f1026 0x14342f582d70396) (w 0x19c1ae85390a4e 0xa2e2a48c228397 0x2ac24b82cf0059 0x3844347841f132e))) (q (q (w 0x63c0cd81a30f8e 0x14f4286867d0516 0x38c413a402d8a72 0x362c24b80a703da) (w 0x1f1c708868f083e 0xa2c0c7819b0346 0xb45198a850c7e 0x14f429c80670396)) (q (w 0x17ac33e835d0a1a 0x8ac004402d8012 0x19c188883680cf 0x19e01680090bd6) (w 0xafc6f984750c4d 0x8ae3e8894f0397 0x1ec424b80a70401 0x63c0cb81930f22))))) (q (q (q (q (w 0x371431e884d0456 0x17ac41b8d851126 0x38c2100c7d1103e 0x63c0cb8791092e) (w 0x18246f980ab0786 0x38643e88201132e 0xd9c033853d0a72 0x207c3fc80090bd6)) (q (w 0xf0a033c02d113a 0x18146b941cb8396 0x30f413a42019b8a 0x1e4424b80a71c62) (w 0xddc0e5818f032e 0x72e3e887f90bd6 0xe8c4268d090659 0x125c717422b8736))) (q (q (w 0xf040c781970f22 0x8cc0fd80ab0456 0x7b413a86091be6 0x20dc6c581c903de) (w 0x38643e882010396 0x18fc321853d0a72 0x28cc54289230c6e 0x1fe440f889d00ce)) (q (w 0x2600485eb005a 0xb63cf81990efd 0x19e1e483cb09a1 0x1f9a0e5cdd10d35) (w 0x2d4495420195da 0xef42b884411436 0x13a41e182c50592 0xb1c562422b8a92)))) (q (q (q (w 0xddc1e183bd1436 0x23ec05a872f123e 0x20b42a48a7b0882 0x66c27488251032) (w 0xf0c42a81f28517 0x2adc0f942d78336 0x20b44fe8b0d074a 0x209440c84e9098a)) (q (w 0x9c0ae43118336 0xc443d24027827a 0x1a44145c28b06bb 0x1b146a5841c8727) (w 0xe940d08ce30e86 0x12b426980fd128e 0x107e079881487cf 0x1f14412881907ce))) (q (q (w 0x323c02481a111f6 0x1e9427484ad09a6 0x209440c8df488eb 0xe943e28475083e) (w 0x134c6478049128e 0x23ec05a8c75095a 0xa2c41281a10882 0x19f440c882d101a)) (q (w 0x13a441084c513fa 0x1d42145c3930f4a 0xe4e0d380951476 0x2c0420fcc730a3d) (w 0x188e456813688eb 0x61a347c3eb11e1 0x2b9c36d418789d2 0x2c240c38e348d23)))))) (q (q (q (q (q (w 0x66c2208b0f10ab 0x594348885f89d2 0x2b12348c28b0262 0x107c611856d0346) (w 0x59427488ff8cfa 0x1f7a491c6910262 0x1bc4107492b81d2 0x73447787750466)) (q (w 0x83e48789c30c02 0x8cc06481d305cd 0x83c2c485ad0c6a 0x1241db83b512d6) (w 0xe9448784d309a2 0xecc5688c26841f 0xe942e5822b19c6 0xece27488fb1846))) (q (q (w 0x251c632820f122a 0x1244958b090cde 0x248c25684d109a6 0x594274828b0b96) (w 0x22f2477c6910262 0x16244e14923961e 0x164c4dfc1cd0c52 0x27f62258b01088e)) (q (w 0x10fc2c989bf0b35 0x24ac4fe856d0886 0x1a4414585cb11de 0x2452477c4e91246) (w 0x147c3a7876717fa 0xa2c2e5867d0ada 0x23bc34884230832 0x2414647451f89d2)))) (q (q (q (w 0x24ac28f845f08c6 0x1b6a28fc69111de 0xa2c573851f0a92 0x1d3e2a4892a8d23) (w 0x109a28fc51f0d22 0x2bf462d46918c46 0x135c45687230ed6 0x2b84348845f09a2)) (q (w 0x23ec49187bf0a22 0x19c42f84411846 0x1d9e0cd84e90b96 0x2662348c4e90d21) (w 0x36dc3af885b01f2 0x1e7407180f51ae2 0x15cc70984891166 0x2b9c42286910a2e))) (q (q (w 0x1efc43e88bd15c2 0x1d9c2a485470a86 0x147c274828b0cfa 0x4542b647678336) (w 0x1d9c47f41159846 0x217e274892300ce 0x1a9c3558b09041d 0x15b40d084f70f7e)) (q (w 0x13a403385cb0ae2 0x3cc3d348ef895a 0x1e7c4a38c650766 0x248c03387670f7e) (w 0x12b426884d30092 0x217c274828b0a3e 0x4f4015876491ff 0x2644598bb318fa))))) (q (q (q (q (w 0x19f4179896b06ea 0x1d9607988448057 0x278a015c7df0056 0x18d42c489059bf2) (w 0x319434f83b31aee 0x3f40158b09128e 0x308c27b88ff0206 0x248c03387670b96)) (q (w 0x12b426884d30092 0x147c42f88ef09d2 0x83c63243b38516 0x1efc584866f128e) (w 0x217c25683b30342 0x19c28f828b0b96 0x3f4015420f89d2 0x117c3df84d70202))) (q (q (w 0x147c14588fb016a 0x83c27480670ece 0x1ed42fe868e8057 0x1efc3cf80f30132) (w 0x172c107802b0342 0xae3b3851f0516 0x1e9c221843f0fe5 0x1e7c4fe80f30ada)) (q (w 0x106422081a10f7e 0x13a414585cb0056 0x1a42015c7670a3e 0x1d9205ac4e915c2) (w 0x10fc2cd420f83a2 0x83c23a85730886 0x22f43ef81a1016a 0x151c2a187bf10fa)))) (q (q (q (w 0x172c33e802b0a92 0x1d9c28f84e90516 0x152427488548057 0xddc11540b58336) (w 0x3bc41c420f8336 0x22a4450828b041e 0x83e01585b50056 0xf041cf83a51359)) (q (w 0x29ec47d8ac50592 0xece0d0854909d2 0xecc20cc549030d 0x8aa23ac1a10767) (w 0x134c08081a107ce 0x8ae2748549095a 0x107c11580f31071 0x152433e8c2311f6))) (q (q (w 0x11d43e981a10832 0x2194454820f0f66 0x83e015828b1142 0x8ae1bd82c50785) (w 0x1524274819b0881 0x83c38684408517 0xac27488a90a92 0x83e56184c28057)) (q (w 0x11d635382a90c01 0x32b228fc62b119a 0x166e26884d30092 0x109c311cae10c45) (w 0x1a3e16f81088c57 0x1a4624e849119ad 0x53434e816d0149 0x180a0a6c59d0c7e))))))) (q (q (q (q (q (q (w 0x336426b416d83fe 0x150c2888c228c07 0x2db40778ac28a23 0xf7c611850d01da) (w 0x72457286da8e1b 0x1c342a483df18be 0x87c03047678056 0x1d9c3a7870c8fe7)) (q (w 0x2be4527474f8056 0x2d42c3858d1166 0x17ac1ae89230b3a 0x15c4220806707be) (w 0x13a4288874f0056 0x18ae2a3862a816b 0x1d9e1f484cf1b75 0x1d9c2d7816d0b65))) (q (q (w 0x15cc24286230eea 0x1634459862b0a2e 0x1efc45e859d0b0e 0x14442f5835d10fa) (w 0xf7c27485470a92 0x2d63a7802b016a 0x191c2c682410659 0x167431084110c72)) (q (w 0x17ec07c83e907be 0x319426984d10736 0x31d440b84ad128e 0x17ac416841916b6) (w 0xac33e88250f4a 0x5b624284e900ce 0x72457c806b117d 0x18bc0808103115a)))) (q (q (q (w 0x134426b83df18be 0x61c22f86e70f7e 0x202420f874d0ea6 0x19c22085710cfa) (w 0x1e9a120c4e91246 0xd9c184813d05fa 0x72431f80630d3a 0xf7c62f859d0822)) (q (w 0x90425684d107d2 0x1214611850d0bd6 0xac0b684e90ae2 0x308c22080b50e9e) (w 0x21120b6c4e90ae2 0x2f04079836705fa 0x317c2ce81c90c7e 0x15242f587df07be))) (q (q (w 0x2d601580b502da 0x2a4403c84810039 0x19141ea81f10f02 0x167407780ed01d2) (w 0xf7c06e8c5f1aa6 0x68c0cd802b0bd6 0x5343d4416d816a 0x1efc08383df094e)) (q (w 0x1e8c0c784e90bd6 0x1e7c29e81a30efe 0xac0b681a10336 0x66c38640b5816a) (w 0xaa0a6c02b0f8a 0x7d43ea416d8e1a 0x5342e4816d0336 0x3a401585eb016a))))) (q (q (q (q (w 0x1e9418887c4829b 0xa2c1d9416d829a 0x21a43da87d51156 0xf7c2ce858d1b8e) (w 0x2d40b68db90b92 0x53601585eb029a 0x3c4079839103e1 0x317c2ce863f1782)) (q (w 0xac2f5814d07be 0x5b60fa8dc6829b 0x2d40a685490bd6 0x56c4b1402b8056) (w 0x51c0768d24816b 0x24aa0a6c18f0116 0x1b6c0adc96306ee 0x9066bd869a83eb))) (q (q (w 0x7d2145c19b1255 0xc4a0fac4e9020e 0x962184c84f10a6 0xcd45d881c90116) (w 0xc2609881650612 0x164c13081d9133d 0x2be456083091762 0xafc09881650b12)) (q (w 0x263c10c88b284c3 0xe6c454826110b6 0xddc4a783bd053a 0x7d4015867d0a22) (w 0x24ac27484410ae2 0x1cf2130c6db0516 0xddc4a783bd053a 0x2cfc20e428b94f6)))) (q (q (q (w 0x1b1c379874119c6 0x270a184c6d70db2 0x3244d586350b56 0xe9402483090212) (w 0x251c63284d309a2 0xa2c20f84ad0cde 0x2c3c09881651612 0x11042b78571030e)) (q (w 0x162430140c989d2 0xa5420a883b07d2 0x8a441c882f0116 0x29ec39986eb01de) (w 0x61c587813102ca 0x3242b884850882 0x13a401581f50cfa 0x19f4064891504c2))) (q (q (w 0x1f22064c26103ea 0x45c0b3410981d2 0x63c0cd8109066a 0x32601581f50192) (w 0x12140b3c3df1811 0x7d6274802b0ae2 0x33e2130c19b0192 0x59c24e8d530922)) (q (w 0xc46074878107be 0xac13081f50346 0x943be40c98192 0x416082879684c3) (w 0x2692189c49116f1 0x9e437e435d8c8a 0xbdc21383a1073a 0x253c1bb8517077a)))))) (q (q (q (q (q (w 0x12245ed439185b6 0x1d7a1d9c73d0de6 0x9e41d9448181da 0xbdc2b983a1073a) (w 0x253c1bb8391077a 0x1f7c36d819b05b6 0x8a427488bd01d2 0x152409881650056)) (q (w 0xe4606485430a8e 0x1d7c1de839b125d 0x3b406e86db06ee 0xcd4074814d0fbe) (w 0x3242a4839110b6 0x13a45c240c98056 0x37243da43918206 0x233435684d10b5a))) (q (q (w 0x1efc2a483a30eba 0x13a472084e90192 0x12461ef84108767 0x124184868f0c69) (w 0x315c26883a50b56 0x12b427b894718ca 0x15c40b2828b18ea 0x2c240c384410ade)) (q (w 0x2643da87bf09d2 0x1edc1d9867d05e6 0x38c3bc40498192 0x3d41978323042e) (w 0xa2c6838d0a8517 0xefa145c0f5065e 0x110439e8a1306f6 0x1ab446385ff0ae2)))) (q (q (q (w 0xa2c1cd8947119a 0x1edc0b284e91612 0x1ea401580f30f3e 0x1243d387bf0766) (w 0xf7c62f40498192 0x1ed2184c1e90517 0xac2748049052a 0x3243df83b30f52)) (q (w 0xefe2a487be8093 0xbe2024c0c90092 0x22459343b5876a 0xed446645ab87d2) (w 0x16ac26843b58c66 0x13a43d387bf076a 0x1240d1877f0056 0x1e7c07983bf0192))) (q (q (w 0x12606480490336 0x32221dac4e9026d 0x144409e8ac500d2 0x31d21dfc3eb09d2) (w 0x18bc25688e715f2 0x37d46b686208b57 0xe942fd83c3057e 0x31d44a38c6507ce)) (q (w 0x19c42d84191be2 0xed408084850882 0x13a449185710ade 0x7644af46038cfa) (w 0x2bf462c4623827a 0x188c36487230ed6 0x2c409e462b8b12 0xf0c15f85550f26))))) (q (q (q (q (w 0x22a43e983e701c2 0x13a4491857100ce 0x8fc31c8bd887cf 0x12442d2859d0496) (w 0x12141f385eb07be 0x404315860301f2 0x3f41df8c7507d2 0x19c01583b3076a)) (q (w 0x15bc2b884411246 0x19f41f584e90092 0xf9e051875e877f 0x19f42d583bf09a1) (w 0x15bc2b8844100ce 0xb5a1dfc4e91246 0x1444586872f156e 0x1064274844100ce))) (q (q (w 0x2f14630841c85af 0x18d437a8adf0e7e 0x23ac6ba8da8883b 0x12463f3867d1072) (w 0x124425685890839 0x251c63283a50bf6 0xb5c3e38c7509ee 0x15bc2868571090a)) (q (w 0x3f45848419105e 0x19c220867d026e 0x248c1df884509d2 0xefe02483b30056) (w 0x251c63283a50c01 0x37c43b98c75083b 0x22ac45984191bf2 0x15c42b78441077e)))) (q (q (q (w 0x124274867d00ce 0x33621dfc0c90132 0x133c45680290f9a 0x12463788137027a) (w 0x40405880290e05 0x26ac14e835505be 0xbf417c8137027a 0x13a44a783771576)) (q (w 0x13de2488426899f 0xebc30480ab0579 0x22a46d48211059a 0x1f7c59c8a9915fe) (w 0x143428b84470896 0x13a42a0802b0ae6 0x15241d9885b1026 0x225a055c43d077e))) (q (q (w 0x2240d388a907be 0x1f7c3ce8aff05aa 0x133c2448443087e 0x21f427b80ab090a) (w 0xac11484c5117a 0x152406480990766 0x1241df85430a8e 0xefc2a4884509d2)) (q (w 0x2641df85491166 0x3cc3e440ab8192 0x248c1d9885b05ae 0xc8a064c0490156) (w 0x2aec1cd893f1b4e 0x1d5215ec32f06ce 0x2ec412b821719ea 0x1a7403185df0c2e)))))))) (q (q (q (q (q (q (w 0x784520813d0d36 0x272457680e30392 0xefe19780f5057a 0xed428680f90192) (w 0x12401584e90ade 0x4846ed40c98156 0x133e67b8d068913 0x2a6407181e10862)) (q (w 0xaf429385391392 0xcbc07a8489077e 0x3242a4881310b6 0x1241d9802b09d2) (w 0xaa448240c98156 0xb5c63a894718ca 0x106406488530cfa 0x216c220856f0ae2))) (q (q (w 0xaf627480490766 0xecc15e854910b5 0x1f5416b88b2857b 0x248c1da80f91a02) (w 0xaf407980c90092 0x340216bc02b0156 0xb5c2a488b30912 0x2ac01582bd01ea)) (q (w 0x25cc68042bd8192 0xf2400383cb10d2 0x13a405580c9057a 0x12602481a10056) (w 0x104a055c0990f69 0x22c06e83df1ba6 0x3265e581c103d6 0x13a46ea810718e1)))) (q (q (q (w 0x56c42d42bd8b4e 0xaf40fa854905af 0x41c42241f58092 0x7d627481f5105e) (w 0x13a43d481070f7d 0x22ca0fac1f50767 0xefe2748851020e 0x1bdc12981051a75)) (q (w 0xafc1d0839d0392 0xddc1e183bd05ee 0x33f404587df1872 0x311445e88a901d2) (w 0x416274802b05b6 0x3b41fe80dd0ee1 0x22c2b88485082a 0xefc082885b0a92))) (q (q (w 0x7d405580070056 0x3241df410589d2 0x7d4055802b020a 0x21144f5883a8157) (w 0x7d427480ab105e 0x31942d48c8e8157 0x11046f8841f095a 0x216c2a48419101a)) (q (w 0x13a433e839110a6 0x32602480ab000e 0x324428827f1075 0x8a405581310132) (w 0xc2415e40ab8056 0x32605580490056 0xefc27480ef13e5 0x1ea2082c0c90156))))) (q (q (q (q (w 0x2ae055810501de 0x166a082c1030769 0x309c3b9851f083a 0x4dc2b884410202) (w 0x10642a484e9101a 0x414429885b03eb 0x2ae00380c90156 0x16dc20a80591691)) (q (w 0x3774615808b094e 0xecc188802a8193 0x6840d180c90336 0xac02480ab031e) (w 0x41c49540c9898a 0x42404c819b09d2 0x324055819b0132 0x1ea427489ea820b))) (q (q (w 0x32408280ef0f7e 0x2a42055c0ab0342 0x11c4202801d06ba 0x22c0b38d530826) (w 0x24ec63240c987be 0x37c420f4105895a 0x13a40c3856f0882 0xb3470241078a92)) (q (w 0x21ec04c41879c46 0x7ac6978d550b3a 0x7e20f5c5eb0b1a 0xf3c58d8c5105a2) (w 0x1214076841701ba 0x377c6ea854911f6 0x12419a814d0116 0x3bc01580ab061a)))) (q (q (q (w 0xaf600b83d2829b 0x319408283a51209 0x23ec2208107128e 0x10645878ba1101a) (w 0x13a433e8dd50a92 0x1240a68ddd0342 0x9e42fd891a8093 0x2adc50d87170c42)) (q (w 0x109c3978485057e 0x23ec22083c3077a 0x66c1bb85110832 0x15242748b0f1742) (w 0x41e5728844820b 0x18e46e7823d0659 0x33dc6ff814d8c8e 0x4160e48107020a))) (q (q (w 0x41e31f8d5d0d39 0x41c29e878d0f3d 0x49c1ea43098ace 0x1f1c67b80e1029a) (w 0x16740e481050612 0x32469b8cd518be 0x17ac05584c507be 0x41601580491aaa)) (q (w 0x265c679821104a1 0xcbc0f48cf50712 0xac0248d55020a 0x78c68640498156) (w 0x170404588c90d16 0x26419a8c671282 0xac05580490432 0x250408d88c8820b)))))) (q (q (q (q (q (w 0x49c464430998ce 0xc4607a80e31a02 0x38ec3d181f51025 0xc2418887f1100a) (w 0xcbc07a80f31a02 0x2ac02485a7020a 0xac02481eb0056 0x21b4361402b8156)) (q (w 0x4040ee86e10d72 0xbf414e82dd05be 0xef417c81371356 0x4f2024c3770786) (w 0xddc02480ab9a9e 0x224461a88368093 0x1eca082c81f109a 0x77635987a51b9a))) (q (q (w 0x20ba0f5c4ed1c01 0x1acc40b884f1b9a 0x1acc0d682a683eb 0x1acc08181ea8613) (w 0x7760ee87a68623 0x4140fa8e090622 0x22da082c9310056 0x207c0fac84d0c7a)) (q (w 0x24c401588930012 0xd766bf8e0a8623 0xd761ae8d7f1c1d 0x1f24276800101cd) (w 0x205c429884f0f52 0xd24536836706ba 0xac7118299035a 0x1504153818f000e)))) (q (q (q (w 0x414079852f11ea 0x41618886b30cb2 0x200462a863d1c15 0x150408287e30fd6) (w 0xc4429786b311ea 0x37140fa41059262 0xac4498009103e 0x14bc5178b4a83eb)) (q (w 0x41608285eb03ea 0x1b0c1d285ff0d51 0x31f45e087610cce 0xddc1b483750fa2) (w 0x1624677896b06ce 0x7d601588950cfa 0x41c29e8ae50fa1 0xf7c62f859d0392))) (q (q (w 0x20dc0fa88910bd6 0xac00488b7103e 0x7d607987d0820f 0x1ec427682999896) (w 0x37bc36243118056 0xf0c1cf86d306bb 0xe262768193077a 0x2184188806b03ea)) (q (w 0x22dc3d8881f112a 0x1ec2188c02b0012 0xf7c48542998532 0x280c00043918bd6) (w 0x7d427681930d3e 0xc441b383911122 0x207c44a886107da 0xac00488b70f62))))) (q (q (q (q (w 0x22440e4828a8767 0xa2e01582051876 0x64c1b587ef0001 0x8b43e8859715ee) (w 0x2254430829901e6 0x22442c48bc5103e 0x17fc01587b109da 0xe4444888f11492)) (q (w 0x22dc1d9831106ce 0x207c00487b10516 0xd74483422d8056 0x64c570869f0712) (w 0x13b4145822d0f1a 0x22dc08380ef0f62 0x224c004881f1b8a 0x260158861112a))) (q (q (w 0x1acc3c48dcd0f25 0x17ac1ef8dae820f 0x2d2c2f88dd8845b 0x3e43418d891b4a) (w 0x6b41a581dd03d6 0x128c32c87e3105a 0x1acc47a8541054e 0x4fc193428b8a5e)) (q (w 0x1a6c31b86430286 0xf0c1e083670736 0x14bc0d981070592 0x22a209fc18f0d66) (w 0xa6635988451b9a 0xf0c16481af020d 0xa64341869b06ce 0xd2c0ee81eb01f2)))) (q (q (w 0x63c32c828b027e 0x1acc47a8541054e 0x14bc4c541078a5e 0x36246d28cd6827f) (w 0x369460e41dd8d66 0x1acc297828b9b12 0x2b340008cf88533 0x19c4918d891b4a)) (q (w 0xa6427680e70d3e 0x3cc077813f03ba 0x15041168931020e 0x128c15388f5031e) (w 0x414004852f0d66 0x1032000c02b098a 0x4c41700a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139537160837210199),(2,8412530502476195242009),(3,1491011),(4,13960249479),(7,981902380337037398),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,26598581784941819729223685),(21,139096341880919),(22,5756068777312087449624),(26,123155570753588),(27,98967322140813),(36,247614607435079758419761274905),(51,51682952798275),(57,74357461319977529968500898),(73,5435873958800129803248704812089348),(74,7674638256169058181253),(76,1139537711398584407),(82,936844940499099788),(85,3246897202089729138693),(89,572004985123282969),(90,418865005472260125),(99,3837386693622704234528),(100,9335088455119772393625),(107,1121523314164293729),(111,554003234286264358),(115,5192923310904798042040411796201497),(132,100065826226204),(133,84023517582450822507331602),(135,84122774044798),(138,6815189237636387852392966971310156),(156,8301967182756507205777),(159,16980385997),(166,8375677594009993519254),(167,8522967785732781301785),(168,75566055071195379099197597),(170,69827377856572),(173,84121095692341),(175,69826370846779),(176,16711606425),(178,548888),(179,125908041408665),(180,15369732311),(182,8707894619473009647721),(183,1035950524204638342),(184,74957828471584446420279328),(186,1108007568822427798),(187,140752589652119),(190,1139547059999326328),(195,633901773195591994376843501730),(198,122105418945721022875549702),(219,262463237818372264577114095620),(220,77380587633821038034722840),(221,1108012515215138985),(222,1153045214430617760),(223,139104932864184),(229,1153060607593316540),(237,10773132750418941878276),(238,76472860116364745520775208),(239,269902968788186869195566759980),(242,77380587638366979531022498),(245,77380587521214006664830998),(248,810742502202318980),(249,53330475089945),(250,123157449801756),(251,1026919682362613892),(252,1026919682631049348),(254,571987392802971689),(256,103366442377268),(258,4464575992130506661895),(260,144296838723706290810476723457673614475268),(261,10846928735012546469894),(262,10847144907794660253702),(263,8449599685441216643204),(266,396332711805067272),(272,819750800968704134),(273,11073454133),(274,1035923583082487942),(275,1035927981732978822),(277,24741763350557),(279,69827377455136),(282,31435318328795581733175303),(285,572017632325853239),(288,9445872513898733035573),(289,1035946123473518759),(301,4686022487208985485344),(304,810728206268530693),(305,1806001728584532012),(308,138551150149788),(309,4685909894469522219088),(311,59849059631501885099474969),(313,828762947891437631),(314,102266259734690),(319,36573769570976976991485977),(325,633901772974231065493872246808),(326,38085074311363111413989420),(330,69822218352253975059431511),(337,30239925592079),(339,140752589652128),(343,860289795288826018),(347,74357461319984127709347974),(349,131401304367238),(350,65894242622850079749456006),(353,4027015221),(363,100065826816053),(369,4685936918815998140457),(371,163425616602537183589726994436),(373,1842030525804879918),(376,21104030009139818081447655068085469228),(383,2150098843603716468584700197396484),(384,722988418740655753939327975428),(388,139103322210457),(389,1112492474403037348),(391,123709958095008),(393,127007485730952),(395,69820151992637105270874137),(399,1071983720276615343),(400,74355690216362675144196128),(401,855785096552431766),(405,9076653869361651949718),(424,33539064520742),(430,1002758031399220268504866406404),(441,68725651234845),(450,69822218338743176177320023),(451,544983387358887961),(452,172883549119423825795374509357121922973700),(453,1139514621251829917),(454,141303955308668),(457,62870636630565721706995752),(458,1013430876867526816),(460,1121523314164293758),(472,1013411083510292616),(482,80273342496835),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,178125984538628),(497,125909249466501),(498,125908712800453),(499,657605269786755198),(503,1468220762757849094),(504,1468229558850871302),(512,999917328668999815),(514,1035945575865442438),(527,307041169708493860410606764060),(531,15053020595190753755202),(533,923326993851793540),(535,122060220711065),(536,932334193106534532),(538,1108003719927357575),(539,986377388634980484),(540,463904850170945558),(541,119860593524899),(544,436900846807654432),(546,33551602663459632861003820),(550,1076480171736342663),(554,1153060606586691772),(556,127006747459719),(557,122604070322238),(564,314470018906910242585411444806),(566,968383332164452484),(567,127008023118020),(570,110621398517228527652814911),(571,8191295734861366821014),(576,84122438516862),(580,100615448461438),(581,609126650177158998776142250116),(584,4560643967679889035391737408937060249607864345),(586,8302034753246746378385),(600,1751949738842415122),(605,2287666511357753573417),(613,3505282242202554277896),(615,6789226072426266509447),(623,122060220711062),(626,123709488226454),(627,139102315380893),(637,8043748802220791185540),(638,572007736318550042),(644,34088887230489),(648,4464548965035184226333),(661,1139540462795194525),(666,1013431975909367965),(681,4649011904371877331020),(709,224307217989731),(711,15436906723),(730,125354594041884),(734,130857387475110),(736,8523422683936004055175),(737,4685692235692474026283569867579414),(742,53330475032593),(745,810734253583138868),(747,999908529421893767),(748,4612122915974922108945),(749,396364598716080135),(750,572024229798355023),(755,1639370194458083372),(756,1639378441399271468),(763,314468809833471633322033012780),(764,1135037413527748780),(768,1648378493358686254),(773,4848067889464883355353859535077400),(774,131407076245678),(783,8523726907),(785,257522057164262550919165714437),(798,4685941425714160394281),(813,123709488234653),(815,140754200355000),(816,140754199961753),(825,15369633990),(829,138555311210682),(832,1135006621698670716),(840,981899629007347752),(842,24740957986833),(843,139103053660188),(844,135254628819094),(847,69822142816288),(860,1751936540138848260),(861,3247018808627530489881),(862,1769950938648330244),(863,108312969494662),(864,1121500773102297238),(865,1751958533056086060),(866,1823994134176776196),(867,3318039),(868,1842008532686258180),(869,114362363814021),(870,9445872513895646904477),(871,3318025),(873,1819512527466668073),(874,74961075454361527884324984),(877,10268688436),(878,16980385952),(879,3318043),(881,3252517),(885,3252519),(886,69822209974304),(887,140754468741342),(888,3350823),(889,1769972931565568044),(890,14646976032994075500562),(891,1783483730447679532),(892,990388907281733631615105925138),(893,1819512527466643500),(894,1842030525603495980),(898,3350833),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(903,468430992873914404),(904,118210788319255),(906,118211594346631),(908,68010194641370986775502870),(910,3837377657284981891077),(911,32039854985043497856811012),(912,3318085),(914,3187015),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,1801489334743490578),(921,14610298737421724516418),(922,1837518131762454546),(923,2576128491365168170659189658861612),(924,108864805675144),(925,64987068151839254418554903),(929,3318097),(930,69827377741879),(931,3318109),(932,1067443828376248418),(933,80273342496875),(936,756685010740740136),(938,1026900988382969956),(939,109413554995334),(941,1134987379439861884),(943,80273342496894),(945,963850593599782998),(946,10537123892),(947,515042297213157049793140490265),(952,819735405523927094),(955,1035908187637710950),(956,684627416702812184),(957,1008886589873487968),(958,810728206269186100),(961,1139536614974202029),(962,657604719426961424),(976,15369658532),(981,1121500773102297223),(982,8449626707038980866180),(988,15089936610131060293671),(992,92365486620705),(1004,17181909175),(1008,572025879535558743),(1010,4685909894469522219040),(1012,77380587498686663618895913),(1014,544983387358830600),(1017,69822771817639228533178503),(1018,32947139744644019507281964),(1021,139103322169540),(1023,8301827550826086908040),(1025,3247018792682598375431),(1027,1652879341253935148),(1028,12839492372788973019164),(1030,4686017983609626615833),(1032,38386973837479377350811680),(1037,1157564204535513140),(1043,468430992672546863),(1049,127008693756039),(1055,54168150451402584844006466966539018262),(1059,118209782136927),(1060,138548934582325),(1073,441403896880578610),(1075,15369633928),(1077,15369773192),(1079,572025878461669447),(1080,1117012568181407864),(1081,10268680253),(1083,1116972980930379896),(1087,1040455772025577641),(1092,4686035993059998187599),(1105,1002758030624344427418381074438),(1110,15089828501747556081668),(1115,141304223744096),(1117,68727664844845),(1124,69822218352273219801628804),(1125,69827377741886),(1127,4612122919274195558432),(1128,1139547610896007344),(1129,7305658333200229924999),(1130,130857387319462),(1131,572017629976780822),(1132,1013432525396541492),(1133,423386749323337750),(1134,16980582646),(1135,34088551882774),(1136,69827377725500),(1137,84122774044758),(1138,3557179421),(1139,5570469917),(1140,8264708846959278350361),(1142,1153060609405583580),(1144,495453140528439366),(1145,12950091770787864870978),(1146,140752589668572),(1147,16711999672),(1148,833250051756556328),(1149,4464548966684452061216),(1150,139103590695108),(1152,127008023134358),(1153,1108009217821393049),(1155,1819512527667970077),(1156,14765670605),(1158,122060220317831),(1159,69827176415287),(1160,140754199945385),(1161,8486529217774857560160),(1162,10268082204),(1163,3691421732),(1164,1139548159443697773),(1166,136905774579798),(1167,92369244815400),(1168,16711614647),(1169,876638),(1170,262470492037476332793191841836),(1171,68726724984891),(1172,140754199961781),(1173,10268688412),(1174,563003283896442905),(1176,1035953269896061033),(1177,963817603284262944),(1178,13758939272),(1179,105015844151461),(1180,135254360342663),(1182,1071983718196240553),(1183,7010591510958125162646),(1184,101166412488857),(1185,53330340872217),(1186,15369691343),(1187,69825498669118),(1188,950360688727212182),(1189,9335052421375286984858),(1190,8264974595073636040744),(1191,29140279623709),(1192,131407076188334),(1193,1153052360450875589),(1194,15839568098),(1195,1153060606787821737),(1196,4685896381471549538326),(1197,7932928714643804045462),(1198,968375087236669593),(1200,563017030140600349),(1201,4026982453),(1202,963870381587267637),(1203,136905707823257),(1204,563017030140657693),(1205,55529364168745),(1206,135254830145686),(1207,4095641094161963606038),(1208,13154000905),(1210,138555311251631),(1211,69822679760934),(1212,1121498015665127448),(1213,32988100558865),(1214,13540387581146570522690),(1215,15369781412),(1216,68725651243059),(1217,13758922888),(1218,1679496),(1219,34088551882790),(1220,274854729019115366590001463342),(1222,69825297047574),(1224,6789163018725834006577),(1225,136905707921561),(1226,454896551270432809),(1227,1139514621721690274),(1229,68727664812061),(1230,32989040255012),(1232,4685909892270431813702),(1233,139102919516317),(1235,1139536614974398628),(1236,8191174119527472611470),(1237,3557138464),(1239,92369245487144),(1240,69822679785510),(1241,5132058759699407531524040141357188),(1242,9445868003702574022860),(1243,833265998501306502),(1244,68723033899040),(1245,4685909891719534927897),(1246,17181909223),(1248,1787965337157812228),(1249,4686022489958167199788),(1250,83019033739289),(1251,563017029805252677),(1252,846777897297813668),(1253,53332152623126),(1254,262474118076930293647676858374),(1255,563003834994483255),(1256,9150553446643296927864),(1257,127008022667411),(1258,4612172464368527114300),(1259,9224371956933029675165),(1260,12818284576),(1261,1121499673590669476),(1262,1108012517094187174),(1263,69825297104947),(1264,69820151992637105270931511),(1266,127008694296791),(1267,16980582631),(1268,31133086873885328309297177),(1270,396364600662450198),(1271,136905707937973),(1272,68725651243061),(1274,572025878662783005),(1275,8389058613),(1276,8523080338336983064600),(1277,68722698199065),(1279,1126035161940942995),(1280,17282012711237326575327518455906025508),(1282,936844940499099784),(1283,1121523316177813670),(1284,9076811512392852299974),(1285,135254360244371),(1286,118210789040275),(1287,15503966423),(1288,69520023849408354581545094),(1289,314470321470415540720478142508),(1290,1153051262415405230),(1291,6752237998240103989380),(1292,569516195697485668369336287366),(1293,1819524075560099884),(1294,423386198426673174),(1295,1153045214430601376),(1296,1153060607928934560),(1297,1153060609605869629),(1298,1153045214564835488),(1299,1153045214095073440),(1300,4990044759106894469245882782638142),(1301,4685936904520669257750),(1302,16711950520),(1304,136904097587350),(1306,1108012517093875847),(1307,1013430327111630998),(1308,127008761372838),(1309,936845490254913671),(1310,1135011021691650204),(1311,9076626847213997645974),(1313,495453140528439334),(1314,8523251547150365401238),(1315,8301827554674377588872),(1316,544992186539229222),(1317,1071978770998018193),(1318,15101116552),(1320,69827377872958),(1321,127008693616775),(1322,1135007172124975158),(1323,1135033560404377661),(1325,17181909207),(1326,16711868600),(1327,16711606441),(1328,98966516506685),(1329,1153045214564942031),(1330,6752319063033396625460),(1331,396364599655661593),(1332,846777897163571333),(1333,743151119899574340),(1335,14647012062339038109700),(1336,495452590638030889),(1337,572024229395554366),(1338,9261387048311526793310),(1339,127008023117960),(1340,34088551653395),(1342,34088887230481),(1343,77380587498728999716487330),(1344,307041168527758110209454997532),(1345,136354073288824),(1347,396347005926055955),(1348,544992186538844167),(1349,4685941425713019543593),(1350,69822679760918),(1351,77380587521261843408060542),(1352,16980263117),(1353,1117015317564457080),(1354,1139547059596484728),(1355,69822679752751),(1356,119860593524862),(1358,7932924193449842868350),(1359,14899929223),(1360,981897982156251301),(1361,16912310332),(1362,8389484636),(1363,11953832471271372431369),(1364,544988883373465608),(1365,981897982156111924),(1366,118211393142934),(1367,8389361723),(1368,138004683088070),(1369,1117010915222388856),(1370,69827176046639),(1372,122408425186410819356295234),(1373,53330475188249),(1374,37480722203628425615786028),(1375,119688342092277903713206338),(1377,8449559153044570308740),(1378,32039854998555396720312336),(1379,1121527164602957921),(1380,135255434059942),(1381,127008492937426),(1383,68725651120160),(1385,15101255815),(1386,995348850271780896),(1387,69827377766429),(1388,396339309344661521),(1389,14899929271),(1390,8523287566048020906046),(1391,262462330902642123870004674578),(1392,396339309344661509),(1393,12147736604),(1395,55528894308381),(1396,4612122919274195189789),(1397,436900847076179993),(1399,127008492937366),(1400,8523395679381877997718),(1401,468430992672219143),(1402,468430992873758767),(1403,486445391383175204),(1404,31435871780665638412476448),(1405,224305472905220),(1407,486445941273698372),(1409,9076766462650871070886),(1410,12147802140),(1411,68723033915428),(1412,8523595835),(1413,68723637747741),(1415,8523702366),(1416,3468384250457051414553),(1417,12684083232),(1418,122060220457095),(1419,1108003719927685318),(1420,135254360342735),(1422,8523188488507969568903),(1423,114362498031751),(1424,69822679744544),(1425,114362498031749),(1426,6778429485),(1428,13288743047),(1429,13960265861),(1430,15101116612),(1431,69827377872990),(1432,52292129844532700460974216),(1433,140754468610253),(1434,1468220762757849127),(1435,118210789040263),(1436,139103120875677),(1437,56628540227631),(1438,468430992672694351),(1440,8389492795),(1441,68727664902197),(1442,138555311210687),(1443,140752589545625),(1447,139104932528311),(1448,7785255666367503343748),(1449,828750302635163783),(1450,101165338599559),(1451,125909249466541),(1452,136901479964825),(1453,572010484828921881),(1454,129757876101316),(1455,824251100920053800),(1456,135254360244374),(1457,815243900524462120),(1458,99517077700648),(1459,609136019573626447386241253544),(1460,1121527164602982497),(1461,14765711556),(1462,15369732306),(1463,1153060608667295932),(1464,140753327890608),(1465,15053034108739421585474),(1466,4612122917624928198688),(1467,140752589668512),(1469,9224480049372071608498),(1470,14765670533),(1471,15101100168),(1472,3579082729849251667993),(1473,436897544312922134),(1474,53332219731990),(1475,68723168157725),(1476,139104932520089),(1477,69827377520690),(1478,125909182128261),(1479,7932955736241568268438),(1480,139103322226908),(1481,123709823770784),(1482,9335065933273747423377),(1483,9187519004480523124904),(1484,69822679785494),(1485,7563957791726800871560),(1486,135255434215631),(1487,544991084745760809),(1488,572010484896292931),(1489,8523224525002509721750),(1490,441397847553171511),(1491,53330475188253),(1492,1013431976714690720),(1493,16980435173),(1494,69823015346224),(1495,69827377725469),(1496,544994935452770340),(1497,463926291520200745),(1498,1040449725517054102),(1499,34087612129297),(1500,53329871110173),(1501,1648386740299874343),(1502,1013430876397371487),(1503,127008023019656),(1504,1139548160517439645),(1505,15503909014),(1506,468429893160902701),(1507,68723033915421),(1508,14905541226988136898592),(1509,15504023716),(1510,3691421725),(1511,1108003719927685270),(1512,48384350642198),(1513,463926291520102436),(1514,9076838540037124972679),(1515,34088417493021),(1518,34087612186641),(1519,127008023093384),(1520,572013781216305193),(1521,9187519006129790566568),(1522,136904298660023),(1523,3557138473),(1524,1108007568553951367),(1525,68723637919776),(1526,1139532215585505332),(1527,572007186361409558),(1528,136904097587335),(1529,16980582615),(1530,423386749323370515),(1531,16712122593),(1532,16711950551),(1533,1139503075641204841),(1535,53330475130909),(1536,13893140616),(1537,77380587633863380306436277),(1538,123709689569415),(1539,572025878663061559),(1541,1076486769141743812),(1542,14430101639),(1543,16980304077),(1544,139103322128580),(1545,69825297096763),(1546,2576128490155799620174094440783916),(1547,8707894651362471149736),(1548,727940178971584252433408524294),(1549,140754199961769),(1550,981897982155882520),(1551,981889732597473426),(1552,3468384250457521315862),(1553,4464548966684787662880),(1554,15101214925),(1558,9076766473646994022553),(1559,121504558719036),(1560,9076766459352336187558),(1561,9150242661430939549736),(1562,55529028624425),(1563,178128199131145),(1564,55528894382085),(1565,3837386660635610390535),(1567,3800421122591875735577),(1568,9224480048822248685746),(1569,55528894382121),(1571,140754199945369),(1572,396364600662237203),(1574,1153060607593193645),(1575,3468384250458863247379),(1576,824251651548455047),(1577,968358042658701438),(1582,981897982155816976),(1583,139103590449316),(1584,32988368936977),(1585,122060220211335),(1586,69826371084375),(1587,1040432130579177619),(1588,2576128491667288936085707345477676),(1589,126454105686044),(1590,139104932520105),(1591,13288669317),(1592,8486529194685113376822),(1595,963860487056687190),(1596,262463237744553761983627837444),(1597,8412679160296561352741),(1599,130855843766437),(1600,262460819745340580137078677510),(1601,136905774579814),(1602,1008926177124515936),(1603,140754468847821),(1604,262474421489161483201370275844),(1605,14905446623357140467741),(1606,563003286044213277),(1607,4686017983609291030598),(1608,4058752127205888016406),(1609,123155571064928),(1610,262472305979671133941301526556),(1611,103915929854108),(1612,846777347407683748),(1613,119687567288493311217205314),(1614,1648378493358686257),(1615,391847256133115929),(1617,5756041750219114078261),(1618,76473007717332334281031812),(1619,572025878663061566),(1620,1463728156904374316),(1621,855785096552431751),(1623,74356870835014338048475289),(1624,463904850171043881),(1625,6715317484645489082421),(1626,828750302635253896),(1627,1819512527802261548),(1628,4464575966839121977352),(1629,981897982156128310),(1630,4685972946511357853718),(1631,7674566190327542120583),(1632,1135026966690889852),(1633,1008890435613417525),(1634,69827377856604),(1635,1135030815786934396),(1636,1035947774888738918),(1637,616566079173800146065191190732),(1638,123708212846745),(1639,725163659089125429),(1640,125909249400996),(1641,125909249401001),(1643,981897982156013608),(1645,1013431975908999325),(1646,896324638614970502),(1647,68726725247029),(1648,67623992074276),(1649,1819512527668027438),(1650,756690507694317608),(1651,563000534983155748),(1652,702640708921819161),(1653,88520954478620),(1654,88520953921552),(1656,3246771085906328821767),(1659,105015642783906),(1660,981897982155915292),(1661,140753462108336),(1662,55528894382125),(1663,8412724196293506203701),(1664,1040432131384615062),(1665,105015642824869),(1666,810730955048255540),(1667,855785096552456327),(1668,1008906931979452512),(1671,76471605571119701638324386),(1672,110621398517228526578942012),(1673,9335065933273747808416),(1674,69827176136751),(1675,810733705035440260),(1676,1116993323036344440),(1677,6752210975541687255068),(1678,136904298651817),(1679,1139534415548121233),(1680,1117016417612955768),(1681,1139548160047980764),(1682,84122774044726),(1683,6235688627930359955582),(1684,1008885487810912285),(1685,16980582584),(1686,15369609380),(1688,9335065932723052249140),(1689,1035945575193837702),(1690,454896551404675113),(1691,129757741392005),(1692,135805055565988),(1694,1040432131183337622),(1695,136904298537113),(1696,140754199847065),(1697,3837377655635714449413),(1698,10773348928149529100292),(1699,314468808947960346194156240900),(1700,34088014839825),(1701,396334361072508933),(1702,8523220015354763034774),(1704,14765744324),(1705,16980336836),(1706,16980418723),(1707,1139537160501665897),(1708,486445391383273513),(1709,436897545118228497),(1711,77379554481075717401919542),(1712,15503843494),(1713,62870636653088118829883534),(1714,1121497474365390900),(1717,8412526037911579992116),(1719,396339309143334929),(1720,3579064714899308650521),(1724,122105418752055242976919581),(1726,981899631423553588),(1727,69823015346208),(1728,9445872513349582225576),(1729,1008892084880678937),(1731,314473646016437503046470615084),(1732,140752589652175),(1734,48380189483016),(1735,48381263290385),(1736,262463237855265752722788368388),(1738,819740898182479925),(1739,633901773896041289189075361833),(1740,122406949266701350246334468),(1741,2150158270771006118239079124811820),(1743,136904298971296),(1744,139104932405401),(1745,136901546721404),(1746,1153060607929049296),(1748,626466878998967003452074639517),(1749,6789108968388379574326),(1750,1121498023382663192),(1752,1130507972356915350),(1753,98959536390168),(1754,114362498097287),(1755,48380457984022),(1756,85772108308513),(1758,1076416942568824873),(1759,9445746397716005126301),(1760,1117019159478968419),(1761,633900261816956547207403905144),(1765,633901773084934047934401052772),(1770,1035953267077488745),(1771,8486529193585601749044),(1774,8486529178192438960152),(1775,1035953269560516713),(1776,124809201172684),(1777,1153060608063275196),(1778,67706524164762253950115869),(1779,3557064723),(1780,37480722140568683440119854),(1781,139104933036257),(1783,396364598112100371),(1786,32040260759361126771572742),(1787,139104731029624),(1789,14905541226988136923168),(1790,1139532215585407016),(1793,127005875118215),(1795,15369781381),(1796,16980385945),(1799,6678288874762198769689),(1802,13893157000),(1803,1107986675685154966),(1804,1139533865859792992),(1805,140754468741327),(1806,77380587521269540861673628),(1807,1153045214564942029),(1808,65894242622850078675615876),(1809,9445872497403442348194),(1810,8781650092566125265031),(1811,122106193731488467680346156),(1812,17614319611137471145937248689284505606),(1813,17614319673035682072932876009716637702),(1814,2251609936497372893390938084573223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725057 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb2082c6db0f7d 0xb7c35e4107824e 0x1a8c10586350dd2 0x6443c8420b904e) (w 0xa660158cc2845b 0x85c1e189910779 0x51c649818f199e 0xac08b83350116)) (q (w 0xd40158299109a 0xac00087b10056 0x4fc251828a806b 0xc4670480348517) (w 0xa2e29786b30515 0xa2a1c8c0f50ef1 0x387201ac0350622 0x349a188c6b31672))) (q (q (w 0xac44e43b381ba 0xe8c51586ba876b 0x1e421dfc4ed0206 0x286c67184a718c2) (w 0x3f41f486c50822 0x13b426984d11512 0x10661d2889510c2 0x290c47883ed0415)) (q (w 0x162443084190d4a 0x3c43e8420b877e 0x20c1f0820b11ce 0x38a2105c229004a) (w 0x23c435383ed0c5a 0x10661d2839f1486 0x135c2688a891c55 0x64c311441d8b5a)))) (q (q (q (w 0x31407086c50fa2 0x188c1ae44f790c2 0x85c4698791033a 0x342443084f70ef6) (w 0xfa44268861031a 0x106420e85b307da 0x22541df839f074a 0x13de2c484ed0452)) (q (w 0x23c41f68b251901 0xe941cf86a51486 0x341c071877a8a2f 0x1e4228fc32f01ea) (w 0x13dc03180891b1a 0x22541df85170416 0x147c41b822909da 0xac1df884d0736))) (q (q (w 0x2a2407e8c788417 0x277c4ac85ff19fa 0x13de27686ad1612 0x145e247849b002d) (w 0x13da2aac19317ad 0x109a27bc9df1872 0x67400e8491087a 0x234c03087910152)) (q (w 0x225443084ed07d2 0xfdc2478e248923 0x1ba4384843d190a 0x12444788c190bf6) (w 0x15042a7854d1672 0xfc03d821709ee 0x3c468480e10ef6 0x218411485550fa2))))) (q (q (q (q (w 0xefc4268589112a 0x343a105c20b0056 0x12463fc851f075e 0x2134248820b106d) (w 0xac44883b5077e 0x4fc2518a8e8417 0xd410586b31c36 0x33f46a3451f8002)) (q (w 0x155626988db095e 0x155407e86c50319 0x106420e85b307da 0x162427683bf161e) (w 0x19c31183a5073e 0x23d41538541031e 0x13da0c6c58909da 0x133409b4419961e))) (q (q (w 0x280433382f50c6a 0x2bd41b383690d36 0x162427683c1077a 0x127c1888c5c85eb) (w 0x6745ca8d130b02 0x153c2a682f5031e 0x1acc29784190a82 0x150403342f585e6)) (q (w 0xbd2188c4a30af6 0x14bc3598311031a 0x24fc53f418d89da 0x36242ac832f0876) (w 0x3e44ab88d91abe 0x7ac09f84a311ea 0x7ae1cd86b30a5e 0xf042fd82bf19f5)))) (q (q (q (w 0xa9c2a0818f0d5a 0x8a40c681eb11ea 0x410586b30a5e 0x63601a851f077e) (w 0x4fc2518d891b95 0x6340f5c6b30a5e 0xd601a80010416 0xd448985c503d5)) (q (w 0xfb426b40358056 0x12bc627418d8202 0x82e267875e83d7 0x12627681930091) (w 0x355429781e51a45 0x131406487b083cb 0x32601a80010056 0x3240f2c6b303c9))) (q (q (w 0x532064c0350002 0x34dc2ce85a51a12 0xac1df889c829b 0xebc2f5814c85eb) (w 0xbd442683df1b52 0x8a402487d10a7a 0x53601587f90b22 0xefc17ac4911099)) (q (w 0xac0a68837113a 0xc461258416829b 0xd406481e50299 0x4046fa40018002) (w 0x15646644035874a 0x23d409f8d890193 0xac449852f0d66 0x3a43e8414d8002)))))) (q (q (q (q (q (w 0x33fc1dfc37703cb 0x1066077802b106e 0xe7c20ec36b0779 0x36dc2ed8d988923) (w 0x1a7c57084911af2 0x207c44a88610326 0x10643d884ed076a 0x106404c81f50056)) (q (w 0x23221dac02b029a 0xcd463385c101da 0xa6442644198ff2 0x53404c88370832) (w 0x379214cc02b076a 0xac1da82f50056 0xac14c81f50532 0x7d4704809883eb))) (q (q (w 0x38240fa4299829a 0x2c12145c1f50516 0x1ac52986c51af2 0x2c2409e85db00c6) (w 0x77434f81eb1246 0x150414584ed01ce 0x23d4251813f031e 0x53401586b3054e)) (q (w 0x39e0fa82990a5e 0x1f7a083c21f020d 0x63c0ce87810e32 0x13b408183871b6e) (w 0xa2e34f86f683bb 0x18d40c984910dea 0x1a7407986670f96 0x177c1408553132e)))) (q (q (q (w 0x164c2cb80671a7a 0xc341748bd101f2 0x109440c886509da 0x341e383cd0836) (w 0x1fc421083cb10da 0xac0738165000e 0xbcc0fa852f029a 0x128c0c3402b8532)) (q (w 0x3bc3d180678d66 0x5dc68040e78a5e 0x14bc35980670fd6 0x39c07981dd00cf) (w 0x14bc0a682990056 0xff43ab402b83ea 0x181c31282ad0b7a 0x2fec35984a31c46))) (q (q (w 0x40c03341778a5e 0x1acc153818f026e 0x5dc07384ed0a5e 0x5340fa802b0532) (w 0xac5d5814c8057 0x19e1bb82f68057 0x39e16586c30dfd 0x5360cd81a30f01)) (q (w 0x5de41683a3102d 0x61e33883a70d55 0x20f20eec5c90b5d 0x12cc26e41f59686) (w 0x248c09588468533 0x31fa156c853110e 0x994214849b0c1a 0xe1e2ef8b4285eb))))) (q (q (q (q (w 0xbe21dac6b51135 0x15f21e5c2db1092 0x125220cc5590a42 0x11dc2be441b8abe) (w 0x21ac45344778abe 0x18bc26844919136 0x9d224acb3d08c2 0x6143ff836105a6)) (q (w 0x124c5028139014e 0x148c47a43618366 0x7140e3864a899b 0x13de02f832c899f) (w 0x1fda28fc5570999 0xfcc26e45538056 0x16062ad8a628aab 0x15522c9c0df0d51))) (q (q (w 0x195c61645558ab6 0x16a61ef85a48b37 0x282c4b684ff09f5 0x4b409283ce8b57) (w 0x75e0eb85948b6f 0x17061be836d18d1 0x176e326858d0b71 0x1904333845b09c1)) (q (w 0x664574445b8c6e 0x110428784268c07 0x19a412d8549101a 0x1bf437987130756) (w 0x16ca1d5c4ef0342 0x2a2409d8043008a 0x17ec354875e8087 0x146407980228c13)))) (q (q (q (w 0x18ae4bd87848c47 0x25ea320c5590999 0xe1c2d24667833a 0xbf417c81c90c5a) (w 0x1fc464468386f2 0xcd410c825518a2 0x71c2df468b98ce 0x194c1fc868f8386)) (q (w 0xac41a46d78fee 0x1b8635a89bc8db3 0x1b9e16d83791329 0x73457b827d0465) (w 0x1c361d186a88e07 0x5400f83a30c11 0x385a304c6690036 0x1dc432883391a4a))) (q (q (w 0xce600d8015003e 0x1abc3a886e7101d 0x5400f86651282 0x32c43a846e78036) (w 0x5400f86e70682 0x204c19c83a30036 0x5400d80ef0efa 0x182440746e7803e)) (q (w 0x19342dd88131bee 0x20040e181c71016 0xce640586e70672 0x203c1bc81551025) (w 0x1ff42cf85df0bd6 0x1df40e381c10672 0x7c00a801b01de 0xcd44ae43398f46))))))) (q (q (q (q (q (q (w 0x133e25984ce8c13 0x3252373ca6111c1 0x23cc2a847138896 0x1c661d188d68e2f) (w 0x2502391c3a30ee1 0xb6c3f18771066a 0x6c00a801f03a2 0x1df43aa82f905fa)) (q (w 0x70443980ef12fe 0x7c015880f038e 0x1f9a39ec01b002a 0x1cf43d1473f81de) (w 0x18243f143398672 0x258c17e877103a2 0x21cc00d8015003e 0x6c00f80150ec6))) (q (q (w 0x195c4b187708c13 0x1cf600d8015003e 0x5400f83f31365 0x158c21d47418036) (w 0x133c33a874109ba 0x3a401183770e7a 0x12cc304880f181e 0x6c00f80150ec6)) (q (w 0x133c4bf87fc899f 0x133e39f81c70382 0x71c0e085eb0b45 0x18262fe87168b47) (w 0x133a38bc4651249 0x25fa19cc7a30672 0x287a267c1c70382 0x2c0c3b8473d8a5a)))) (q (q (q (w 0x540e2801f0746 0x1cfe1cd81c30036 0x57a3a0cb050fcd 0x2cd42d7474d874e) (w 0x3cc1cb474f8b62 0x1f9c13882670402 0xde41bf87408403 0x14842bf47418036)) (q (w 0x1dae20d843a8ebb 0x130a1cac4a50729 0x146458247738a62 0xade32682b68f1b) (w 0x2fa408980ed07a9 0x1e4e322863909c2 0x1e5e06d80eb0ec5 0x1e8e088811b0ec5))) (q (q (w 0x31e2c48827018d 0x26523e6c075197d 0x3bc3df47ef9302 0xa4450a47f1800a) (w 0x21123fbc265050a 0x13ac09b47fd860e 0x297444748018206 0x2004490885a900b)) (q (w 0x1b6c3fe87bf100a 0x1b6c3df81a11186 0x1ff60c98ae28db7 0x1b6c44e83071459) (w 0x83a36dc8c3108a 0xe40fb820f87be 0x211e1c182fc900b 0x88a424c4eb1ae1))))) (q (q (q (q (w 0x339a42ac7df06ee 0x215429e88c506f2 0xbcc402850d0392 0x2e406e83e690ab) (w 0xde44ce40b98356 0x145e28b841687cf 0x3b408783b3028d 0xf9c42d410f835a)) (q (w 0x368446243b396b2 0x215446181c90766 0x217e1638cb68767 0xbcc1ef87f703f1) (w 0x3dc2948a9890cb 0x105c00c83f7089e 0x21942618d330826 0x1934332824b0072))) (q (q (w 0x1974179863b0c9e 0x48c094875e90cb 0x21ee2b08a9890db 0x1f7c10b80e10ebd) (w 0xbf416c83770652 0x724328833705f6 0x26741bc838c85f7 0x216c24482fa912f)) (q (w 0x219401c81c9112e 0x230c36d88550766 0x2a41fb806085f7 0x2a6443684e480c3) (w 0x2a62598c250a42 0x6541378711026d 0x1c5442d426f89de 0x41406e89170ebe)))) (q (q (q (w 0xe425981c90f7e 0x14e41c188c48767 0x33c07085ab0fbe 0x216c32b87150ebe) (w 0x12cc40982fd122e 0x1d7c1fd826e8b57 0x211407980e30fbe 0xecc054889d0b56)) (q (w 0x5a41ef82fb0392 0x14a43ef426f8072 0x16ae0928a9c8767 0x1b6e29d8529002d) (w 0x1314002803903ed 0x4643df4711905a 0xffc50447118e22 0x12cc61248558ca6))) (q (q (w 0x21944f28a9890cb 0x12cc388889d10aa 0x130c1eb8bd28e23 0x72405488a90966) (w 0xe438888b3105a 0x1c4600287be8153 0x7da44bc4c50fe1 0x227401c8c530e22)) (q (w 0x2a641684c50152 0x20b426287f103ed 0x1002388c03904de 0x38c54c875f0ab6) (w 0x7dc261852d0a42 0x2a82200c4b30072 0x24342ad8557184a 0x7dc25980e30ebe)))))) (q (q (q (q (q (w 0x1c4444e8401007a 0x1c3a054c26f0152 0x72448088b31baa 0x10061eb88a90966) (w 0xf6200803d10d9 0x30e05e81790185 0xf6137803d05f5 0x5e6277819f0279)) (q (w 0x100620684a3113a 0x1c46132895118fd 0x102438880e303f1 0x1e743af840107f2) (w 0x22c044807b0f7e 0x1fda200c0630062 0x1d7c07181f90d6e 0x2a646a980390cb2))) (q (q (w 0xfcc1fc83fb0936 0x1004209841716fe 0xbec13780a9007a 0xa0c13e83c2807b) (w 0x72448b88448153 0xbec01e888f1c1e 0x100637e8b7284df 0x1d5a388c37f15c5)) (q (w 0x128c5bf840d00f6 0x1c441e147f19026 0x341c3c64711857e 0x189c242857319ee) (w 0x227435b81a10e22 0x231432c88130fe2 0xcbc44784ed0056 0x38c1054627908a)))) (q (q (q (w 0x189a105c32f1026 0x189e318859707ae 0x189c6ea84891745 0x211419781e103ce) (w 0x189e2c882d90392 0x1c040808cf10595 0xa7437d86f30d8a 0xbf2388c3c3077a)) (q (w 0x20b4313878d86f2 0x223c01588c50392 0x1fc61bc896a8c4f 0xf6415083551951) (w 0x1fde11983bb0e3a 0x1c6c36182e50d71 0x1ff409e42e587b2 0x21f445e82e500d6))) (q (q (w 0xf444784ed046a 0x211431982fb0392 0x165c45e87f70582 0x23142e587f10c62) (w 0xbec01e888f0056 0x1c84553406b8392 0x1ae61dc86d3027a 0x3f40f58725107d)) (q (w 0xb94173871b03fe 0x1ae4119871d07b2 0x8d43f8806b06da 0x178431385cb0b2e) (w 0x72443e88bd0bc6 0x223c276802b118a 0x9bc42d82fb007a 0x1ae2ef86330c62))))) (q (q (q (q (w 0xf041bc87fd1089 0xa8414642358776 0x22f4119823506aa 0x8a40b642338392) (w 0x4e404d8a9882db 0xebc24484f1014a 0x9d43ef851d0952 0x7bc0c78193113a)) (q (w 0x21141de8abb03da 0xb74557836d06aa 0x1da43618747069a 0x22f440985e70ec2) (w 0xf4447802b118a 0x22a4137885b05f6 0x1d9c26a40a580d6 0xf7c25380fd03d6))) (q (q (w 0x1bdc1bc83b90dea 0x2942258aaf0d12 0x8cc16482c10f3a 0x13b401588c5117a) (w 0x18b4137803d111e 0x1ac454816d0c66 0x2272052c2fb0bbe 0x8e40d0806310d6)) (q (w 0x5b405282c50152 0x22a42ef82fb0392 0x1e3442240a580d6 0x22a4052882d03d2) (w 0xac46281c900d6 0x1ae17d803d111e 0x2961bf8ae31089 0x18b403586871686)))) (q (q (q (w 0xf4447802b118a 0x2c1c052406b85f6 0xac46281c900d6 0x29617d803d111e) (w 0x211405287fd0785 0x23140e4806b160e 0xbec01e888f0056 0x1ac5838764814b)) (q (w 0x223c01588c50392 0x24a09cc2fb007a 0x332049c9c10da2 0x200c04980fd095e) (w 0x2abc49383570896 0xb241628ae1051a 0xa7443e88bd105a 0x23141bf8193077a))) (q (q (w 0x82a049c02b09da 0x1f7c04981e103ce 0x2c1c42280a50272 0x724137885b00d6) (w 0xf4447802b118a 0x24e082806b85f6 0x18b414680a90d0d 0x22f40498b0705ba)) (q (w 0xef41e1829d0392 0xf4447802b118a 0xac462837f05f6 0x24e17d803d111e) (w 0x1ac0e483e70209 0xf4447802b118a 0x1d7a01ec09305f6 0x24aa049c0dd00f2)))))))) (q (q (q (q (q (q (q (w 0xf603587bf007a 0x1ac052c0e90f7d 0x7c40518b30819b 0x374077875f006e) (w 0x65c3ce80870072 0x1ac3df80cd0fbe 0x59a01bc03d031e 0xa3c05081f908a6)) (q (w 0xe4123833b0172 0x1e7444e8085021e 0x3a43ef81970336 0x1ac3df803d006e) (w 0xdfc0cb83c2806f 0x1ae2b083e4807b 0x211205cc3f91659 0x13ac3df80ef13ee))) (q (q (w 0x198c328891d10b6 0x37424040cd9b46 0x21ea087c4b30e2a 0x2c546da8935091e) (w 0x22c06e875f07f6 0xf845df8a108273 0x22c12a81390022 0x126c54c4139821e)) (q (w 0x130c20784ff091e 0xf7c62188a882db 0xfec16d84df02da 0x216c06e875f020a) (w 0x1efc2598c53021e 0x43e06e875e820b 0x20b407680930209 0x13a43df888f0272)))) (q (q (q (w 0xdc06688c309de 0x105c30a865c8127 0x345c277802f1186 0x13743c987570f7e) (w 0x13fc29484e117d2 0x34b440989451532 0x191426185a50c72 0x3361ef803712fe)) (q (w 0x19740a28615082d 0x13a427588c30f7e 0x18e42d280cd111e 0xdc049897f07be) (w 0xb245dc892a819b 0x105c082c4a70f3a 0xcfc4228341105a 0x1efc04984e91186))) (q (q (w 0x414416413989d6 0x230c19f88450682 0x13ac3df809309d2 0x22cc1fe810e820b) (w 0xf8408284151766 0x334454813907ae 0xcfc4228341105a 0x1efc27488c30126)) (q (w 0x13ac3df814509d6 0xf5c5d941058126 0x17ec1f488f0821f 0x2fcc3c688c48273) (w 0x41444784ef1186 0x5b606688a903a2 0x5b43df8ae71255 0xb5a0b6c0cd1152))))) (q (q (q (q (w 0x5b44168093066a 0x7be4fb885a83db 0x230c5f98a5f118a 0x20b40f687bf09de) (w 0x5b6082888f02da 0xcec46184ef0f7d 0x225c41641ed867a 0x223c0b6884503da)) (q (w 0x24e04980cd020a 0xbf2066c6af1b01 0xf42082c27b04f2 0x35fa0b6c03901a6) (w 0x10cc29f41ed86fe 0xfcc00b420b8852 0x113c555423389f6 0x245211ac4ff08e6))) (q (q (w 0x148455542398a32 0x15fc137c493048f 0x6b439e88d90b06 0x192448142a18d6a) (w 0x44e089877c85af 0x44a172cbf31085 0xafc5904113823a 0x149c555848f11a2)) (q (w 0x66c6bf83670d36 0x3a453887c70bf6 0x211431b863b1522 0xa8441b86af0cba) (w 0xb9e32c88f91086 0x25b42b0823309c5 0xbee09584b3181e 0xd0c1aac65111b9)))) (q (q (q (w 0xb9c41c43579086 0x25e4421883b019a 0x210a066c3570262 0x210c69580cd13ce) (w 0x2a4446c88f4819b 0x1ac4297865d0c76 0x2d6c3d342e79086 0x297c41788451b42)) (q (w 0x33442182e5106a 0x3da066c2e7106e 0x127c55542e58022 0x36f44da42e78926) (w 0x2b6c4174357984a 0xf662018b36875f 0x2e44f283db1555 0x91a05cc4b310aa))) (q (q (w 0x375c0b48945184a 0x192a05cc4b30172 0x34c27082478a0a 0x17b45ae4453819e) (w 0xfe411a840c8903 0x341426f4489941e 0x104c11a808300f6 0x13bc2b944fb881a)) (q (w 0x3742cbc7a70a0b 0x165a313c1690a1a 0x664313843701da 0x1e2455585290f8e) (w 0x1f9c24284a70936 0x13ec1fd89450a1a 0x1e2227dc3df02d2 0x18c04487a702f2)))))) (q (q (q (q (q (w 0xf7c27d841702ce 0x122441d85c9102a 0x4ea0b3c3df02d2 0x1e9c3c484ef033e) (w 0x29dc031808b0112 0x5e6259890101f2 0x2aaa089c0ed0225 0x126c23984898ac2)) (q (w 0x375c6b58a0f02f2 0x2e441b416782ce 0xafc31040b982ce 0x5e62478bec82cf) (w 0x15ca137c44f04dd 0x121425387890332 0x9bc41b84e90a1a 0x14a43e380b9106a))) (q (q (w 0x5d227dc44f1afa 0x66c3e345978232 0x68c3c446278a52 0x15cc3138aab092e) (w 0x20dc227850d090a 0x283c41a46278946 0x128c41b862709d2 0x113c6be4627846a)) (q (w 0x37407684368d73 0x1ae635c87e707f6 0x20d435c811309bd 0x8d427784e90f4e) (w 0x9be13788368d73 0xdb450946b98d72 0x167441c88f10bc2 0x238466285df0506)))) (q (q (q (w 0x20c40ba88450c72 0x8cc203811909e2 0x8d422783e90fce 0x143427d86271076) (w 0x8d421781791086 0x8d60cf857282f3 0x129c2518789106e 0x143424281790f4e)) (q (w 0x9ac13741798d72 0x1ae40bc8835108a 0x29820bcc50d090a 0x211428688e10a52) (w 0x5e60bc8841019a 0xa62135c64f0b2d 0x5e46be426f8c9e 0x301c4174179889e))) (q (q (w 0xf6c2444407908a 0x44c26f84730986 0x20da089c4b302f2 0x111c21f856d0ff6) (w 0x210c06688410db2 0x158c555442f87ae 0x48c3be443f8ac2 0x210405c86d88913)) (q (w 0x2fb205cc67d019a 0x210436c8169128a 0x2d4227dc67d019a 0x303c36c45978102) (w 0x189e33e80cd1082 0x1ae607680dd0ef9 0x268c368cc0f0465 0x33442086d90fce))))) (q (q (q (q (w 0x34c42bd46d38cfa 0x1c9641b881b0946 0x1e9a3b2ccdd1295 0x33442084ef0d72) (w 0x1d9411946b98cfa 0x1f9c2598c0f0986 0x33442086d907f6 0x15045f687658cfa)) (q (w 0x33442086d907e6 0xfec35c47678cfa 0x19f406688410db2 0x15bc28687648d73) (w 0xfcc39281990d72 0x19f406688410db2 0x664607843e8333 0x1b6436987c70ece))) (q (q (w 0x1e2433e80cd1082 0xeb41768b028333 0x1f9c16782d304ea 0x4ac0ba42d38cae) (w 0x33442086d90cae 0x2a2c41786d10cfa 0xfa442287e7102a 0x1b641fc883b0172)) (q (w 0x1b4633e80cd1082 0x224310874904a5 0x17ec0fd86d105aa 0xfa405c88f10b66) (w 0x1b641fc883b0b12 0x20e433e80cd1082 0x1b460cc84a709f6 0x22416a8a6b04a5)))) (q (q (q (w 0x1b4c0fd8a488da7 0x22420b83d70b12 0xfa427d88390172 0x66425383f91076) (w 0x19f406688410db2 0x1b442ae88368da7 0x19f406688410db2 0x80c169882e8e4b)) (q (w 0x2e416782250b66 0x20ec2c483fb07d2 0x33442086d907f2 0x66427d88390cfa) (w 0x284a167c6d3102a 0x8cc0e6842f09e2 0x177c2f88bb115fe 0x77458485fb0c42))) (q (q (w 0x1c9435c82cf108a 0xfa405c87e71062 0x1b641fc883b0b12 0x20e433e80cd1082) (w 0x15040cc84a709f6 0x2e636988150da2 0x66626f8a9f0911 0x210436c80b90ac2)) (q (w 0x12e45be867d019a 0x19f406688410db2 0x7363138aab17da 0x123c05c8b2b0331) (w 0x33442086d9039a 0x210436c85630cfa 0x2e60e6867d019a 0x32fa0ccc4750d55))))))) (q (q (q (q (q (q (w 0x2e4421407180e2 0x7762018bb4839b 0x195c17781250651 0x130c29d80f6859f) (w 0x6426f843f07b6 0x4a425983fb0022 0x103c1ed843e85a7 0x1e408e811309be)) (q (w 0x1df4089c3fb05a6 0x2452169c0ed01ba 0x266c3e3440395ae 0x12cc1ed84c30a76) (w 0x296c35a88370cd2 0x3c42e9442f819a 0x10be217843e88eb 0x105a21fc7e70465))) (q (q (w 0x2df401d802f02f2 0x2fc451884751a2e 0xee16984b3085e 0x2fc451880cf07a1) (w 0x14b4555417984de 0xc641708e2c84df 0x151460a8a51062a 0x209c354442f8e8a)) (q (w 0x179c2c489ce8913 0x2944398883b1426 0x30543b480fb0ca6 0x2ae421784e10e16) (w 0x1d1414185410a8a 0x131441e8831198a 0xa0e16987a70966 0x1f1c089c11308e9)))) (q (q (q (w 0x238227dc519085f 0x2baa141c4fb0506 0xdf449245d389de 0x1aac59782a91826) (w 0x13ec2e945e78cd2 0x20bc32b84e10a82 0x1e9c21e84b30506 0xec420883705a6)) (q (w 0x1f1c0ee847489f7 0x96c2ee81951076 0x13bc259866909f6 0x210441b82d30f4e) (w 0x12cc61281cd0076 0x1f1c094847489f7 0x11d616987a7032a 0x4da2e9c5190ba5))) (q (q (w 0x219441b84ef08ea 0xb4c3d384fb01f2 0x275a23ac03b1082 0x6417244fb8a52) (w 0x3314221828285cb 0x15bc5c088430a96 0x10fc219850d17da 0x12cc2708657105e)) (q (w 0x65409b80f909be 0x210427781130f8e 0xb4c3d384750076 0x130c66e850a8507) (w 0x18dc21f82830a97 0x12cc3f384df09c2 0x65409b80f908ea 0x21043d384ef0f8e))))) (q (q (q (q (w 0xb4c08982e50076 0x15042e981cc8507 0x1e9c08987c70506 0xee01d884105a6) (w 0x44e2ab855b1555 0x13942468b2b1a2d 0xb4c3f38aab0466 0x55c23a803b106e)) (q (w 0xef41d183ae839b 0x44c2be818f06fe 0x20dc0e6852108ea 0x128c05c88430076) (w 0xee217803b106e 0xf02089c3a31575 0x2df40bc41cd84f6 0x148413742838966))) (q (q (w 0xebe01d884484df 0x2f0a217c3a30b99 0x1fca21fc3e10b6e 0x31e223ac07907fa) (w 0x17362c48af50086 0x174e41583410f79 0x15c222fc45f0929 0xaba24ac5491022)) (q (w 0x245a157c35b050e 0x1f321adc13d0052 0x15646604627893a 0xb2411b46b99726) (w 0x1e6c03685c70406 0x20ac07781af0f7a 0x22c4494891110b2 0x223211bc579137a)))) (q (q (q (w 0x296c2e988c50166 0x20ac60d866510b2 0x15e411b884315ce 0x21e211bc5310fba) (w 0xff45ea46d18056 0xae419646d38caa 0xae632a821d063e 0x167c22b8b9d0041)) (q (w 0x33c52283070b42 0x12dc325867906c6 0xc7e174858d0caa 0x163410e8b5704e9) (w 0x33421b1c31f003e 0xae41948275060e 0xc7c00f82e9019e 0xae632a858d06c6))) (q (q (w 0x70c10f83e307a1 0x163432a85bb0b72 0x1844206431f8572 0xf8c1ef83d10b3a) (w 0x1634267831f0da6 0x64c58542b98572 0xd8e29c869c863f 0x1672083c655020d)) (q (w 0x14a417243e387ca 0xd2a1f2c4b50986 0x1686196832305d2 0xa7c23584f31311) (w 0x2a8c1dd86ab0d52 0x19a45a1844b0cfa 0x10c2308c37911c2 0x335a385c0dd01da)))))) (q (q (q (q (q (w 0xe12392c5210a5a 0x20cc40f882d09d2 0x5844148bc3103a 0x24da398c7a5135e) (w 0xc8c12b874985da 0x1a2c19a808b1746 0x129c017808c8d17 0xe423b2c40d0826)) (q (w 0xb2401e439181c6 0x5fc0c0850a8ecf 0x191422684c1020e 0x16f4209863f0c8e) (w 0x87c1fe86d31b6a 0x10620bfc47500f2 0x65c3c24181835a 0x20404380dd0046))) (q (q (w 0x66c5268c8488eb 0x8c1e8842b086e 0x11d406e80ed0e16 0xf3c209447581d2) (w 0x3b406e870b87a2 0x18aa3b4c1310672 0x21cc23a80dd01da 0x4c419c811702fe)) (q (w 0x11d4043876888eb 0x1a2a0bfc11702fe 0x87c4d744758432 0x45c0bf84750e62) (w 0x24920bfc1310672 0xef4346829d0886 0x11d65678aaf0786 0x10a6214842d0ac9)))) (q (q (q (w 0x18ae57088031381 0x1a1c688844b12f9 0x1a24279866911c2 0x2944465846b0cd2) (w 0x29245dd88f08d17 0x327454b88068e63 0xeec13e86868ed3 0xaa4597478986fa)) (q (w 0x14b443847939196 0xad411047cd8a42 0x1fce2978e18856b 0x264a000c5a70001) (w 0x47c3d147f78c9e 0x1ff62ae8ada8f47 0x9aa0b6c1c102d9 0x3bc1c8426b8ac2))) (q (q (w 0x16e632685b88723 0x13ea1cac1af0729 0x174422244fb896a 0x1c0e2e38702888b) (w 0xc5a1b0c55f06c1 0x1714021431789d6 0x179e58785e68087 0x173223acaa508e9)) (q (w 0x171445345cd8b8a 0x173c0fa48079162 0x12061ee848083eb 0x149629285591b7d) (w 0x26d2408c37d18c1 0x124c241481b92a6 0x5260a484fc8927 0xe040aa82811339))))) (q (q (q (q (w 0x20ce1328a3c89fb 0xf441e9859b0ee1 0x19ac27986888b37 0x215613c8594907f) (w 0x2dba313c09b0c4d 0xcf447b487b8d66 0x14dc0d88d1e912f 0x6f4064857e9143)) (q (w 0xac45786b10a6e 0x123466440c9910a 0x2ccc0648575099a 0x221401588af0d62) (w 0x3240d485848193 0xac45785370d62 0x387c2ae80c9910a 0x160466441bd8a6e))) (q (q (w 0x32429b851f037a 0x119443740c98d66 0x118c2308b2e837b 0xbb4669827488c7) (w 0xe2c5e044cd8c8e 0x600087dc8a6f 0x1d722bac02b1055 0x6b4663857f8ab2)) (q (w 0x2cc2ae888c8b03 0x21be12284148ebb 0x11fc2fc82650c19 0x19cc12689b516e2) (w 0x309425189bd149a 0x210a339c65d0c76 0x25fa3aec7bd0eba 0x8dc45384910496)))) (q (q (q (w 0x23143ae8d9f11ea 0xcf41a0865d0c72 0xed4516833710b2 0x330211bc82b0ace) (w 0x160c2ac855f0a5a 0xed40d685810b0a 0xe8c21c45818ace 0x26f446288b10b0b)) (q (w 0x1ef42b38103076a 0x223211bc2370b02 0x197211bc23717f2 0x21643288567076a) (w 0x14845b64237846e 0xba44ad4581896a 0x322c54386c48ebb 0xb2a45fc19315c2))) (q (q (w 0x1bfc463c13d00d2 0x241c36186c51193 0x3fc07d8b21152e 0x44c5c2836b06f6) (w 0x36421bdc4ef0342 0x2336186800706b6 0x2e1407f88bf06f5 0xdee186800709de)) (q (w 0x83437887751939 0xd4430f8a73041b 0x1da21a9ca8106a6 0x19a4528836d14e6) (w 0x9ec1a9827b0746 0x2a5c5c280ff119a 0x44c1d18a791642 0xd4e1bd84ef0342))))))))) (q (q (q (q (q (q (q (q (w 0xf0a30fc5c515fd 0x552378c2c506fa 0x1e4a3b4c5e3178a 0xb4c41a48bf8a92) (w 0x233627784e90f4e 0x83a3dcc7b90ee9 0x2c7a107c53101e2 0x27b418a48d187fa)) (q (w 0xfa450e831491a7 0x236e35a85410ce6 0x23ae28685310dcd 0x40c1d188db11ea) (w 0x3594422882f0686 0x33433e865d0ca2 0x1ad415087a70ace 0x236e23d89b48543))) (q (q (w 0xa861508bf91069 0x1e8626188050f41 0x20d41508407106d 0x201652f80cd075e) (w 0x23be2a484eb15d5 0x96c3978a1b1195 0x20c441e88ef0a1e 0x22ec2758549119e)) (q (w 0xa8441b81a10cd2 0x21141d78835019a 0xf7c56a87a0919f 0x20d42a481a109d6) (w 0x20144678839108a 0x20161508837075e 0xa8441b8161080d 0x20143d383af106a)))) (q (q (q (w 0x14642b940cd819a 0xe8c5d342a18336 0x101e0548154875f 0x11041d5850f0bce) (w 0x22fc12d88cb0ade 0x19a427681a1045e 0x20c418683ab8a92 0x4c404c8843107a)) (q (w 0x201642280cd1082 0xc9c36282ef04c1 0x16841a58a1b043e 0x2db441c8d6b0ed2) (w 0x4c432a8831107a 0x9861cd80cd1082 0x98410c88d50659 0x12ac31780f90202))) (q (q (w 0x22241cd85fb09ae 0x7ac4658b2f037a 0x26442184ed0caa 0x1174137854f0262) (w 0x2982130c0cd1082 0x1784555815509f6 0x150450d872f087a 0x319435482771072)) (q (w 0x181413a84cd165e 0xbb446a89dd0bf6 0x20f43f386430c8e 0x98433486551062) (w 0x4c404c88430432 0x133625584c284ef 0x4843be84d507c2 0xe6c196810701f2))))) (q (q (q (q (w 0x16ec1f485fb0d52 0x13ee10c865510fe 0x1a140ed84470b31 0x1df437185e1004a) (w 0x41c37b8c690242 0xe6c1cf83a5065a 0x22ec32a8831107a 0x298428441db8cd2)) (q (w 0x2df43be45998f8e 0x24f41fe859901c2 0x161c0ed86a90bf6 0x86411484fb0c8a) (w 0x20e445d89c304ee 0x33442084ed04c2 0x26442186690b4e 0x163427d41db8262))) (q (q (w 0x264421866903b6 0x33442084ed0262 0x200c1c441db84ee 0x1f1c530819315c2) (w 0x21042768831107a 0x22ec4e14277819a 0x83c2be88390a82 0x83e25186690352)) (q (w 0xe7c1d284011385 0x64c11581550d12 0x83c3e38a610b32 0x20c441e81db102a) (w 0x26442186690b4e 0x76e41b82610262 0xfd449e82771029 0x181409880991086)))) (q (q (q (w 0x20dc0ed826f0a62 0x20d20edc845100a 0x76e42281db0076 0xb4c36c817f1085) (w 0x76c3d380cd1082 0xbd466681f083b7 0x83e69683dd171a 0x336c2be850d0dcd)) (q (w 0x6a42cc87a684c3 0x232c2a08261035a 0x33442086d91086 0x309446c42618076) (w 0xeac6d9426f99b6 0x323441e8831061a 0x210c46688350a92 0x334420803b0db2))) (q (q (w 0x6a4251826e84ef 0x9be13b88370f8e 0x9f4169cc691b0d 0x16644fd839f074a) (w 0x55c3348831107a 0x238428689088757 0x1b64421826f06fe 0x13ee06688410076)) (q (w 0x6b427d88d9061d 0x144c28d83ab0f4e 0xdfc47081550a1a 0x20ec13b883704de) (w 0x1b64421883503b6 0x211406688410076 0xeae23a857284df 0x103a23ac51906fe)))))) (q (q (q (q (q (w 0x1f9c1f48597097e 0x9bc25a82e7096e 0xe6c130884489f7 0x7ec2ccc32d0b0f) (w 0x165c43588391492 0x12dc324863b0fce 0x20ec27d84b505ce 0x334420826f03b6)) (q (w 0x13ec0768a6489f7 0x12d4173841489f7 0x1e9c27684d507d2 0x12cc41a80f909f6) (w 0x334420826f0956 0x64c07887c685cf 0x18c027813b0efa 0x13b425b80f905ce))) (q (q (w 0x9bc25988350f4e 0xb9e066884109f6 0x44041834b1431 0x1441a589488957) (w 0x1f9c255877d00f6 0x9bc25b81db019a 0xc9a255c2e709f6 0x192431d834b0b0e)) (q (w 0x301417380cd09f6 0x9bc25a84b70efa 0x33410b8598819b 0x192431d877d180a) (w 0xb9c13784b5096e 0x441f08d32819b 0x12cc0ed84ab019a 0x9dc42240cd84de)))) (q (q (q (w 0x1a12066c0cd106e 0x76e28a856d0886 0x20bc01d8c071069 0x210c41b8845019a) (w 0x143c4c4403b8172 0x9be0cd84748173 0xe8c01d84a304c1 0xee42280cd105e)) (q (w 0x1ca066c96f0d75 0x1ce2c6867919a6 0x2c42130c1a919b5 0x3a13bc103197a) (w 0x12ae22882e788e2 0x3a27dc4650b5d 0x271a291c5230a66 0x38c3404447888e))) (q (q (w 0x82607d82088a67 0x19c417083a706b1 0xe9e07c88de86b3 0x15b61fc843f0825) (w 0x1eb22c3c07916a5 0x16661ef897f0072 0x17fc1038a970555 0x1032103c3a90546)) (q (w 0x14644c042a387ee 0x552155cbc70706 0x9942fc45a18706 0x190e14082fc8b77) (w 0x10c2324c0ef0f79 0x110420f4681805e 0x1a160158884883f 0xbea36cc02b1101))))) (q (q (q (q (w 0xac44142fb8cae 0x2ec461b870e8dcf 0xbc628a82f08efb 0x12d432582d905ed) (w 0x167c1f181c900e6 0xde4563860f0c0a 0x1abc35a8859109a 0x1634326833d0076)) (q (w 0x1ce47b89bd0fd6 0x2b1c2fd87e110b5 0x2164425858d109a 0x32ea17bc9bd0d6a) (w 0x2f8c17b47a79726 0x1ce4de86af00e6 0xbde34f8ce31791 0x25523e3c5611839))) (q (q (w 0x163456389bd0c1e 0x1f9e3168b428c1f 0x305a402c2371135 0xae401d858d070e) (w 0xe1c2f78954870f 0x20142c6889d0cd2 0x183c03986e113ce 0x772039c07314be)) (q (w 0xfc6fa41dd8252 0x17be1be86fc870f 0xea307c7e705f1 0x191448047e7800a) (w 0x20be0ce89b8902b 0x197446e87b1076a 0x129c3c882c902c2 0xf8436548318c9a)))) (q (q (q (w 0x1e42365c8d10ef6 0x1f4407086cb0cce 0x1ec41da837915ce 0x20c40b0865d11ba) (w 0x1cc448884d0c9a 0x207c52f884c876b 0xccc47b43b5876a 0x21341da803b0d97)) (q (w 0x1ea21dac64d17ee 0x20c642587f7000a 0x32ea41acc8d0f91 0xd0a41bc48f0936) (w 0x358412288171062 0x29dc1ed81411976 0xed4039883708de 0x212c5e1864d0cc6))) (q (q (w 0x5064258a0f0ac2 0x10541fa83db1975 0x14415a446f882e 0x18146b08483048a) (w 0x103433183db1976 0xad641b846f0c9a 0x14c3ab81450685 0x38427588348907)) (q (w 0xbc0a283d10f52 0x11bc15a80530cc6 0x216c2a487eb0c9a 0x51641b83b50282) (w 0x86c20a86130b79 0xad61fe834300f6 0x38421b80f301d2 0x197433187eb01e2))))))) (q (q (q (q (q (q (w 0x29544b448318c9a 0x514418c8310f92 0xed433e885b0cd2 0xed433e8830828b) (w 0x1882418c85b0cd2 0x9144db82210b76 0x18146b0846f00a2 0x10a44188565106e)) (q (w 0x159c039864d0cc6 0x504262867d076a 0x279c42c4141828a 0x1b6c5be41418282) (w 0x18141ff85bc828b 0xffe10f83848443 0x1eba237c6cb0281 0x10fc3b245bb82c2))) (q (q (w 0x13141fc83d90dae 0x1934331833702c2 0x199c3c743d98282 0x3c43b183fd1652) (w 0xde442387cf01c2 0x22342dd881d18f6 0xec4de86af00e6 0x1934331833708de)) (q (w 0x5021ecc3d90282 0xed41ec84eb07fe 0x13ac1c2814087ff 0x9d22ddc3b507b2) (w 0x9a404f8365052e 0x186c30a80e101a2 0x18c09e409f894e 0x29d404f841504d3)))) (q (q (q (w 0xf841ed81f7079e 0x35c18e831b0eca 0xffc2dd81c3043a 0x1abc03981a109d6) (w 0xcdc0b0846f137a 0x15240a0864d0cc6 0x1e3204fc3d9076a 0x27c3de87a513f2)) (q (w 0xec3318161066e 0x1abc0a0864d08de 0x1fc4416409f937a 0xccc01d838d14be) (w 0x22a40a0864d0cc6 0x1ce04f89bd00e6 0x14404fc6130829 0x1cc1868a07056e))) (q (q (w 0x20fc23a40d78b1a 0x2efc1f0886c8283 0x282c3af41f79786 0xfe40fb807b0106) (w 0x6d40c441f78c9a 0x62629484ff0a42 0x345c2ac81b50305 0x54c0c480e10a16)) (q (w 0x113c2064153896e 0x67409a418987b6 0x40c03180890f3a 0x7dc44780730f7e) (w 0x1e7210ec64d12ce 0x94c15f882f05aa 0x1efc01d80370732 0x7dc4478099118a))))) (q (q (q (q (w 0x8743268967112e 0x2ac41cd8152852f 0x184c64f80ad1532 0x10540dd848f094e) (w 0x4c00c8297126a 0x223c3df89bd00e6 0xec326896703ee 0x2c72009c21d112e)) (q (w 0x104c1f0870b0c36 0x186c20b40ad882a 0xe64385825307c2 0x204c00980ad07fa) (w 0x4e10e89bd006e 0xc3407180dd0685 0x1cc32686630026 0x1f403a875e815b))) (q (q (w 0x3b407a834282a7 0x227404982a08377 0x6ec38541f7890a 0x876409841307fa) (w 0x123c54c81f70765 0xd0a14bc577118a 0x7dc3ef80e901e6 0xff420a89e7118a)) (q (w 0x4c10e83e10e16 0x1cc186864d0cc6 0x7de3708813015a 0x6ec3228a3507a5) (w 0x198c039830d0986 0x237414b421d8c9a 0x204c205821d089e 0x2b40fb864d137a)))) (q (q (q (w 0x120c206421d8026 0x198c4098073061a 0x8740fb80130c9a 0x223c08181348027) (w 0x13c3df8bc3033a 0x4c1f0875f00f2 0x7dc03181530f3a 0x1052009c073015a)) (q (w 0x104c2de80ad889a 0x7de603801282a7 0x3843bc421d80e6 0x1e7c0ee8221028a) (w 0x19a44d8899b03f6 0x8743d784b30026 0x51619e803b00e6 0x8a40a289e70ba5))) (q (q (w 0x1b843d841458682 0x23dc1a08145043b 0x3e40fd8af0828b 0x4a14bcb991362) (w 0x12ea150c0730746 0x264c01d831b85b6 0x207c150821d0c9a 0xea18ec073028a)) (q (w 0x193418e83791326 0x279c402421d843a 0xde418d421d843a 0x876370821c863b) (w 0x2ab21b2c33f11ed 0x7dc10e43998232 0xece3d781f780e6 0xc72038c1ab00e1)))))) (q (q (q (q (q (w 0xd941d943b58746 0x1cc1da801286cb 0x7dc40e83650076 0x20545cb41f7828a) (w 0x1e7a1b2c073061a 0x4c334899b01e6 0xece0fb821d0fee 0x26c03880d90855)) (q (w 0x9ac66b80e50942 0x1e943c387c50442 0xce44d8831d03f6 0xef40d18ba703ee) (w 0xecc01d8379043a 0x4c03981450542 0x1c460187bc80e3 0xc3432f83430b1a))) (q (q (w 0x182a06cc14500e6 0xce406c86750cee 0xd0c3c1821d16d2 0x514039830d0cbe) (w 0x3662c680710f7a 0x269c5ae830308a9 0x197c1a180d90bea 0x1ef40a28073061a)) (q (w 0x1ef4357858d00e2 0x229a06cc0710f66 0x1662072c07113ce 0x3640a2864d1326) (w 0x1f3a06cc0e50b1a 0x3a43ee40e58a7a 0x1cc16d806703ef 0x1ef4077803b03a2)))) (q (q (q (w 0x5144f3882b01b2 0x35c2ed406780e2 0x123460282bc80e3 0x28d420940d78932) (w 0x184c66540d987fa 0x5c71041458936 0x6d415d89a8843b 0x1cc098830d00fa)) (q (w 0x301c3b141b580ce 0x2b1c30381b50eb6 0x4c4039830d025e 0x1f42097c01300ce) (w 0x4bc0dac805175e 0x51420b821d0a76 0xfd44f380130aca 0x12dc25e80d9056e))) (q (q (w 0xc3432284b50966 0x19344de889700e6 0x26ec409412f8a1a 0x1d5c0a2c77b0ec6) (w 0xf42110c3e901c6 0x4a0a2c3e9028a 0x1f441bf82a191c2 0xff411042b7900a)) (q (w 0x3d4033807307f2 0x149c29482b68443 0x339441542bb8a1a 0x1cc18b8012857b) (w 0x2b45df430380ce 0x10d402784ff0b7a 0x20743a88365141e 0x225c0338071000a))))) (q (q (q (q (w 0xc0c32680f5137a 0x1b840718221025e 0x123c00e40718076 0x72097c44f015b) (w 0xf6c028831d9ac2 0xaec097840d082a 0x88407180710ef6 0x1c6370803b01ea)) (q (w 0x1e4400983a3176d 0x207c594806700e6 0x354407a83cf07fa 0x4be44b87f901c6) (w 0x16e027805b02a5 0x191426183db0639 0x54e097864d0b7e 0x14420a89350159))) (q (q (w 0x1dea056c12f02a6 0xff407180ad01ea 0x198c0dd80e30ef6 0x1cc18688970c9a) (w 0x19c1818004815b 0x19c4248072800b 0x15044c68012825f 0x20741b28a0f01f2)) (q (w 0x2f2c00287c5025e 0x225c039830701e6 0x4a002c64d0cc6 0x14056412f8476) (w 0x1601d86e100e2 0x282038c37f0f9d 0x28606080bb0512 0x1f3a056c01d0439)))) (q (q (q (w 0x30644680bb95ae 0x20020a9c1b5062e 0x7b2060c0c10342 0x20143e881b58326) (w 0x1cc1fc80e10182 0x6ee00989e700ce 0x16e42df8245013d 0x1cc18683430376)) (q (w 0x1417980670262 0x27e3268663137a 0x14343098ac7056d 0x105c25a84c301e2) (w 0x514041801707c2 0x26f44f383f907fa 0x1cc1868343013e 0x1934331800505e6))) (q (q (w 0x1c2a0ddc0670262 0x16fc10d824518de 0x27c1a181bb0d1e 0x19c0988073061a) (w 0x1934331800505e6 0xd0a04fc64d173a 0x11cc2de8415048a 0xbcc098830d08fe)) (q (w 0x198c0338073000a 0x6ee32683f909ba 0x13740dd85611bc1 0x6ee322864d07f2) (w 0x198c039830d0569 0x19c09889bd0c9a 0xf3a10dc00505e6 0x130c5be850b01a2)))))))) (q (q (q (q (q (q (w 0x14342948152843b 0x54e4f3806700e6 0x8742a0874500e5 0x378410d801302a6) (w 0x6ec32281c70c7e 0x123c4374153813e 0xc341a183f51ac2 0xbcc033813100e6)) (q (w 0x54c3268663000a 0x71e5cc801282a7 0x6ec0a9888d0206 0x140338073013e) (w 0x304009409f93ce 0x62429d83f90027 0x19c03980c18986 0x27c1ed89e7100a))) (q (q (w 0x22342fd812e82a7 0x54c32284b3158e 0x4be4f3880500e6 0x2f7a0a9c3430cc5) (w 0x4a0c4ca39048a 0x20c2df814501c2 0x279c0338073048a 0x23dc0c483db01b2)) (q (w 0xf6c4c1864d013e 0xf6c0604013813e 0x27c4f3806700e6 0x1ca009c0130c8a) (w 0x22040818005038e 0x4e03980670026 0x27c009818911ed 0x130c28682a08027)))) (q (q (q (w 0x4c322837907b6 0x4e002812f013e 0x1cc186864d02a5 0x1417980670262) (w 0x1a1a002c6e10026 0xcf401d40138706 0x33ec2af860c80cf 0x325c0b78a4d049a)) (q (w 0x1a6c153816b05ca 0x2fcc32e86370a5e 0x24445168d3f000a 0x17e45b840738d6a) (w 0x2dfa04fc2b104ca 0x128c312881b049a 0x30404f860c8183 0x11e4612807b10d6))) (q (q (w 0x296c339863b02de 0x1451680730cba 0x7b43cf40738d6a 0x15ec2978531046e) (w 0x28b4251818f1b5a 0x1cc69f86b51b3e 0x27c69f87be813f 0x14bc46d8a98813f)) (q (w 0x128c52688f50a42 0x2dfc1ed83df0d6a 0x28c444740c180e6 0x67409a80f90206) (w 0x30403180890f3a 0x216a04fc09f00e6 0x2faa04fc09f1a3a 0x64c67440c18746))))) (q (q (q (q (w 0x105c25b80d681b3 0x35e1ef858116da 0x1ad447a891111d5 0x1bba04fc073013e) (w 0x159c04f88050d62 0xc44696407380e6 0x205a04fc49b07ba 0x152a097c16113ee)) (q (w 0x19ea0a2c6750a4e 0x175c202415386be 0x626077803a82d7 0x6ee48f88490f49) (w 0xe620e3ca690075 0x2a7c10e421b87e6 0x303c66b86750ac2 0x15d46fe881d0966))) (q (q (w 0x286a110c7e31056 0x1c94187423b880e 0x2082126c81f035a 0xec10789af070e) (w 0x3a4077817f057a 0x335c4658177074a 0x9342a08559105a 0x1b7441588251032)) (q (w 0x1f12077c81f035a 0x2d94070803b179a 0xea107ca0d102e 0xaf41bc824d81e6) (w 0x19ec62042898cfa 0x2e3c121826d1a5a 0xbf417c81c905b2 0x205c09583bd0736)))) (q (q (q (w 0x193c216800512c6 0x1f04259882b06f2 0x3d449c8b628487 0x90c01d864f0966) (w 0x1eac0dd88168487 0x1f146dc83bd0736 0xa2448f80f316ca 0x90c079c03b103a)) (q (w 0x14644f841bb9056 0x1e1c34883928543 0xac640c89c100d2 0x1e1c04d81a7197d) (w 0x326c2b884850162 0x209440c82bf0562 0xfc275842d087a 0x1f141e1806301fa))) (q (q (w 0x4f41bc81a10542 0x3c40708751026e 0x68427582a10f8a 0x4bc3d2409b86f2) (w 0x20ac0dd881d0136 0xa843e2409b8486 0x247c058c28901d2 0x158466b412f9056)) (q (w 0x12cc3278a31179e 0x205c060803a8377 0x6ec094812b16ca 0x26c3d2882d0342) (w 0xea04dc82b025e 0xbc43f041bb8d82 0x24b43f2839f1356 0x2074275882d01e6)))))) (q (q (q (q (q (w 0x68400288231032 0x20ac09787a50136 0x3ce2b18cd68137 0xbe2097c37911c1) (w 0xf0c14e89ab1b36 0x143c2b74243877a 0xac62f0868c8543 0x22e215ac5f110f5)) (q (w 0x64c4d542b78056 0x2d0c13c8ce08577 0xb661ba80a90786 0xc0e67c837f1981) (w 0x95a187c11d1785 0xea188c253060e 0xcfc01d41e183c2 0xcae195803a863b))) (q (q (w 0x3da199c3330075 0x36c01d40f785e6 0x38e071803a81b7 0xea075c0eb0075) (w 0x3d401d4305860a 0xc1e183803a81eb 0xea19dc33b0075 0xcbc01d41e783ce)) (q (w 0xcc6198803a865f 0xea174c2e90075 0xbcc1a541e983d2 0xcfe1798342867b) (w 0xd121a1c2f3068d 0xbcc0f8434585e6 0x7e617981f883e3 0xea1a3c38f0075)))) (q (q (q (w 0x276c01d434b9392 0xd964cb803a86bf 0xea1c7ca3f0075 0xbcc5614393960a) (w 0xece626803a8733 0xea1ecc7570075 0xc2c01d43fd9932 0xffe522803a8617)) (q (w 0xea203c2f31949 0xbcc04c440b988e 0x10d6711803a8133 0x1eb2226c6230075) (w 0xbcc68b445585e6 0x11ce3fb803a88df 0xf920fac2f303e9 0xe4401d43e585e6))) (q (q (w 0xb9617982e48723 0xea15cc2b90075 0xbcc3d044758eba 0x11fe4f7803a85e7) (w 0xea241c6490075 0x14cc01d448d8f2e 0xee188803a8933 0xc460a380790919)) (q (w 0x123609381210ec5 0x1cda1b6c36d0bdd 0x21d431544a18882 0x4d225dc4eb1bde) (w 0x23c05789c10202 0x58c27c814a811f 0xb7c36f808f02ba 0x204417c86fb0dee))))) (q (q (q (w 0x23e0c9837f13f6 0x2be07880e10855 0x25b40aecb7d08dd 0x152c01044bd8966) (w 0x3dc27284df003e 0x12cc31b8b7d08de 0x150425e84dd90ca 0x7b424c450b95a6)) (q (w 0x64447a875f0d66 0xe4c1c887850ee2 0xe5428580f501c6 0x142e2a087fd15a6) (w 0xfec2728a370039 0x155c26e81748a67 0x38c06784e50042 0x12620bac8650032))) (q (q (w 0x23d435983a31196 0x13745be87710ebe 0x2b4c28587fd0966 0xef226ec1750aba) (w 0x21b439f850b8e82 0x26cc3c284990322 0x3d41c9839107b2 0x15541ca8ad310ca)) (w 0x157414c896d0966 0x5d42ae84dd097a 0x2eb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5755942663878540451868),(2,2040039),(3,1491011),(4,13960249479),(7,981902380337037398),(9,563017030878797853),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,26598581784941819729223685),(21,16979533911),(22,5756068777312087449624),(26,21103644618593711066890286699850702871),(27,1351806),(29,792726454290939956),(30,68722698199057),(33,299612623073600807260307791879),(36,36573695783999581769146393),(45,1040451373978804359),(48,932336392398241927),(51,136901614182452),(53,1031446924644434117),(56,963856090553565245),(57,16711950505),(71,20771337584978813842927761560619393041),(73,8456511577),(74,7674638256169058181253),(76,1139537709519003701),(77,1135044006570106920),(79,125907840213161),(80,515044717463179285298995593348),(82,10537123864),(84,7315234848),(85,3246897202089729138693),(86,981900731069595794),(87,112710814769286),(88,6198795128235383758888),(89,572004985123282969),(90,418865005472260125),(92,20771439044079435365527062735395242030),(93,7895909094916935655510),(96,572025875844210720),(97,8228184702363708260488),(99,468430992873742368),(100,1139537164662710374),(102,274853821808228301957868232726),(107,1031448024491245704),(108,85771570913305),(109,10268860468),(111,554003234286264358),(113,1204276),(114,1139532216121606172),(115,32038674262801896899411984),(117,10268745780),(119,927833892483498024),(121,8228229759804418359336),(122,1089588),(123,702645114552483893),(130,3557171245),(131,1040435979809603719),(132,100065826226204),(133,84023517582450822507331602),(135,887265758219247657),(137,572010483016982553),(138,6815189237636387852392966971310156),(151,69827377725493),(156,1076469719328677989),(159,16980385997),(160,2535541389539315360888211466616861),(162,76472749431397802812129414),(164,698236568946338024480699547666),(166,85771571437601),(167,8522967785732781301785),(168,75566055071195379099197597),(169,138555311210685),(170,69827377856572),(173,84121095692341),(174,8117513234126059266101),(175,69826370846779),(176,16711606425),(178,548888),(179,130857723101233),(180,15369732311),(181,69521425946093487897444506),(182,109413420802182),(183,1035950524204638342),(184,74957828471584446420279328),(186,1013430876867100824),(187,100066832932904),(188,1121518367435669636),(190,1139547059999326328),(191,127005875183741),(192,123709756670105),(195,69825297080375),(196,1253428),(198,3800452665933490757639),(204,13503588686185123004494),(218,572025875844014105),(219,262463237818372264577114095620),(220,77380587633821038034722840),(221,1121500773102043188),(222,69827377619015),(223,139104932864184),(227,846777896961876020),(229,1153060607593316540),(230,34088954470432),(235,3984965149814423920645),(237,4612235510914550005837),(238,127008023134343),(239,269902968788186869195566759980),(240,95119098552372),(242,123155570753564),(243,92919806599220),(244,125905424130100),(245,423386749323124755),(246,572025875844038685),(247,100064014868533),(248,774711505958502453),(249,53330475089945),(250,68727664894005),(251,138548733771804),(252,1026915284114505781),(254,571987392802971689),(256,138550814466100),(258,4464575992130506661895),(259,572013781216280623),(260,144296838723706290810476723457673614516228),(261,1135030266232430748),(262,274853519207667371243443904518),(263,7932991756790169387048),(266,396332711805067272),(269,14430101657),(270,75566055071195379098992774),(272,927833890537545768),(273,11073454133),(274,1035923583082487942),(275,1035927981732978822),(277,24741763350557),(278,8264789916146993438745),(279,69827377455136),(281,981902929958592674),(282,3579082729849251635217),(283,138555177050236),(284,689119468974743604),(285,122106193817080500637368352),(288,9445872513898733035573),(289,262470492037476332793326116896),(291,9076816020391130185906),(294,1286196),(301,4686022487208985485344),(304,123709957996701),(305,1806001728584532012),(308,75322452344857),(309,136903896260761),(311,37782510936679811572580381),(313,828762947891437631),(314,102266259734690),(315,38387490346313439473090585),(319,36573769570976976991485977),(321,1121518367771648162),(324,92367365840936),(325,119688342092256459813625888),(326,38085074311363111413989420),(330,69822218352253975059431511),(331,69823657405496341939281973),(336,4612122919274396975136),(337,114363102429319),(339,140752589652128),(341,68725986730013),(342,7181353014),(343,105016045478050),(344,563005484933161020),(346,139103322087612),(347,68177841971287),(348,127008962437172),(349,29140078272537),(350,1134999475543580712),(353,4027015221),(359,968375087236694163),(361,172883715272962920245666954015886732017708),(363,1108009217821139097),(364,68723033874464),(369,4685936918815998140457),(370,85772108619829),(371,8043744301370278731862),(372,12282388532),(373,1842030525804879918),(376,2576175538225075449395465035399212),(377,1031445274101612597),(378,126457595928741),(379,14905541226987667136544),(381,139102650818722),(383,2150098843603716468584700197396484),(384,722988418740655753939327975428),(385,9298140911131769929789),(386,12685090868),(387,12416491572),(388,139103322210457),(389,1112492474402897972),(391,127008022667399),(392,64684320471861849047613492),(393,127007485730952),(395,8522967772538641768473),(397,279256165937225769),(398,136901614051380),(399,68723637723161),(400,74355690216362675144196128),(401,855785096552431766),(405,9076653869361651695668),(407,101717107875892),(408,101717107744820),(409,136901614297140),(412,1335320),(413,101716168220724),(414,1116994423688986677),(415,833265997897203765),(417,1116994424628510773),(418,1116994424628641845),(419,139100905906228),(421,846777897297674292),(424,33539064520742),(425,314473343895699096475334410265),(426,16980582583),(427,42540407596906095893924705193504989225),(428,571990141984759834),(429,3246874684091592286213),(430,1002758031399220268504866406404),(431,1121499673590530100),(432,68009715035036669172654216),(433,1139548160517578940),(434,1139514621251829812),(438,1842040974185308206),(441,68725651234845),(445,38387859362265204514856985),(450,69822218338743176177320023),(451,40805157576637211346378798),(452,172883549119423825795374509357121922973700),(453,1139514621251829917),(454,141303955308668),(455,9076626847213594787892),(456,8993013784),(457,8993013788),(460,8449559153043764707381),(467,83017289097269),(469,2535541388632694828196128170147872),(471,572010483016982557),(472,1013411083510292616),(473,1153060607593127988),(474,572025875844210729),(479,1008890435613466677),(482,80273342496835),(485,138548934533173),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(492,109412279697460),(497,1062975421309206734),(498,986396080735313973),(499,68723168157732),(503,1468220762757849094),(504,1468229558850871302),(510,846777346602336308),(511,8523251547150365147188),(512,2211045118801780238390740591689772),(513,689120570365452340),(514,1035945575865442438),(515,76473007717332333475430453),(517,140754199715892),(524,123709756670112),(525,1013430876330262673),(526,34088820146205),(527,168797668231356120405593579677318780289052),(531,15053020595190753755202),(532,123160269340877),(533,923326993851793540),(535,572010482681323537),(536,932334193106534532),(538,9445872497402972487732),(539,986377388634980484),(540,463904850170945558),(541,119860593524899),(543,1040449724644516002),(544,436900846807654432),(546,4095636594410358423596),(547,68727664648261),(550,44130736737889595836571700),(553,9076816018191838494867),(554,8449626707038175264821),(556,127006747459719),(557,1130521714037350462),(559,3837386686477556654159),(561,69827377635407),(564,314470018906910242585411444806),(566,968383332164452484),(567,702645114888028213),(569,136903627317300),(570,7932928714642998607924),(571,8302025738899525206166),(575,136905707937844),(576,15504023757),(577,138546787024920),(580,38387896273771601955930159),(581,609126650177158998776142250116),(582,963870935705747542),(584,1134981881210372192),(585,8781663611061588770958),(586,4685909892270431789088),(592,172881056634407381060385878236638594039840),(597,8744738593318865789014),(600,1751949738842415122),(605,982999349021063519964391276569),(613,3505282242202554277896),(614,14765555795),(615,1876131),(623,122060220711062),(626,123709488226454),(627,139102315380893),(635,74356280566225577106915463),(637,4058752127208774164559),(638,572025875844210733),(642,4464548965584470278169),(644,34088887230489),(645,89618586779680),(648,4464548965035184226333),(651,119859921879173),(655,1153060607929049303),(657,9335065932723589333078),(658,1153045214363517085),(661,1139540462795194525),(665,1013428127349784711),(666,1013431975909367965),(667,9335178530957926088861),(681,139102583545977),(682,1108009217821393103),(694,1040449723704819848),(698,756672915240050728),(703,140752589643936),(704,15369773275),(706,572013781216206870),(707,101165808427143),(709,224307217989731),(711,15436906723),(713,4685968447862754230310),(715,950348592085876873),(717,64985740238497216365363254),(720,572025879400980509),(721,139103590449315),(724,15839568036),(725,968374535333118078),(730,125354594041884),(731,7932987261437885997188),(736,2576175536713622981926657091674158),(737,4685692235692474026283569867579414),(742,11053788212023593901830770188056120536301184368644),(748,4612122915974922108945),(750,572024229798355023),(755,314474552378742799696000467005),(756,1639378441399271468),(763,314468809833471633322033012780),(764,1135037413527748780),(768,1648378493358686254),(769,4612122919274195165201),(772,21103746043025966528323443807335579714),(775,68726724984885),(776,4686036000755170132021),(783,544994935452770372),(787,923325895078453383),(789,982950990770654189054752661522),(798,4685941425714160394281),(800,140754468741339),(801,59927410679853),(813,123709488234653),(816,140754199961753),(819,32988100501521),(829,138555311210682),(832,932334193106559110),(833,125907235741749),(834,1139537163924217958),(837,38388006936220543708807228),(842,24740957986833),(843,139103053660188),(844,135254628819094),(847,69822142816288),(860,76170628674978484178911356),(861,3247018808627530489881),(862,1769950938648330244),(863,108312969494662),(865,1751958533056086060),(866,1823994134176776196),(867,3318039),(868,1842008532686258180),(870,9445872513895646904477),(871,3318025),(872,68177841807427),(873,127008761110663),(874,74961075454361527884324984),(875,15503482966),(876,1139533865389334624),(878,16980385952),(879,3318043),(881,3252517),(883,1139536064412590180),(885,3252519),(886,69822209974304),(888,68722496970784),(889,1769972931565568044),(890,14646976032994075500562),(891,1783483730447679532),(892,990388907281733631615105925138),(893,1819512527466643500),(894,1842030525603495980),(897,463926289976598566),(898,3350833),(899,14352044320389790793794),(900,14499618272979467206722),(901,729663413110751364),(902,69827176546359),(903,468430992873914404),(904,1182059289371972438605669066512746617688440836),(905,269902968640626434001976442908),(906,118211594346631),(907,2150170653798176453410861072367660),(908,69826370789398),(910,3837377657284981891077),(911,32039854985043497856811012),(912,3318085),(913,6715272442052011352127),(914,1013431426019033128),(916,3252551),(917,3318087),(919,14942340130748496445506),(920,906210194384796718875747663942),(921,14610298737421724516418),(922,1837518131762454546),(923,2576128491365168170659189658861612),(924,108864805675144),(925,64987068151839254418554903),(926,140752589529248),(928,10939768893),(929,3318097),(930,69827377741879),(931,3318109),(932,860288146155643045),(933,80273342496875),(934,69826370822199),(935,98531513050719486512644174),(936,756685010740740136),(938,1026900988382969956),(941,1134987379439861884),(943,80273342496894),(945,963850593599782998),(947,68722228437009),(948,4686036001857030864941),(949,68010194902612203172790417),(952,819735405523927094),(953,123709152592029),(955,1035908187637710950),(956,684627416702812184),(957,1008886589873487968),(958,97927455969281793736343561),(962,657604719426961424),(964,68727664525357),(969,69827377741871),(977,824242854582845526),(979,68010194902612204447858742),(988,13540410107939457957927),(995,8228216244057733791768),(998,1117016417478754424),(1004,17181909175),(1008,572025879535558743),(1011,8412152194057900466201),(1012,77380587498686663618895913),(1014,544983387358830600),(1015,4612140932571314167849),(1016,68726255165481),(1017,139103053660256),(1018,32947139744644019507281964),(1021,139103322169540),(1022,15101255863),(1023,8301827550826086908040),(1025,3247018792682598375431),(1026,138555176222816),(1027,9298194966416557285481),(1028,12839492372788973019164),(1030,4686017983609626615833),(1032,68722496839697),(1037,9445868003702574022853),(1043,468430992672546863),(1049,138551150108828),(1050,55011880739619910873448502),(1055,68725852823612),(1059,68723033800733),(1066,3984965149814423953453),(1071,14905446627756126642193),(1073,441403896880578610),(1074,15101255885),(1075,15369633928),(1077,15369773192),(1078,118207634505854),(1080,1117012568181407864),(1081,10268680253),(1083,1116972980930379896),(1085,139104060448956),(1092,4686035993059998187599),(1104,139103321694353),(1105,1002758030624344427418381074438),(1110,15089828501747556081668),(1115,141304223744096),(1117,68727664844845),(1119,572025878663061551),(1123,6166070411768060624722711290257413),(1124,7869792818474800940334280398282757),(1125,69827377741886),(1129,3247018808627530489878),(1131,572017629976780822),(1134,16980582646),(1135,34088551882774),(1136,69827377725500),(1137,84122774044758),(1138,3557179421),(1139,5570469917),(1140,8264708846959278350361),(1142,1153060609405583580),(1143,572010485164728345),(1144,495453140528439366),(1146,140752589668572),(1149,4464548966684452061216),(1150,139103590695108),(1155,1819512527667970077),(1159,69827176415287),(1161,8486529217774857560160),(1163,3691421732),(1164,1139548159443697773),(1166,136905774579798),(1168,16711614647),(1170,262470492037476332793191841836),(1174,563003283896442905),(1176,1035953269896061033),(1177,963817603284262944),(1179,105015844151461),(1180,135254360342663),(1185,53330340872217),(1186,15369691343),(1187,69825498669118),(1188,950360688727212182),(1189,9335052421375286984858),(1190,8264974595073636040744),(1191,29140279623709),(1200,563017030140600349),(1201,4026982453),(1202,963870381587267637),(1203,136905707823257),(1205,55529364168745),(1206,135254830145686),(1207,4095641094161963606038),(1208,13154000905),(1210,138555311251631),(1211,69822679760934),(1215,15369781412),(1217,13758922888),(1218,1679496),(1219,34088551882790),(1220,274854729019115366590001463342),(1222,69825297047574),(1229,68727664812061),(1230,32989040255012),(1232,4685909892270431813702),(1233,139102919516317),(1237,3557138464),(1240,69822679785510),(1242,9445868003702574022860),(1248,1787965337157812228),(1249,4686022489958167199788),(1250,83019033739289),(1253,53332152623126),(1254,262474118076930293647676858374),(1256,9150553446643296927864),(1257,127008022667411),(1258,4612172464368527114300),(1260,12818284576),(1263,69825297104947),(1264,69820151992637105270931511),(1268,31133086873885328309297177),(1272,68725651243061),(1274,572025878662783005),(1275,8389058613),(1277,68722698199065),(1279,1126035161940942995),(1280,17282012711237326575327518455906025508),(1282,936844940499099784),(1286,118210789040275),(1287,15503966423),(1289,314470321470415540720478142508),(1291,6752237998240103989380),(1293,1819524075560099884),(1296,1153060607928934560),(1297,1153060609605869629),(1298,1153045214564835488),(1299,1153045214095073440),(1300,4990044759106894469245882782638142),(1302,16711950520),(1304,136904097587350),(1309,936845490254913671),(1315,8301827554674377588872),(1316,544992186539229222),(1317,1071978770998018193),(1318,15101116552),(1320,69827377872958),(1321,127008693616775),(1322,1135007172124975158),(1323,1135033560404377661),(1325,17181909207),(1326,16711868600),(1327,16711606441),(1331,396364599655661593),(1335,14647012062339038109700),(1337,572024229395554366),(1339,127008023117960),(1340,34088551653395),(1342,34088887230481),(1344,307041168527758110209454997532),(1345,136354073288824),(1350,69822679760918),(1352,16980263117),(1353,1117015317564457080),(1354,1139547059596484728),(1355,69822679752751),(1356,119860593524862),(1359,14899929223),(1361,16912310332),(1364,544988883373465608),(1369,1117010915222388856),(1370,69827176046639),(1374,37480722203628425615786028),(1375,119688342092277903713206338),(1378,32039854998555396720312336),(1380,135255434059942),(1381,127008492937426),(1387,69827377766429),(1388,396339309344661521),(1390,8523287566048020906046),(1391,262462330902642123870004674578),(1392,396339309344661509),(1395,55528894308381),(1396,4612122919274195189789),(1399,127008492937366),(1401,468430992672219143),(1403,486445391383175204),(1404,31435871780665638412476448),(1405,224305472905220),(1407,486445941273698372),(1412,8523595835),(1413,68723637747741),(1415,8523702366),(1417,12684083232),(1419,1108003719927685318),(1420,135254360342735),(1424,69822679744544),(1425,114362498031749),(1426,6778429485),(1428,13288743047),(1429,13960265861),(1430,15101116612),(1431,69827377872990),(1435,118210789040263),(1437,56628540227631),(1440,8389492795),(1441,68727664902197),(1442,138555311210687),(1443,140752589545625),(1447,139104932528311),(1450,101165338599559),(1452,136901479964825),(1453,572010484828921881),(1455,824251100920053800),(1456,135254360244374),(1459,609136019573626447386241253544),(1461,14765711556),(1462,15369732306),(1465,15053034108739421585474),(1466,4612122917624928198688),(1467,140752589668512),(1469,9224480049372071608498),(1470,14765670533),(1471,15101100168),(1472,3579082729849251667993),(1473,436897544312922134),(1474,53332219731990),(1475,68723168157725),(1476,139104932520089),(1477,69827377520690),(1479,7932955736241568268438),(1480,139103322226908),(1481,123709823770784),(1484,69822679785494),(1485,7563957791726800871560),(1486,135255434215631),(1487,544991084745760809),(1488,572010484896292931),(1490,441397847553171511),(1491,53330475188253),(1492,1013431976714690720),(1494,69823015346224),(1495,69827377725469),(1497,463926291520200745),(1499,34087612129297),(1500,53329871110173),(1502,1013430876397371487),(1505,15503909014),(1506,468429893160902701),(1509,15504023716),(1510,3691421725),(1511,1108003719927685270),(1515,34088417493021),(1518,34087612186641),(1520,572013781216305193),(1522,136904298660023),(1523,3557138473),(1524,1108007568553951367),(1525,68723637919776),(1527,572007186361409558),(1529,16980582615),(1530,423386749323370515),(1531,16712122593),(1532,16711950551),(1535,53330475130909),(1536,13893140616),(1539,572025878663061559),(1541,1076486769141743812),(1542,14430101639),(1543,16980304077),(1544,139103322128580),(1548,727940178971584252433408524294),(1550,981897982155882520),(1551,981889732597473426),(1552,3468384250457521315862),(1553,4464548966684787662880),(1554,15101214925),(1559,121504558719036),(1560,9076766459352336187558),(1561,9150242661430939549736),(1562,55529028624425),(1565,3837386660635610390535),(1567,3800421122591875735577),(1569,55528894382121),(1572,396364600662237203),(1583,139103590449316),(1584,32988368936977),(1585,122060220211335),(1586,69826371084375),(1588,2576128491667288936085707345477676),(1589,126454105686044),(1590,139104932520105),(1592,8486529194685113376822),(1595,963860487056687190),(1599,130855843766437),(1600,262460819745340580137078677510),(1601,136905774579814),(1602,1008926177124515936),(1603,140754468847821),(1604,262474421489161483201370275844),(1606,563003286044213277),(1607,4686017983609291030598),(1608,4058752127205888016406),(1609,123155571064928),(1610,262472305979671133941301526556),(1617,5756041750219114078261),(1619,572025878663061566),(1621,855785096552431751),(1623,74356870835014338048475289),(1624,463904850171043881),(1625,6715317484645489082421),(1626,828750302635253896),(1628,4464575966839121977352),(1632,1135026966690889852),(1633,1008890435613417525),(1636,1035947774888738918),(1643,981897982156013608),(1645,1013431975908999325),(1647,68726725247029),(1649,1819512527668027438),(1653,88520954478620),(1654,88520953921552),(1659,105015642783906),(1660,981897982155915292),(1662,55528894382125),(1665,105015642824869),(1668,1008906931979452512),(1674,69827176136751),(1676,1116993323036344440),(1677,6752210975541687255068),(1680,1117016417612955768),(1684,1008885487810912285),(1685,16980582584),(1686,15369609380),(1689,1035945575193837702),(1690,454896551404675113),(1692,135805055565988),(1695,136904298537113),(1696,140754199847065),(1697,3837377655635714449413),(1698,10773348928149529100292),(1700,34088014839825),(1701,396334361072508933),(1702,8523220015354763034774),(1704,14765744324),(1705,16980336836),(1707,1139537160501665897),(1708,486445391383273513),(1709,436897545118228497),(1711,77379554481075717401919542),(1712,15503843494),(1713,62870636653088118829883534),(1719,396339309143334929),(1727,69823015346208),(1729,1008892084880678937),(1731,314473646016437503046470615084),(1732,140752589652175),(1735,48381263290385),(1736,262463237855265752722788368388),(1738,819740898182479925),(1739,633901773896041289189075361833),(1744,139104932405401),(1746,1153060607929049296),(1749,6789108968388379574326),(1752,1130507972356915350),(1755,48380457984022),(1756,85772108308513),(1760,1117019159478968419),(1761,633900261816956547207403905144),(1770,1035953267077488745),(1774,8486529178192438960152),(1775,1035953269560516713),(1776,124809201172684),(1777,1153060608063275196),(1779,3557064723),(1780,37480722140568683440119854),(1781,139104933036257),(1783,396364598112100371),(1786,32040260759361126771572742),(1789,14905541226988136923168),(1790,1139532215585407016),(1793,127005875118215),(1795,15369781381),(1796,16980385945),(1802,13893157000),(1811,122106193731488467680346156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2725057 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c1e7811d0a65 0x4c407680dd0672 0x196a08ec8650966 0x47608e81750946) (w 0x120a0bac38313e1 0x48c272429991c2 0x47429685210042 0x103c6318680872b)) (q (w 0x294224cc3f30982 0x1264297880f0746 0x4741ca84a30ab6 0x47424c87eb1026) (w 0x195c2ad84a3072a 0x142a25ec4b30aaa 0x203c3c281910746 0x1fac19c87c31026))) (q (q (w 0x15424c8a4b002a 0x14bc25e85fb0926 0x128c1ca811d0a62 0x195c1f9855b09ca) (w 0x1a2202ac4b30aaa 0x330454c86690606 0x1484296853100aa 0x15608e850d0a5e)) (q (w 0x294446585130c11 0x146c470411d91c2 0x1c4a08ec37f023a 0xc0e4708155107e) (w 0x215213bc2771921 0x154425439584fa 0xf742f6859c8927 0x12f607487ce8933)))) (q (q (q (w 0x44c3d78d7f0336 0xa440f84113911e 0x18e469c859d0072 0xddc072888c89bb) (w 0x27c444640e586f2 0x14341ef85a50d26 0x137432e822301ca 0x88e1ef82f301ca)) (q (w 0x1434446807111c1 0x24742ce84c30d26 0x198c33286390c76 0x24ca272c24d07be) (w 0x130c349888d00e2 0x34e42d286450cba 0xccc183884b12fe 0x1f3c3d7819309ca))) (q (q (w 0x13961ef824d0312 0x14343498cdf1119 0x191432e85df0986 0xf7c4bf8d390b4a) (w 0xf9422782e68a17 0x92c69984170826 0x88c331800512ce 0x1672111c50b07be)) (q (w 0x191420b84130956 0xbcc6a884c30496 0xf7c331850b0446 0x2f9c39b422389ca) (w 0x177439782f70ad2 0x2384225850f1a2a 0x207442e888702aa 0x212a173c66906f2))))) (q (q (q (q (w 0x221440e83b502fe 0x24920bfc7af05ce 0xb141cf82f384b6 0x184428a850f0582) (w 0x68427786891286 0x2214002888b02fe 0x207442e888705ce 0x16920bfc66906f2)) (q (w 0x25dc44742c183d2 0x28b418e82e785b6 0x2214330884b0406 0x222c35a881d000a) (w 0x22021f2c88b1a7e 0x44a201c3e50806 0xf94440840306f2 0x36844464403911e))) (q (q (w 0x212a201c88b0806 0x100e445840316b2 0xb240d2803d0f9d 0x100c40e81ab0f1e) (w 0x142e1648bb88957 0xf94440888b063a 0x6ac3c781a50f9e 0x22345a78403103a)) (q (w 0x212a255c88b0956 0xf9444084ab085e 0x100c40e81ab0f1e 0x2e24445442f911e) (w 0x212c10182e68957 0x222c00288850956 0x223a173c403103a 0x2204173888d02fe)))) (q (q (q (w 0x238a0bfc40307ca 0xc74217831101d6 0x261a075c88b02fe 0x1f3a0bfc2a50552) (w 0x2202154c0e9170e 0xb9e3d784ef0946 0x308c27485470281 0x207440f82bd0f8a)) (q (w 0x133c2cb88668283 0x113c29f431181ba 0x114423880ac87cb 0x19141ef859d0826) (w 0x3742678597096a 0xaac44643118622 0x10be44084038f9e 0x1f6c228c2ab1181))) (q (q (w 0x1e41e844719132 0x1152255c417081a 0xf441ea84130116 0xf7c0c480dd099e) (w 0x186c12b445581da 0x5aa299cd410682 0x14cc26e86630286 0x140c27f84590312)) (q (w 0x12ac247844f003a 0x2db426780dd01da 0x104c02f83fb0622 0x149c23883df00f2) (w 0x3a40c48455003a 0x123c2518b6d089e 0x37418880ed0956 0x10ba22ac4cf07be)))))) (q (q (q (q (q (w 0x5aa217c57309d2 0x10be217816b831e 0x1244299c1750fa1 0x140c29383fb085e) (w 0x7422c841309fe 0x1434074859100f2 0x128c5b6844f090a 0x37407684ab091e)) (q (w 0xc440c48455099e 0x22c203442f87be 0x10dc1ea84130a7e 0x113c251842f07a2) (w 0x3a45b680ed0956 0x133c06e83110312 0x17ac1f1431187be 0x1a321f1c53f1bc2))) (q (q (w 0x8d43c044078706 0x8543de42358f3e 0x8d420382158f36 0x4f2203c40309d2) (w 0x1e443d8819109da 0x101c0c8c8810fa2 0x13ac0ca8170880f 0x1eec44c87db1116)) (q (w 0x18541258665080e 0xc442ce897f0bbe 0x129c251848500c6 0x1524301417187be) (w 0x230c46087db0f32 0x101e25386150cba 0x1f6c42b83831339 0x8fc33183291182)))) (q (q (q (w 0x101c2d481c90496 0xe0c4708092847f 0x8fc27587bd0f3e 0x88c445423f8622) (w 0x8fc299889a8447 0x85211fc4a30446 0x13a403183110556 0x64420184e9046a)) (q (w 0x137c0b88639047e 0x3dc046846f01a6 0xf8c27f8527005e 0x113c25184a7091e) (w 0x104c2068063090a 0x34e286831107be 0x245c42c82ab0f91 0x14040b68b7b0caa))) (q (q (w 0x12040e4853f096a 0xac10584051796 0x5b62b380d3098a 0x13bc2b989710279) (w 0x1a5c34187dc82e3 0xf8a0c8c94507be 0x25141ef8c0f1aa6 0x8d60ca8170842b)) (q (w 0x64415582150f7a 0x159c286831107be 0x1f3c11a87ae8323 0xc441ef816d0322) (w 0x14bc36c416d8a1a 0x8d60e488468323 0x1f4410584051796 0x5b40c880d31136))))) (q (q (q (q (w 0xaae2bc8184847f 0x11e423e847b0c4a 0x7c406880210492 0xc414880f708de) (w 0xf7c31c8d390b3a 0x14b42c084a30622 0x5d4446429190d6 0x841e841758f9e)) (q (w 0x16345e58b9d0062 0x63c09e4403899e 0x128c1558583080f 0x2dc31242ab80c6) (w 0x33c15540b78b06 0x13b426783d101a2 0x11f40b7850d02ea 0x6441488403080a))) (q (q (w 0x21ac2c0852d02da 0x1ef2068c0d3047e 0x21ac01780d10d06 0xc441ef8191047e) (w 0x177c00940d182da 0x18e444e859d0cd2 0x4e02a83df12da 0x34b20bac24903e1)) (q (w 0x64627f853f046a 0x226c017846f0026 0x15418887d1042a 0x4a11ac16d01a2) (w 0x168444e4013819e 0x10dc01c85a50bbe 0x105c1f284ff0026 0x85444d87d1046a)))) (q (q (q (w 0x133c0b680d100aa 0x296c238401387be 0xe420b85a50c2a 0x33e02a83df005e) (w 0x133c067817908e1 0x8540c840cf80aa 0x27c0f840d180aa 0x27e696866305ea)) (q (w 0x27c46080d10fb5 0xf9469684170062 0x33c27f84db0a7e 0xf7c02a83f9042a) (w 0x1f6a018c01301a6 0x4c46081c9108e 0x31fc0ba8620813f 0x2a0c01c847b1a66))) (q (q (w 0x354c2f5817d0132 0xc4406983df013e 0xe601880131116 0xe0c04fc50d13e1) (w 0x1f6c01c8c5f1182 0x1972009c01307be 0xf7c03986b509ba 0x17ac357861c8073)) (q (w 0x102423d80390416 0x4c0028d33080a 0xb941ef80d30062 0x381c07b40138622) (w 0x4c2618645096e 0x72009c31107be 0xf4c24c807b1802 0x38432284b50732))))))) (q (q (q (q (q (q (w 0xf7c26784c301e2 0x123c15140318026 0x5c443b4039803a 0x1e14125819f0cca) (w 0x16742538615011a 0x1dec209840d12fe 0x3841e8877907aa 0x14c42868311099e)) (q (w 0xc429d85290072 0x145a067c3df0026 0xc429480cf005e 0x934009c3df0026) (w 0x130c25183e28063 0x10ac21883d3081a 0x4c07184cf07a2 0x22067c03107be))) (q (q (w 0x33c01cc0390936 0x33e00980f507be 0xb4068c4e90ae5 0x1412016c7af0f62) (w 0x35bc40f40d382d6 0x34c0b5c7d10f22 0x5b627682e681a7 0x34e242802d01a6)) (q (w 0x1eec44c84eb1701 0x34c18882230fb6 0x160421980310622 0x129c24285030a1a) (w 0x18e45f4858d0012 0x38c26780f5086e 0xf7c00984c309fe 0x1692069c0cf096a)))) (q (q (q (w 0x19743318615060e 0xb0430c803a82e3 0x5c4029805f01a6 0x3d421b80090c72) (w 0x4c06780e3099e 0x63c0c2403b87be 0x34c0b6813c81a7 0x356a069c485005a)) (q (w 0x1eec44c879909d6 0x13406982231866 0xec2098063009e 0xc4431c8be902e2) (w 0x13fc28685810062 0x129c25a84c30a06 0x3d406784370012 0xf7c00980e3099e))) (q (q (w 0x136275813c8077 0x104a036c7bb00da 0x1b2069c3fb18c6 0x1e64414888b032a) (w 0x1b63ed87bb1132 0x34440e8ad90f1d 0xb40b6816b0342 0x185433280d300da)) (q (w 0x25fc2ce81e9060e 0x2424284a70076 0x10dc261850d09fe 0x3d40678581096a) (w 0x133c00980e30062 0x2b2004c31107be 0x13da016c4b7096a 0x80c13b403180ba))))) (q (q (q (q (w 0x59a01dc1030b92 0x504414406d8bf6 0x66c40c882b0136 0x20ac28c881f0f8a) (w 0x3252056c56702ae 0x361c13e894313f6 0x5542258819104a 0x2cbc2fe86690d12)) (q (w 0xe8c066870c819f 0x9843e240cd8206 0x152440f84a3063e 0x15d4068c8cb0a82) (w 0x1e1c0ce8d4a81a7 0x11dc3a88cd70c4e 0x6a429880e10832 0x207c251802516be))) (q (q (w 0x1a2427c80ce8283 0x1f1415e8193004e 0x13b42ba86690cfa 0x504178880c82cf) (w 0x22ec50d86c502ce 0x1a940f580091042 0x33440b8819104a 0xfb427685750cd2)) (q (w 0x34e069839f0736 0x6a40a0c4a319b5 0x207c597854102cf 0x10020b5c5750fc2) (w 0x64c34481550152 0x206441287c5057a 0xe7c1d286690cfa 0x15d4597854f02d6)))) (q (q (q (w 0x16cc004893082d7 0x12b4067837d1902 0x34c0c684d10c5e 0xe941cf816b0d4a) (w 0x19a406685a7104a 0x15d406884ed0aea 0x33e11d83bc819b 0x106a068c1af0af9)) (q (w 0x20b2069c5310362 0x106c28682bd11c2 0x15d401580d3035e 0x17da069c055103a) (w 0x20b4470851b0a26 0x65c01e83bd058e 0x117440c8825057a 0x20742ba802b0f8a))) (q (q (w 0xf6069878700aa 0x14c42af81a91751 0xe1c126403d807a 0x3c441087510512) (w 0x15043c980e10012 0x209466b849f0a6a 0x20742ba803d1032 0x15640a040d380aa)) (q (w 0x9a069c1a901a6 0xb1c11787110296 0x37bc06783c30dbe 0x6bc3d2878709da) (w 0x20942788419035a 0xaf43e285751032 0x34c02a881d0056 0x1cbc2668888804f)))))) (q (q (q (q (q (w 0x19a434480cf0a26 0x3be07787a48297 0x10f41ed814b09da 0x2064412802719ae) (w 0xf439285750ace 0x207401582bd0f8a 0x9e25180d300aa 0xf42b3819301dd)) (q (w 0x20b401380d30f8a 0x203406680b8804f 0x1f8440c8825037a 0x13a42a481db117e) (w 0x15d43348027103e 0x33424a8988807b 0x1f8440c88250342 0x13a42a481db117e))) (q (q (w 0x323c25685750cd2 0x20b4013881f007a 0x2e607487a4807b 0xac05687c5007a) (w 0xf6013881f098a 0xbca056c4ef0171 0x1454287827d045e 0x2d0c0d08d150786)) (q (w 0x2e6334837911c2 0x20b2066c5450541 0x2064013881f0172 0x158407940d3904a) (w 0x9c058881e81df 0x1f1405680d30f4a 0x9c40f882d13ea 0x932058c189015b)))) (q (q (q (w 0x118464640ad815a 0x1a24335857304de 0x1f1415e80d38a32 0x1e9427781a1015a) (w 0x9c40f88190162 0xdec40b40ad8cfa 0x209410d82fb0f4a 0x1f14013881f0fc6)) (q (w 0x20ac6fe882d0a7a 0x9e01e881d015a 0x2a7c1f9820f0ea1 0x9c5be80ef0442) (w 0x12cc056882b1522 0x20a2013c03d103a 0x207a01ec02717e6 0x20a401e809b00aa))) (q (q (w 0x1ad447a403d804e 0x30bc056c0271052 0x2b2058c82d0512 0x20a405882370a5e) (w 0xd5440b40ad804e 0x26c01e881d16b6 0x26a058c0271052 0x207c013882906aa)) (q (w 0x2f5c0c440ef815a 0x2c43d280ef02ee 0x2b440f819b105a 0x1994074833e8163) (w 0x1f14077c6af049a 0x2b440f809b0162 0x26a058c0271052 0x20a4056881f11ba))))) (q (q (q (q (w 0x20a40588651004e 0x2d6c41640ad804e 0x1a6a01ec03d103a 0xcfc31b80b1860a) (w 0x207c0df852f11ba 0x20a43578817007a 0x1b7201ec7a5004e 0x6245ff881f0286)) (q (w 0x5dc077803d0f8a 0x1abc46e86650ca2 0x232a01ec0271052 0x2b42a0882d02ee) (w 0x20a43ec803d1056 0x26c40f86b5004e 0x9e0138829007a 0x320201ec65108fd))) (q (q (w 0xda4161409b8096 0x3be13c899c815b 0x1d3a079c1cd0779 0x1aa437986290e4e) (w 0xa6c06f414382be 0x1b435440df956a 0x1afc2cf406d8782 0x261c02388de8297)) (q (w 0x289c5108a98808f 0x14664415f8a3e 0x1b2457d416b90e2 0x5d636282f682e3) (w 0x41c1c8417795c2 0x1e7c1bf868b0736 0xba43db8165049a 0x9343cf41798b4e)))) (q (q (q (w 0x5f20c8c37f02fb 0xe7c6348d870a26 0x34543db81650776 0x28ec3bc41b18cd2) (w 0x25607081a7012a 0x1ec46c381af1779 0x2543cf85190a26 0x14343348165094e)) (q (w 0x144c11782d2812b 0x1dfc0be8669032e 0x17840d882bf012a 0x64414c81551a2a) (w 0x1ecc6ee85890ed2 0x19a43db81650012 0x11a204ac7b50f7a 0x6c623185fd0a9e))) (q (q (w 0x1efc3de81790129 0x246ee40958056 0xdfc1bc817c82f3 0x6f6334868902fb) (w 0x2520bcc5a702f1 0x65c08e82cb15ce 0x77c2b48705192a 0x5541dd844b16e6)) (q (w 0x6f4279817d077a 0x29442ff87890bfa 0xe6c3db81651196 0x18440c8411d8cd2) (w 0x4743db81650d16 0x184208ec7bf0736 0x13f4713417d8746 0x14bc05841918752)))))))) (q (q (q (q (q (q (q (w 0x32c4516865d0c6e 0xe8c3578005110a 0x6f448e8dea837b 0x6f40398026837b) (w 0x212c3288dea837b 0x194419f41bd837a 0x8a40e6c65d0cca 0x196407581df8d5e)) (q (w 0x82e61d817683d3 0x3ac3d784e50fcd 0x7a40de88810cb2 0xb6c07282f883d3) (w 0x31b44258d2b00ce 0x44a072c1e9004e 0x1abc31b869b06ce 0x31b442581bd1102))) (q (q (w 0x19740f4802701ca 0xc03740e58d5e 0xe8c589406f821a 0x187c5ce86848227) (w 0x18dc33a83d7001e 0x378c34d81cb0bbe 0x4fc0c7811310f6 0x1acc2978883054e)) (q (w 0x3e004884b111e 0x1acc5a385230611 0xdb455a86ec8227 0x3343978427019e) (w 0x33e33481a30bb2 0x1c2a0dec259004d 0x125c43841cb8dae 0x1de03b802683d3)))) (q (q (q (w 0x2d82107c311109d 0x130401c421588da 0x95401342218a4e 0x14e4293801c8447) (w 0x13144e981ca846b 0xe841ce82fe8397 0x8fe00488908477 0x3212124c0091225)) (q (w 0x8ca125c5630ac2 0xfec2598c0f028a 0xe7c16286fc828b 0x1a7c17583bd0786) (w 0x1c34235844484ab 0x6da12cc62d13be 0x1041de82bb053a 0xddc09e81370786))) (q (q (w 0x71c4198b6684c3 0x9343e8426f85d2 0x36e46c187b084ef 0x25604a87ae8513) (w 0xa463bf81a10f21 0xa660ce81a30f61 0xa6e3ed81930f75 0x27405f89370695)) (q (w 0x307c0c2855f19f2 0x6c67b81270032 0x358a0c2c0a3075a 0x144194830b050a) (w 0xba40c2842d0142 0x6c67b81270022 0xa4c05f40518146 0x28c2548051050e))))) (q (q (q (q (w 0xa240c7819301b2 0x624126801b19ee 0x2fe3fe809480a3 0x624126828900a2) (w 0x1445f2829a80a3 0x1460c4824d0512 0x157c2ac8c2519f1 0x15c04a818b0326)) (q (w 0xc8c31d86570536 0x49c028832b0376 0x6241268289031e 0x15e0c9839300a3) (w 0x2fa04ac02b0f9d 0x624126828900ae 0x49e028839080af 0xabc04b802f148d))) (q (q (w 0xba40e3826f19ee 0xe3c11240978f86 0x25a0c2c2e90652 0x61468d8651000a) (w 0x6fc0398651000a 0xa6c093819301b2 0x934144805100ae 0xa22028c189031e)) (q (w 0xe4a02bc1890ffa 0x64c3ea80d91c06 0x1784223861e812f 0x17f42e0830281b3) (w 0x19a435488cb0bfe 0x1c740f589c0824f 0xedc1cf8c690dee 0x22ec06c8127074a)))) (q (q (q (w 0x13b43348193040a 0x243e941858b92 0x15c3e78097030a 0x1f2c6dc832f004e) (w 0xa6c0c987df0fae 0x15e0c480510666 0x15c3ee87fd0129 0xccc14d82890326)) (q (w 0xa6c05f818900a2 0x14419981890512 0x15444e4051849a 0x212a04bc4ef00af) (w 0x30d43f340bf8056 0x61402a877a830b 0x9c3aa8779098a 0x17ac0a588fc830b))) (q (q (w 0x1f9a0a5c3d5030a 0x10643b541859766 0x14343338785035e 0x6ee3a0802711c2) (w 0xce2102c6b50fb1 0xf6c25183cf0376 0xe5c04783fc8377 0x6a411787850046)) (q (w 0xf143a5818f035e 0x1d8c13882670d7e 0xf3c33e833900aa 0x10645c9843a8047) (w 0x8c391806c811f 0x143468a808f031e 0x128c33481bb11c2 0x99c33e85f90e82)))))) (q (q (q (q (q (w 0x2c2011c3db079e 0x28b40398637039a 0xac297880b11ba 0x1d7c011880f0d66) (w 0xce409880550ec6 0x8e1e784cf079e 0x1d842a28b090d85 0x15ca036c5e9157a)) (q (w 0x2be403684430896 0xf143a581a1018e 0x13bc38782810b12 0x1d541eb87770c3e) (w 0x1b5c011877b0ebe 0x1b5c6ab406d879e 0x1b61e7880f00da 0xf3a047c6d71bbd))) (q (q (w 0x20fc15040b18dae 0xf0c16587010e12 0x13bc0d080c70e82 0x6ec06788128377) (w 0xa042f081a115f2 0x1624387818515fe 0x1b404780b10eee 0xf5c1e2874b09de)) (q (w 0x1d54011877b079e 0x29744fb806680db 0x9a058ca5f0ee2 0x1dec1eb80b1030a) (w 0x143bb87550046 0xf3c3b1806d1016 0x2c45f9880e8163 0x1d8c1e7806d1016)))) (q (q (q (w 0xf3a036c3cf0672 0x33439b40b18672 0x204c334854904b6 0xef413e829d0bc2) (w 0x1d6c3a0894313aa 0xf5c1e2874b0056 0x68403684eb0eaa 0x2c41e780230ef6)) (q (w 0x19445d9847e819b 0x1ddc3af8b5b0fd6 0xf5c066880b000a 0x1dec0588755079e) (w 0xf3a0c2c06d0046 0x2d6c3b841bb9026 0x8c3bd81cd94be 0x61401380b100da))) (q (q (w 0x6ec1e780cd1016 0x171c0e68026819b 0x8c3bd80050eee 0x204c058806d0eaa) (w 0x1faa0c2c3cf019a 0x172c0138317052a 0x204c0c288771bbe 0x1b405884eb019a)) (q (w 0x8c3bd83cf0eaa 0x195c618402387be 0x52c5f987eb067a 0x13143fd877b0fce) (w 0xce409881c3038a 0x1b601185a3004e 0x304428688ef0ef5 0x237431d875f0986))))) (q (q (q (q (w 0x8c3b185531016 0x1b63ad806d0672 0x1bdc5c78a6f0ee1 0x2f141cd834f00d2) (w 0xb541e181f30f0a 0x3e40318253057e 0xf143a58137027a 0x68406384ef0342)) (q (w 0x303c21d40b18b12 0x128c28f840d07e6 0x23c058877b0d66 0x1b5c5f9877710ee) (w 0x1d540e181c1038a 0x1d6c26280230b46 0x1dea047c06d0672 0x1dc43af8b5b00e6))) (q (q (w 0x1d8c2a9880b18da 0x1d6c19c806d011e 0x3a4651859a80db 0x26c43af407380da) (w 0x198401387710406 0x21c40b586af1b42 0x10c403987630056 0x1d6c036842b086e)) (q (w 0x23bc3af40738312 0x8c261850d0fe6 0x1d6c039877907a6 0x2e12047c06d0862) (w 0x130c28684ef0e76 0x2fcc43b81a107a2 0x1b41e980730ef2 0x1d6c01187fb0ef6)))) (q (q (q (w 0x1232036c08f0ec6 0x157412540738256 0x2c614c8290811f 0x106a066c5d503e9) (w 0x4c40b6414b835e 0x5b62e787f482d7 0x262206ac0d508a5 0xf1c38f41858ba2)) (q (w 0x35e26780d68377 0x183a06fc29f01bd 0x171439841c186f2 0x7163348d148387) (w 0x6c205bc4a9016d 0x12d410e41b187d6 0x10e2c48042839b 0x19940fac341004d))) (q (q (w 0x87616880268407 0x9a0f1c1e3004d 0xcdc01341e183c2 0x99e16a80268497) (w 0x9a137c2cd004d 0x2240134085810a 0x22e04580268113 0x9a03fc07f004d)) (q (w 0x79c013407b80f6 0x9c619a802683cf 0x9a13ec32f004d 0x84c01342118422) (w 0x86610c80268427 0x9a041c083004d 0x8f40134245848a 0x85e10b8026847b))))))) (q (q (q (q (q (q (w 0x9a142c33b004d 0x944013406780ce 0x93e127802684a3 0x9a12bc257004d) (w 0x8a4112402784a6 0x7c611481f0844b 0x232129c2290691 0x8a419e408d8452)) (q (w 0xa46114833e850f 0x12ea114c2290689 0x8642df42938342 0xa660458412852b) (w 0x2aa214fc0890e71 0x1e140cf841300c6 0x321414c8779053e 0x10ac1e88023165a))) (q (q (w 0x12220cfc431086e 0x8f4332429f8bfe 0x24843b842a190ee 0x1ad43bd875f180e) (w 0x8f452e87630542 0x1d5211ec87700da 0x4c419c42a18012 0xa8c1e882988547)) (q (w 0x172c15042a38046 0x244b587548543 0x624151806d06f2 0xa5632a82948547) (w 0x1b2153c1f51459 0x14341bc875f11c2 0xaae036802316d6 0x1d2c1e280b90ebd)))) (q (q (q (w 0xde44f842af80da 0xb0631d865c857b 0x1dca162c2a301ed 0x8c16286b50582) (w 0x37d40c689c28583 0x7144448c6902da 0x112c31982dd0ebe 0xbe417e82810cfe)) (q (w 0x21dc27682bd0382 0x1d2c1e283790582 0x1d8c03682a30ef2 0x20446fd42818556) (w 0x301c3af42c1833a 0x1dec27582ae858b 0x1d8c15187790502 0x5bc05b42818556))) (q (q (w 0x105c605840d011a 0x8c51684a300ce 0x1ad400282810546 0x2de162806c811b) (w 0x131405b808d0ef5 0xd7c112823c811b 0x19ec0a9832504da 0xf4c21b864b168a)) (q (w 0xba432883330402 0x19f41ea808d0ee2 0xa0443b800500da 0xa040338a5c811b) (w 0x2de43b808d0ec6 0x243f38bf90ef5 0x21dc0468763016e 0x23614082a30ef2))))) (q (q (q (q (w 0x96205bcab501cd 0xc5418c82e1054a 0x118441f83aa81cf 0xdfc1c941538ae6) (w 0x11341e2856f02a6 0x234277806d0502 0x1de402a877b0342 0x53c3b141538546)) (q (w 0x234151877902a6 0xa5410083d082df 0x5be0b7877104fa 0xa842e287770ebe) (w 0xa04036867d07aa 0xf540b74201811a 0x1d7c140806d0cfa 0x6ee0dd830082df))) (q (q (w 0x4f43f680510ee1 0x13b41408029047b 0x54c3b182a30ef2 0x1df411e4029811a) (w 0x1b9438d81bb0052 0x1d2c1e2872f0e0e 0x19a406c85890502 0x8040b787770362)) (q (w 0x54c3b184ed00da 0xa61518779011a 0x232c0f5810315bd 0x153431a85ff09a6) (w 0x1da401484ad18ca 0x1624140874b0cd2 0x13b4100816f0eee 0x1d8c03682a30ef2)))) (q (q (q (w 0xa63af808d02a6 0x31a425681eb0df1 0x16240d880d90e5e 0x98c37d866909da) (w 0x8c1348b7e82df 0x2340a9876309da 0x662011c2a30ef2 0x8c3bd8549092a)) (q (w 0x22ec37e877502de 0xf14028869f045e 0x1de427682810e96 0x2340a987630546) (w 0x1b433487710052 0x39a011c7550ebe 0x19a41d1870d1176 0x40c3af803b01cf))) (q (q (w 0x13b403680290046 0x1de404681530ec6 0x8e00487550546 0x171c014cde70415) (w 0x864013403b83a2 0x9c4045822282a7 0x6ee2518a7682df 0x80632b8271195d)) (q (w 0x2ae1bb80ab04c1 0x21e445c823d8326 0x874137827484b3 0x98e045841484c3) (w 0x32d40a3811b0045 0x9b601587bc84d3 0xca41cd86471451 0x8642e180f90646)))))) (q (q (q (q (q (w 0xdc416142958caa 0x8a157c6f30543 0x51a161c0f101c2 0x2cac01142c5810a) (w 0xb36506812d058f 0x2d840918129058d 0x321425c8aca8253 0x4a424d848f011e)) (q (w 0xfe45f088930ca6 0x2c5a094cbe11126 0x130c6a987f30466 0x195c3fc8c0f0966) (w 0x5c2163c84d0db2 0x23a0b8c5cb0e3a 0x38c3bd42d187b6 0x91c11942d381ea))) (q (q (w 0x1dec5b0858f05de 0xf6c2db843f09c2 0x1c5432b87f907c2 0x123c20642478966) (w 0x303c6a98233190a 0x1fc444842d58ff2 0x72410b816e85cf 0x324c4b182fd109a)) (q (w 0xafc10b825682df 0x9c404583c31926 0xfec0278b6085d7 0x226c00482e6809f) (w 0xbce033866285cf 0x8cc24782cd179d 0xb3632b87f9190a 0x324a0f8c2f503e1)))) (q (q (q (w 0xde40b742f5842e 0x2244015889b0fe2 0x95c176826082df 0xbd4100c2710402) (w 0x5be0b788810ff2 0x5bc176cae703c9 0x5be18881891122 0x385217ac3dd1305)) (q (w 0xbfe3fc8c850466 0x6240b78cc31099 0x63c060818882df 0x232180c89d028e) (w 0x79c131805d01b6 0x7ec12b82230c36 0x36e076826880bb 0xc4431b8d971121))) (q (q (w 0x58432e840b109a 0x226c00288930d5e 0x80a0f3c16f1132 0x226c0f382698d5e) (w 0xc040f3c16f1132 0x3e402e83188603 0x25341d186650602 0x226444e8161109a)) (q (w 0x132431a405d82de 0x162402e82db1732 0x193c44083111122 0x224c0b08663109a) (w 0x253444e8669000a 0x1760b7889903ce 0x79e0b781611131 0x21341d18cb10311))))) (q (q (q (q (w 0x14449805d03ce 0x17644e816f1132 0x5be2458b370119 0x79e02e824d0511) (w 0xc0608185851139 0x22043d8803d109a 0xc0e002889300ba 0x1abc44d81ed04ed)) (q (w 0x79c18180670cca 0x79e01e884d113a 0xe8c331843900cd 0x193c44e803d109a) (w 0x9de002889303ce 0x1e4417f81a71735 0x227459082bf0592 0x9dc07c81330d32))) (q (q (w 0xbcc3d8803d109a 0x69e02e81e70c9e 0xa243e881ed1139 0xbce5f9889a84ef) (w 0x21340f381a704ee 0x187a0d3c05d007a 0xf5c29386751232 0xef41b382d505fe)) (q (w 0x22741d180091122 0x13b44408c0f0512 0x1743d881a71132 0x12cc38a82d283cf) (w 0x224c0478aca84ef 0x21342598c0f03ce 0x2264276888104ee 0x79e02e87b1034e)))) (q (q (q (w 0xa240f38b0b1135 0x9dc42683a30fa2 0x69c44c84ed1102 0x93444e805d0f62) (w 0x22740998b98834f 0x4ce02e87b1034e 0x1fe40a283a709bd 0x23c0d3889d0746)) (q (w 0x2fac44d41e7981e 0x22741d1813303ce 0x30bc2614133834e 0x12cc44e8009048e) (w 0xde409981e7909a 0x354a16ac89b034e 0x303c00482cd048e 0x4ce099884d0966))) (q (q (w 0xb52166c24b0cc5 0x237417341338266 0x226432882cd034e 0x1ec4099888109da) (w 0xa3c0fc42d580ba 0x16402f8027017a 0x442538b2904ce 0x166059884c8023)) (q (w 0x2274099888105aa 0x17602e87b1034e 0x1fe414182d116d5 0xa240f681e6817b) (w 0x1f441bf889d1926 0x8cc5f9853b1136 0x2f40918b610d32 0x193c027877b0ff2))))))))) (q (q (q (q (q (q (q (q (w 0x1f42027c05d005e 0x2c46bf837701c2 0xcc3bd81290112 0xce169889d00ba) (w 0x226c05ec4e70fa1 0x258c094c37906ee 0xce25982d30066 0xb244e98cb91125)) (q (w 0x21c04087910ef6 0x17403180330116 0x2242019c04f1132 0x174188808b05da) (w 0xb1c44d413384ee 0x9dc44882470fe2 0x9145c741a7909a 0xbbc1de839b064e))) (q (q (w 0x2243bd80b1024a 0x91c0d381290106 0x195c13b81330012 0x12cc02e8033109a) (w 0x172019c04f1132 0x2f72027c03300f2 0x1d4094c7910162 0x21341d1804f00f6)) (q (w 0x22740198053166e 0xacc112403380ba 0xbbc09282cf064e 0x13b41aa8898809f) (w 0x14e44d80331102 0x14c092cbe11099 0x22640028893113a 0x14e019888109da)))) (q (q (q (w 0x21341d181030871 0x224c44e8053007a 0x22042768899000a 0xc0444940538066) (w 0x22042768899000a 0x1fc401e41338066 0x13b444c8133109a 0x8fc02980331102)) (q (w 0x17403c8c9280a7 0x14e02987b10267 0x1720d3c7f10311 0xe4a0f3c0530112) (w 0x2c406081ed00f6 0x22740f3805300ba 0x14c13441338266 0xcc440802b1132))) (q (q (w 0x1f445eb80e28467 0x1ec041877b01c2 0x4cc44d82330162 0x14c44e805d0746) (w 0x194416640b183ce 0x1ec427688990267 0x213402980331102 0x174029808b0162)) (q (w 0x51c03b8c9280a7 0x6f4113822280bb 0xca43a482568163 0x330c0c441e78646) (w 0x232113c161109a 0x2242088c11b0222 0x226c08dc311034e 0x131411388990db2))))) (q (q (q (q (w 0x33ac1bf82ea834f 0x1b6444d805d031e 0x89c44c811704e2 0x2c2a02ec1a7098a) (w 0x26d409384a71a52 0x22c448898501b2 0xe8c38685fb0012 0x1adc0d3805d109a)) (q (w 0x226c334889510c2 0x89c44c84c50db2 0x2184139861080bb 0x624449821904e2) (w 0x131436c889b00ba 0x226c08d82271132 0x131411388990db2 0x2d042f081848237))) (q (q (w 0x49e334870d04be 0x1e2438681c50889 0x7920d3c3a30cd2 0x153c09381a706fe) (w 0xc44448890f0a9a 0x19a402e811b109a 0x131436c889b10c2 0x95a02ec2271132)) (q (w 0x17444e411b8432 0x135423284d2824f 0x7960f38222834f 0x79e1d285ff14a1) (w 0x23c459788270e2d 0x19a42c48a130d52 0x178c0ea85948467 0x78e0f1802683ab)))) (q (q (q (w 0x201a11fc009114d 0x2445442458012 0x23c43dc81c2848f 0x5c01141c39492) (w 0x3da00bc021003a 0x157c00b401d85de 0x1fc14040218afe 0x7841a5407780ee)) (q (w 0x85c096847480ff 0xd1c03f412d84fa 0x49c440407f84fa 0x97e06688b883c3) (w 0x218a139c9ab0411 0x9643ee428189ea 0x5b40e042598f7a 0xb2c2ec81c18542))) (q (q (w 0xef414e82af0e02 0xde40d082d91286 0x10c1f78c18851f 0x66c28842af8b12) (w 0x88c02f80b08567 0xb1e0f087b080bf 0x2242090c1210659 0x17242e588930572)) (q (w 0x258c1b383628573 0xb2629c84c308ae 0xb6c59d82731709 0x37423642738342) (w 0x12cc08f80ed09c6 0xb462938016859b 0x9ca069c37f01a5 0x6841ad896306d2)))))) (q (q (q (q (q (w 0x5400d802284e7 0x2ac3e44015803e 0x66c069401b800e 0xce2778032803f) (w 0x6e3e481930035 0x2ae15f8063049d 0xa8a069c7f10f65 0x303c3de424f81da)) (q (w 0xb4e04589848547 0x16c04180af08dd 0xf6c1fc8bc30826 0xb3c03b405b802a) (w 0x2da057c2190402 0x5a100c22f019e 0x1c3415642cf892e 0x1ab216ac5d50ba2))) (q (q (w 0x1d7a0bfc3a902fe 0x3642173c657009e 0x7f41d1831b008e 0xbae579810c83fb) (w 0x2742057c015015d 0x303c5be8a93028a 0x1434176c0150966 0x163c06a42ff97e6)) (q (w 0x2f3c6078169002e 0x356259846f01ee 0x302180c1f50cc5 0x38404643038342) (w 0x1eec18188570e2a 0x1f6c46180f101d2 0xbfc46084b30a32 0xc1e1258664811b)))) (q (q (q (w 0x23452e824b03dd 0x38449c82aa83df 0x243c259864f0f92 0xa0c5be81330a82) (w 0x7bc00a86690966 0x7be046850d0a32 0x11b45b080f91319 0x21645e687dd01c2)) (q (w 0x296c0998541071a 0x193c259828316fa 0x7bc28682ab802a 0x8520f7c2ff011a) (w 0x34d442b865701c2 0x2407888a51566 0x85600a83790fb6 0x2c6417fc561002d))) (q (q (w 0x12cc1418b6b07b6 0x146410a80150c9e 0x1aa10ac50d03de 0x2fcc458406b8ac6) (w 0xc260468005042a 0x7bc184810f16d5 0x2fcc11f410f8a1a 0x2360878215011a)) (q (w 0x2242064c0c91125 0x224a035cbf900d6 0xf5c0358bb317f2 0x54002828316d6) (w 0x22743a2884c80d7 0x29742a08bf90496 0x201403580150506 0x1ae046850d17e6))))) (q (q (q (q (w 0x193c0028019009d 0x43e32783008033 0x1ac04680551131 0x2360d982c480d7) (w 0x130c5be843f01a9 0x35600a86570966 0x6ce29d8529002d 0x215a0f1c08303c5)) (q (w 0x1f6c1bb8963152a 0x7be44c87db08a2 0x38438a80f10045 0x14f417642158966) (w 0x230c035812f1182 0x5413a41ef83de 0x9d600a838a847f 0x285a141c01506c9))) (q (q (w 0x5421842c5802a 0xc0600a83d885db 0x3532184c01519ed 0x543664315802a) (w 0xc6e00a8434862f 0x10fa195c01506c1 0x5429b432f802a 0xbee00a82fa866b)) (q (w 0x11b20e6c0150399 0x540a24337802a 0x5be00a816e828b 0x98219cc0150ad9) (w 0x540cf4261802a 0x5600a82cc833f 0x2dfa0f7c05503dd 0x8c04181bd0d7e)))) (q (q (q (w 0xcee06e8076859b 0x52057c271015d 0x2040f840158cae 0xbb20f8c2f51a5a) (w 0x14b400b42ed981a 0xcf61bb83ae85eb 0x214219fc2150fb9 0xf2a1a0c8930ffa)) (q (w 0x2fcc15588590366 0x12cc58c82bd0266 0x8945c741b38c9e 0x744ff8b4512ea) (w 0x5c4c2802f01ee 0x2c6410a8a310d32 0x242c78bf30256 0x198c1488715000a))) (q (q (w 0x22a2017c4b30c9e 0xbc0d940f78fde 0x22c2017c1ef00d6 0x89642881b3876a) (w 0xaae4588be11189 0x9ac00b81f101ed 0xaac1bc83b50436 0x3de0878bf3000a)) (q (w 0x3dc42d812f10b1 0x7bc0178bf302c2 0x13ac1c2402f80d6 0x15240b3889880d7) (w 0x34669080d081ef 0x153c399851b02c5 0x2e42087c3790a9a 0x132c09e412f8a5e))))))) (q (q (q (q (q (q (w 0x109c048810e82c7 0x1a445680919382 0x4040b1854f0a9a 0x29c3e6410f81fa) (w 0x1e640d780d10142 0x26141f0810f014f 0x18c2518db716fe 0x226409788c102c6)) (q (w 0x21d445a85410a92 0x222c3dd829b0fb6 0x1b24048410f805e 0x3702048c54f0a9a) (w 0xb7c43b863514a6 0x1a40484167818a 0x59c053816300ca 0xf7c1ed83e1114a))) (q (q (w 0x128c08784c716fe 0x23040b180630cd2 0x15042a48899025e 0xa6c3ed8875116a) (w 0x230c017888b0f76 0x150407b888a8123 0x246461802f0122 0xef4053c3a51be9)) (q (w 0x4fc69040f786ee 0x11426c410f825e 0x239c6fa8101026a 0x21d446183bd074a) (w 0xddc14d8091116a 0x222c00488a50fb6 0xef2022c7bb005e 0x22d443a8137006a)))) (q (q (q (w 0x6842758009114a 0xd6017888b0f76 0x1b52026c1a10099 0x134445409184ce) (w 0x1b12026c7bb005e 0x286c6a4412f80d2 0x1a44e086c50dee 0x1e64253809082c7)) (q (w 0x13409b810102c6 0xdd40d084eb1bde 0x22d4070803506d2 0xbc445804510ea) (w 0x171c10540358f76 0x22d443a803503a2 0x37bc00488a5115e 0x2643dd81a109d6))) (q (q (w 0x230c017888b1182 0x1acc09f8dc2806b 0x14f401a88990946 0x24b201ac0451182) (w 0x22d443a88c3014e 0x68427581370202 0x2294017888b06f2 0xd63dd80350012)) (q (w 0xde403486c50581 0x34841ed8038809b 0x38466d841910ee 0x1140d484a301e2) (w 0x58a01ac0351132 0x864035403980ca 0x19607487da808b 0x1ae4618035067a))))) (q (q (q (q (w 0x28c048c0dd049d 0x141c0f480a0814f 0x28c0c581830852 0x6ac06e80ed10ee) (w 0x2a444a588708143 0x5cc46588c1046a 0xc8c4a4839b02f6 0x37443b821700c2)) (q (w 0x9c404580ed028e 0x45c017888b0a92 0x1ac42b80351186 0xe6c05040618a16) (w 0x1843cc8087077a 0x55c0cd8377022e 0x1ac42b8567006a 0x18601a8065005e))) (q (q (w 0xde45f5885f0785 0x2494336899a80cb 0xac4397806480d7 0x151c2a1851906ee) (w 0x2865aa809080cb 0x99c04280a70ffd 0x230c0f681970f32 0x226442b8e091182)) (q (w 0xd2042c03500c2 0x21604287db01d2 0x6b4051c33b01b5 0x9c41d840a784e2) (w 0xd4045808501b7 0x7b2042c0611132 0x1d9c4604163832e 0xd404281ad0dba)))) (q (q (q (w 0x1f6c3cc80611132 0x2820b3c03501d2 0xd40b380850452 0x45c19587cc810b) (w 0x22640b38087010a 0x342042c03500c2 0x21c2528085130a 0xd4030889902ce)) (q (w 0x1860fa80a0806b 0xd4002833d1165 0x1efc030879c810b 0x1ef418888a680c3) (w 0x1efc0f687a8810f 0x59e07587ae8143 0x15ba072c0e51119 0x1ec0114173883e))) (q (q (w 0x83c3d4417b8106 0x62e20c80168307 0x39418181331095 0x25920cbc02f006a) (w 0x220435a865d0ca2 0xd40728379032e 0x65e017888f005e 0xbc0d5c0091105)) (q (w 0x3941bc819712d6 0x5a0cbc02f006a 0x2cc0cb41e99b4a 0x7bc474819683df) (w 0x7c6275805283df 0x9bc10981f9004d 0xc5c0bd802304ca 0x7e600480f101c2)))))) (q (q (q (q (q (w 0x1f244e5810101ed 0x1974427863703f2 0x214c0cb80070012 0x216c01a884d0342) (w 0x65c0f881ef10b2 0x4f46f7804c8417 0x8c01f80110f16 0x2407880e102f6)) (q (w 0x1362a48ae90f92 0x6844298197000e 0x7bc426820b10b6 0x23b20f7c19703e2) (w 0x5a105c65d0a5e 0x14bc12042359b12 0xd411b8deb0c6e 0x357a120c9f703de))) (q (q (w 0x14bc10585f10946 0x27c6af420b806a 0x20141bc84a3184a 0x197431d85670416) (w 0xc1c0f78241006a 0x2cc42c409f806a 0x214c026884c83df 0x7c40f780070182)) (q (w 0x65c04f86af0d6a 0x68402c404d806a 0x65c04f86b5009a 0x23a442d404d806a) (w 0x27c35a81f1009a 0xd40998197006a 0x845128016809b 0x892010c73d0afe)))) (q (q (q (w 0x16601a80051a56 0x214c004803b109d 0x1c0d084eb16b6 0x4c41488059032e) (w 0x34ac402403b809a 0x1645168124813f 0x4c402682910076 0x320c331403b806a)) (q (w 0x13401a82910076 0x30fc42d40598262 0x164026803b032e 0x1660d480208077) (w 0x129c5918b290045 0x3f408081748183 0x13ac0d08b8515c2 0xd41aa803a824b))) (q (q (w 0x65c092804c82eb 0x13ac2a48ba1161e 0x2fdc4484197832e 0x1fc402641ef8012) (w 0x201401d865103de 0x5d601a819702ea 0x30202cc6b500b1 0x1fc446240c187d2)) (q (w 0x5d4026824711ba 0xee01a803b0ca2 0x216a026cbf71139 0x1f7a0bac7bf02c2) (w 0x1994052838d00ca 0x91c0ba81a303ea 0x152403087bf117a 0xec0b3803502ca))))) (q (q (q (q (w 0x243d94061805e 0x18dc0fc879e80cb 0x1abc3df865d067a 0x29601d803504d2) (w 0x23140bac33d03ed 0xec05287bd032f 0x7e609987a88347 0x7e40b0826910b1)) (q (w 0x68e01a803b0346 0x82e01d87450f7d 0x6f402f861b04c5 0x80c3a280370116) (w 0x14186820b03ea 0x17e03081a3006a 0x7e40b08c8d0211 0xd403081a300be))) (q (q (w 0x77c3de405f8076 0x34d2030c0350076 0x19746ac86371446 0x140428c6a8347) (w 0xb8c1234085806a 0x17c017803b02ce 0xd404286af0346 0x1840cb805f00c2)) (q (w 0xfc07b416780be 0x3a43e4819b0122 0x198442d88530306 0x17c03081650d5e) (w 0x3de01d803502ce 0x59c07b816110b1 0x3de02f803500c2 0xd400281b31165)))) (q (q (q (w 0x2f8469a824682cf 0x59e33e837902ce 0x65e1bc896b00c9 0x5840c141a38076) (w 0xde40d1896b0307 0xec01a80f702ce 0x6b4010405f80be 0x6e44b140218d6a)) (q (w 0x3de01a86b50076 0x18dc07b89f71009 0xb1c35a82a70cba 0x3de01780350076) (w 0x8401a82911459 0x17c163803501ee 0x59e186802f0076 0x59c01087d90f51))) (q (q (w 0xec02f82c70d6a 0xef202fc035005e 0x59e1bc88e10ad6 0x7e405283a30f7a) (w 0xd43df805f00a6 0x159c07b40a58076 0x1ad4332824b0f52 0x29601d8035014a)) (q (w 0xa9c113826902e9 0x17c1d18167006a 0x3de01a82a7044e 0x3b46d589f50f91) (w 0x3dc0b088590116 0x89c13481f50126 0x17c01a80a5054e 0x2940cb8060814b)))))))) (q (q (q (q (q (q (w 0x32c404240618076 0x24c1d18061014a 0x36544b5405f80be 0x17c0c1816101d2) (w 0xd401d8061014a 0x17c01082c680bf 0x184017803b006a 0x2732017c27f0043)) (q (w 0x1a144584035808e 0x11e04a87dc8077 0x17e5cc80fb03f9 0x1862d7809b0b61) (w 0x32aa042c02b1189 0x11442c4095843e 0x84262803b005e 0xe042f18154808b))) (q (q (w 0x1dbc55f81988137 0x17443f08894814b 0x3ee5d0886081ef 0x37e06f83a503e5) (w 0x58616d8b3b0411 0x21620b3c02b1135 0x190c30740bf817e 0x3bc5d641758702)) (q (w 0x15a411740ef86ea 0x17742878737124a 0x16240ea41838cd2 0x66629c82d0832f) (w 0x32645880c90fa9 0x68e16e836f05f1 0x6ce09b80410279 0x1be09b813d00de)))) (q (q (q (w 0xd61d180351361 0x22320efc0550075 0x25c44741f580aa 0x283c607808e812f) (w 0x214410a87d483fb 0x841a9823d0076 0x8264e28bc28407 0xcd4011863f0da5)) (q (w 0x99410e85f303c6 0x271418a41e38432 0x212c10c80e103c6 0x80c104888d0f9e) (w 0x8411e81a106a6 0x1e443598b7683c7 0x72412882670f36 0xf040c7819d122e))) (q (q (w 0xd40bf8a970a82 0xd0c17c81fb06d2 0xc3416d83a31362 0x226a0bfc0210cb2) (w 0x9d20cec1fd00aa 0x1acc15a8c870c0e 0x7f4292801683fb 0x195425186b31592)) (q (w 0x1f3c42588810432 0x3240bf819d111a 0x8220bfc23d03c6 0x223c459819d8342) (w 0x57c031840683c7 0x231445b889d0376 0x5fc45981e3111e 0x5fe02a805282bf))))) (q (q (q (q (w 0x7f601081e389de 0x86432a8ac903d1 0x5ac359813f001e 0x84277805303fa) (w 0x13bc02981df03ea 0x283a0afc02102be 0x221c45e86a70a82 0x57c2ea85d11156)) (q (w 0x28340bd833882bf 0x1c434885d07f2 0x5a0afc15f03bf 0x303c07880e105da) (w 0x16c00b41fd9346 0x16e50785630ac2 0xa5c0fd854115b9 0x294a0fdc3a31362))) (q (q (w 0x3c4070802302f6 0x1140b3823d008e 0x131401d86d1056e 0x116462802109da) (w 0x57e010815f0056 0xdd415d89430191 0x4160af805b020a 0x2f0c19c80830b55)) (q (w 0x13bc0fa80528407 0x26740e48c7683eb 0x2640af837519fa 0x8416d81050076) (w 0x1e3c70182c28413 0x97411e8c610f9e 0x1acc0f4420b86ea 0x14c09f8ac902d6)))) (q (q (q (w 0x212c32a821909de 0x212c10580210132 0x2640ef82090132 0x84082803b02be) (w 0x57c022888c82bf 0x73c02f4045820a 0x1c45588b3122e 0xfe40fd405f861a)) (q (w 0x57e022805f020b 0x1f7c5e180f110d9 0x57c45e8097047a 0x84262804500be) (w 0x214202fc30d000e 0xb3a04bc05f05f6 0xcbc05e415f893a 0x674430884d047a))) (q (q (w 0x131415684b300aa 0x15c4404856e817b 0x7cc31a866f0d46 0x32c62182310b16) (w 0x1040bb82df1bce 0x95411e8137027a 0x1060d082f70e8e 0x78c02f80bd012d)) (q (w 0x2e0c3ee405f8042 0x48c44d802301e2 0x2f0c02a81dd01f2 0x17c45881f50966) (w 0x10202fc021098a 0x1e3a020c85d110e 0x8f43e78d8f1142 0x104440885d110e)))))) (q (q (q (q (w 0x17c01d8099008a 0x172c3f440418042 0x8400486b31106 0x10427780530a5e) (w 0x17c01d8099008a 0x26444740418042 0x8402f803b0082 0x1e6c1cd8bb68083)) (q (w 0x11c1618e03012a 0x2cc11e8287017e 0x21e401d80450cb2 0x10444684ed1172) (w 0x104462802100be 0x11617d87c88083 0x35407c8bcf0331 0x8427781571706))) (q (q (w 0xab202fc6570966 0xda40b04095856e 0xe8c5cc80ef077a 0x25e186800705aa) (w 0x1c04b88bd04e5 0x684277830d06b6 0xaba05ec021098a 0x351406ac58915f2)) (q (w 0x1bc086806905be 0x1b1c39586e30dd6 0x6cc37d86f70d9e 0x2b44d58137027a) (w 0x37c0d0802109de 0x1be05e84c500d3 0x5a40118715109d 0x11429e80f101c2)))) (q (q (q (w 0x1bc2e280df8966 0x2f401084ef047a 0x1c54161804480df 0x12cc037800700be) (w 0x8402080bd012a 0x1c54070819e808b 0x8f43ef84b301e2 0x254022887d10b6)) (q (w 0x8402084ef017a 0x2d6c1ad8096808b 0x1be0d0802109de 0x1a6010802b00d2) (w 0xac03485c50355 0x25402280410042 0x1a6020802100de 0x13bc186800704e5))) (q (q (w 0xadc443406f8042 0x436015888e812f 0x11602280690042 0xa601085c90051) (w 0x8f401481d101bd 0x13bc5f080950342 0x1a601080450082 0x1c5cf805f01bd)) (w 0x840208be100d2 0x5f808a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5755942663878540451868),(2,2040039),(3,1491011),(4,229),(7,9335065928873150455894),(8,8412368394333375078440),(9,1876021),(10,14429905049),(11,14631420108),(12,9187446923794593243177),(13,55011880654046567466442777),(14,6752314561083103805493),(15,563003285641379869),(16,983093),(17,9798992004),(19,792724804889280552),(20,21103644623545773455441665013965914137),(21,16979533911),(22,14161658060),(23,3763527634444456624153),(24,9076694405056833142919),(25,1008924522151878681),(26,2576128493781839114672293441536040),(27,1351806),(28,21103644531929142792925091319924269065),(29,1035945570361876582),(30,16711606324),(32,684615319926775833),(33,36573806527533659726225415),(34,76470166459323386668843033),(35,963856090486743068),(36,36573695783999581769146393),(38,136905707470944),(39,609136020495963651069638131753),(40,12281348129),(41,15033172057),(42,1843415),(43,14429438048),(44,16711950493),(45,1040449721623552040),(46,1008890437694128215),(47,626462645249588929153707974681),(48,18279035134983241956529536283118501928),(50,10201366552),(51,136901613223976),(53,20771337609744868921526411569718984733),(54,80273342496892),(55,3911173667718049472537),(56,963856090553565245),(57,100615448461398),(59,689131016530862120),(61,9195020328),(63,1139511322648936488),(65,9195003944),(66,69277555040343),(67,138546787418136),(68,9731907624),(69,10268778536),(70,8301863579623441440808),(71,122609976574048),(72,1253510),(73,8456511577),(74,68177841971254),(75,117656066662507),(76,1139537709519003701),(77,572025878931218477),(79,136901546704992),(80,6715299458695261560856),(81,6789226065828122107944),(82,8032148676692188641883245681147970),(83,1013410531740393512),(84,7315234848),(85,6789149506826500636681),(86,483381),(87,8523364136589279535144),(88,69520023849405603923410984),(89,572004985123282969),(90,418865005472260125),(91,314473646126955815360006520848),(92,314474552821496188159308242969),(93,7895909094916935655510),(94,7932563875786731724825),(95,963870384137904182),(96,9799082055),(97,8228184702363708260488),(99,468430992873742368),(100,1035896090862026780),(102,8389484597),(103,314474552821496188160113655825),(104,74961702841846459052204152),(105,8412399913477949693976),(106,29781374234875278603019586823557245756474789199897),(107,125909182677128),(108,4612235524109293625421),(109,1013410531741073448),(113,1204276),(114,136903559970902),(115,4686036000757518884886),(117,117658012811350),(119,69822679785517),(121,4161118240),(122,1089588),(123,1008876143908839511),(125,1008876141425647683),(130,1040449719945846837),(131,1040435979809603719),(132,100065826226204),(133,84023517582450822507331602),(134,139102583242873),(135,139104865755256),(136,824242854582845560),(137,1139534415145410646),(138,6815189237636387852392966971310156),(141,8523224525002375233576),(142,7047480478460130828312),(144,9076653868811560468627),(146,314468810091766577252182335513),(147,123155570753623),(148,8264825971336519598121),(150,968374534258720808),(151,122406174318798821029650438),(153,16711606312),(156,1076469719328677989),(159,16980385997),(160,123709957603485),(161,21103725760616665366321801553984733228),(162,139103120842951),(164,698236568946338024480699547666),(165,123709823770769),(166,85771571437601),(167,8522967785732781301785),(168,75566055071195379099197597),(169,8523220017553651859496),(170,69827377856572),(173,84121095692341),(174,8117513234126059266101),(175,14631444625),(177,572025875844014097),(178,548888),(179,1008874494372872279),(182,4021840609816753848364),(183,609131485880437457291767218296),(184,20106622147804563773335467650491498502),(185,20605184110272963806008957879328178204),(186,8389042221),(188,684613670861070360),(189,9799016488),(190,4686036000755170074677),(191,14429192281),(192,123709756670105),(193,21104029996760417688593852319094128684),(194,33551455035463848864268334),(195,69825297080375),(196,1253428),(197,1013424279193747616),(198,3800452665933490757639),(200,122106193817080500637327413),(203,4612154449420261695533),(207,657599221734514728),(209,3959857181),(211,396364601467985942),(213,14362116182),(216,4686036001306402545743),(217,48380659310599),(218,572025875844014105),(219,262463237818372264577114095620),(220,77380587633821038034722840),(221,127008694263944),(222,828759099466383400),(223,139104932864184),(224,4612136420175123955756),(225,20937795367649191050651043086161362988),(226,69827377463343),(227,846777896961876020),(229,8523364120095464931460),(230,1126021967399051398),(234,4612154448320548741165),(235,3984965149814423920645),(237,4612235510914550005837),(239,56080864927784),(240,123159664861280),(242,74355727132368820700774440),(243,69827377815599),(245,423386749323124755),(246,572025875844038685),(247,136905707257952),(248,123151275712537),(249,53330475089945),(251,138548733771804),(252,1121479873723170840),(254,16980304029),(256,1416267481563032150044170803849518105005195296),(257,1040449723704524840),(258,16711950519),(259,572013781216280623),(262,274853519207667371243443904518),(263,100065826603062),(264,100617059360808),(265,96218475716648),(266,14429905053),(267,100616522227752),(268,127005875298344),(269,14430101657),(272,16980353159),(273,828753601908244520),(276,1116994424627699753),(277,24741763350557),(278,8264789916146993438745),(279,69827377455136),(281,172884213733463819398723349341585698930732),(282,1153045214430707916),(283,138555177050236),(284,689119468974743604),(285,262463237929061735117839589380),(286,3911106096681074270233),(287,12483674284),(289,262470492037476332793326116896),(290,1135033558257049705),(291,1032292),(292,1035951067718557792),(294,1286196),(297,1116994424628510761),(299,828759099600601128),(300,9297861658262689742901),(301,4686022487208985485344),(303,16912310325),(304,12483698728),(305,114362498097192),(310,684615321202122776),(311,11879702568),(312,101717107744808),(315,1008924526312685620),(318,101717106917416),(320,53882311630898),(321,139100905914420),(322,101715093651496),(323,1116994422614433833),(324,123155772538913),(325,119688342092256459813625888),(326,38085074311363111413989420),(327,309517050045350568685744750617),(329,119995037722297792964403225),(330,571983915489628299758756618280),(332,108864805740584),(333,1116978479696379937),(335,4686022491058282971183),(336,8389091381),(337,968386630028066840),(340,7895895583015924326453),(342,7181353014),(344,563005484933161020),(345,544988887333396509),(347,68177841971287),(348,67706597951743497194602537),(349,29140078272537),(350,8389361717),(353,1286278),(354,824242854582878340),(355,123159664394264),(356,9335178516666354425909),(358,8301863592267556634664),(361,13758570536),(362,8523702358),(363,1108009217821139097),(364,68723033874464),(370,85772108619829),(371,569517404623305264304799858729),(372,12282388532),(373,688326097714452092432729432082),(376,2576175538225075449395465035399212),(377,1121519466946986080),(378,123709890969806),(381,16980304055),(383,122609976590540),(384,13355761716),(386,12685090868),(388,12819292332),(389,1112492474402897972),(391,127008022667399),(392,1876121),(393,127007485730952),(397,1153060607593136180),(398,136901614051380),(399,68723637723161),(400,74355690216362675144196128),(401,855785096552431766),(408,101717107744820),(409,136901614297140),(411,118210855846020),(414,572010482681421853),(415,1135025315879288860),(416,1035946118641090614),(417,1116994424628510773),(421,846777897297674292),(424,33539064520742),(427,42540407596906095893924705193504989225),(428,571990141984759834),(429,3246874684091592286213),(430,1002758031399220268504866406404),(441,68725651234845),(445,38387859362265204514856985),(450,69822218338743176177320023),(451,40805157576637211346378798),(452,172883549119423825795374509357121922973700),(456,8993013784),(458,468429893160804397),(469,2535541388632694828196128170147872),(473,1153060607593127988),(479,1008890435613466677),(485,138548934533173),(499,68723168157732),(503,1468220762757849094),(504,1468229558850871302),(511,8523251547150365147188),(524,123709756670112),(526,34088820146205),(540,463904850170945558),(544,436900846807654432),(546,4095636594410358423596),(557,1130521714037350462),(559,3837386686477556654159),(569,136903627317300),(577,138546787024920),(585,123707272642614),(586,4685909892270431789088),(592,172881056634407381060385878236638594039840),(600,1751949738842415122),(606,117658012532764),(623,122060220711062),(637,4058752127208774164559),(638,572025875844210733),(644,34088887230489),(661,1139540462795194525),(707,101165808427143),(713,4685968447862754230310),(730,125354594041884),(742,11053788212023593901830770188056120536301184368644),(750,572024229798355023),(755,314474552378742799696000467005),(768,1648378493358686254),(776,4686036000755170132021),(789,982950990770654189054752661522),(798,4685941425714160394281),(800,140754468741339),(837,38388006936220543708807228),(842,24740957986833),(847,69822142816288),(860,76170628674978484178911356),(861,3247018808627530489881),(862,1769950938648330244),(865,1751958533056086060),(866,1823994134176776196),(867,3318039),(868,1842008532686258180),(872,68177841807427),(876,1139533865389334624),(879,3318043),(881,3252517),(883,1139536064412590180),(888,68722496970784),(889,1769972931565568044),(890,14646976032994075500562),(891,1783483730447679532),(893,1819512527466643500),(894,1842030525603495980),(897,463926289976598566),(902,69827176546359),(906,118211594346631),(908,69826370789398),(910,3837377657284981891077),(912,3318085),(916,3252551),(917,3318087),(921,14610298737421724516418),(922,1837518131762454546),(923,2576128491365168170659189658861612),(929,3318097),(930,69827377741879),(934,69826370822199),(935,98531513050719486512644174),(947,68722228437009),(948,4686036001857030864941),(958,97927455969281793736343561),(964,68727664525357),(969,69827377741871),(977,824242854582845526),(979,68010194902612204447858742),(995,8228216244057733791768),(1004,17181909175),(1008,572025879535558743),(1011,8412152194057900466201),(1016,68726255165481),(1025,3247018792682598375431),(1026,138555176222816),(1030,4686017983609626615833),(1037,9445868003702574022853),(1050,55011880739619910873448502),(1059,68723033800733),(1081,10268680253),(1105,1002758030624344427418381074438),(1117,68727664844845),(1119,572025878663061551),(1123,6166070411768060624722711290257413),(1124,7869792818474800940334280398282757),(1125,69827377741886),(1129,3247018808627530489878),(1131,572017629976780822),(1134,16980582646),(1135,34088551882774),(1136,69827377725500),(1138,3557179421),(1149,4464548966684452061216),(1155,1819512527667970077),(1170,262470492037476332793191841836),(1174,563003283896442905),(1180,135254360342663),(1185,53330340872217),(1187,69825498669118),(1191,29140279623709),(1200,563017030140600349),(1201,4026982453),(1205,55529364168745),(1207,4095641094161963606038),(1211,69822679760934),(1218,1679496),(1229,68727664812061),(1232,4685909892270431813702),(1237,3557138464),(1242,9445868003702574022860),(1248,1787965337157812228),(1249,4686022489958167199788),(1260,12818284576),(1264,69820151992637105270931511),(1268,31133086873885328309297177),(1274,572025878662783005),(1275,8389058613),(1277,68722698199065),(1280,17282012711237326575327518455906025508),(1282,936844940499099784),(1293,1819524075560099884),(1302,16711950520),(1318,15101116552),(1321,127008693616775),(1322,1135007172124975158),(1323,1135033560404377661),(1326,16711868600),(1331,396364599655661593),(1335,14647012062339038109700),(1337,572024229395554366),(1340,34088551653395),(1342,34088887230481),(1344,307041168527758110209454997532),(1350,69822679760918),(1355,69822679752751),(1359,14899929223),(1361,16912310332),(1378,32039854998555396720312336),(1387,69827377766429),(1391,262462330902642123870004674578),(1392,396339309344661509),(1395,55528894308381),(1399,127008492937366),(1403,486445391383175204),(1412,8523595835),(1413,68723637747741),(1424,69822679744544),(1426,6778429485),(1431,69827377872990),(1441,68727664902197),(1453,572010484828921881),(1456,135254360244374),(1466,4612122917624928198688),(1471,15101100168),(1477,69827377520690),(1481,123709823770784),(1484,69822679785494),(1488,572010484896292931),(1490,441397847553171511),(1491,53330475188253),(1495,69827377725469),(1497,463926291520200745),(1505,15503909014),(1510,3691421725),(1520,572013781216305193),(1527,572007186361409558),(1530,423386749323370515),(1539,572025878663061559),(1542,14430101639),(1543,16980304077),(1548,727940178971584252433408524294),(1550,981897982155882520),(1552,3468384250457521315862),(1553,4464548966684787662880),(1554,15101214925),(1559,121504558719036),(1562,55529028624425),(1565,3837386660635610390535),(1572,396364600662237203),(1586,69826371084375),(1588,2576128491667288936085707345477676),(1589,126454105686044),(1592,8486529194685113376822),(1600,262460819745340580137078677510),(1604,262474421489161483201370275844),(1606,563003286044213277),(1610,262472305979671133941301526556),(1619,572025878663061566),(1621,855785096552431751),(1625,6715317484645489082421),(1649,1819512527668027438),(1654,88520953921552),(1660,981897982155915292),(1665,105015642824869),(1668,1008906931979452512),(1676,1116993323036344440),(1685,16980582584),(1697,3837377655635714449413),(1698,10773348928149529100292),(1705,16980336836),(1711,77379554481075717401919542),(1712,15503843494),(1727,69823015346208),(1738,819740898182479925),(1752,1130507972356915350),(1755,48380457984022),(1770,1035953267077488745),(1774,8486529178192438960152),(1779,3557064723),(1780,37480722140568683440119854),(1783,396364598112100371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2725057 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x744034c0090dcd 0x2f8404a81a10052 0x217206fc02109de 0x8402f80df0da2) (w 0xb9a02fc0450082 0x1f7c25980f10e2a 0x2f445e885b047a 0x43401084ef0b4e)) (q (w 0xa1c02f887d0042 0x1040108659008a 0x57c1168136808b 0x3c42078d530fa2) (w 0x48c0bd819f07c2 0x51454f84df01f2 0x14c6078021011e 0xe942c9405f80aa))) (q (q (w 0x23e2e485ff03fe 0x1b1c01c82eb0269 0x18c416f8a1b016e 0x68c4a783bd0c5a) (w 0x64c5e682bb11ca 0x13ea01cc2d506ee 0x1c340a186ad0c52 0xfba05ec3a305aa)) (q (w 0x1cac0308c190bfa 0x18637986e90df6 0x1d6202fc04500bd 0x11943a785510e52) (w 0x1ab4314866f0b5e 0x37e2ff83a50d52 0x3a091cb2500c1 0x4d6010830d0166)))) (q (q (q (w 0x220c2c480ad0245 0x5ec011803f01ae 0x1f3c29780e101e2 0x1b6409a80970072) (w 0x3f409740398042 0x13b409b813d0366 0x840158038812f 0xe401580de8073)) (q (w 0x104022805f0042 0x169c02a82488073 0x1040108039008a 0x8401c85c500d2) (w 0x15442e40398082 0x84368886100bf 0x3c4027802281af 0x12cc32b87150fa2))) (q (q (w 0x169c029884d047a 0x35c5f0809500aa 0x13e01080690042 0x11244b58de902e1) (w 0x2ecc61d8de715ee 0x23c06b804f03a2 0xe414380210b92 0x10402280d70cb2)) (q (w 0x15c08640398042 0xe602280390042 0x1bc11e833f10b1 0x8427788b910f2) (w 0x1042022c0390082 0x5ec1f480091036 0x319407089a10bf6 0x5cc3ee8485095a))))) (q (q (q (q (w 0x8f435b84950ae2 0x22e443c86590342 0x11444685490ace 0x13e010803909de) (w 0x13c43c88b90249 0x11601c8045111a 0x5ec0a089850d71 0x1f7429881a901c2)) (q (w 0x13b445c8879047a 0x8444d8055111a 0xa41dc8170809f 0x2ecc4b581eb087a) (w 0x229c2a086b903a2 0x6a401f80090282 0x13c12c85310586 0x10402a888d09da))) (q (q (w 0x226c45c88790042 0xe44628039008a 0xe62b182fe8053 0x33405c8ba103bd) (w 0x10601084ef0052 0x24b41ad823b0275 0xafc13c81bd00c6 0xf9c1a189430392)) (q (w 0x842778659061a 0x1160d0802906f2 0x11442d8203111d 0x1040ef88b3117a) (w 0x13e150828c808b 0x250c16c829d005e 0xde40d0892d019a 0xbe0148041008a)))) (q (q (q (w 0x1ba414785c501a9 0xa8437d86f30e56 0x250c16c806f053a 0xde40d0892d019a) (w 0x84277802f0052 0x2e8407b80b88083 0x11601084ef0ace 0x15e2a3845f0ae1)) (q (w 0xb64037829d009d 0x68449680cd1286 0xbc020804506f2 0xd04442402f8052) (w 0x11607e89c08083 0x2fbc268810107e1 0x1474211854d095a 0x5d437e872d0ea6))) (q (q (w 0x112c0e280cd015a 0x13b41bc88e102aa 0x18c0a9404f8042 0xafc43481c9027a) (w 0x8f442381930036 0x2cc027815713f6 0x6e01084ed019a 0x5ec0118a531165)) (q (w 0x13e3ef80f101c2 0x334027887d0479 0x6c44e802109da 0x6da00dc029005e) (w 0x13b4212854d031a 0x2c60c404f8042 0x171402789251912 0x18c416f81d90dd2)))))) (q (q (q (q (q (w 0xbe417e86f302da 0x79c06680ad02ea 0x55422581b10166 0x84276837911c2) (w 0x150433c81508017 0x9c268801704c2 0x85c25f83e907ee 0x8c4c28b7f082a)) (q (w 0x3c407084a302f6 0x70a013c85b0fbe 0x1241e484210b8a 0x18cc0e48027047a) (w 0x5d417c82fd0a1a 0xde44fb80ad057a 0x227401084ed019a 0xa4017801b0016))) (q (q (w 0x128c4c2818a8017 0x6a40708b9302f6 0x6e02a87cf0a62 0x5744ec8db10399) (w 0xb9410c8017005a 0x6c1bc819302ae 0xc82013c0290016 0x26140418073003a)) (q (w 0x19540ab8d61004e 0x258c24980410432 0xbc00d83790326 0xcb2013c00b0052) (w 0x26140418073003a 0x15641de80170736 0x9c29082f4803b 0x86432a8d61003a)))) (q (q (q (w 0x258c24981570082 0xbc00d83790326 0x8ca00ec0290016 0x65c289851b073e) (w 0xde42e288e1077a 0x740d580278042 0x258c156805f00aa 0xa41bc801b0326)) (q (w 0x854426401d8016 0x220411e87d113ee 0x7444a805310c2 0x760058029005e) (w 0xb644e8055111d 0x2e017800b003a 0x14a00ec7f10355 0x5d40e0402f89de))) (q (q (w 0x2d0c0e2844b0083 0x19a43f8837911c2 0x91a024c00b0052 0x12400580290fe2) (w 0x145414f81828017 0x37742c488e1032e 0x194004805b0f6a 0x1efc33487b702ca)) (q (w 0x2c02a87b10042 0xa600587af06f2 0x1efc17d8d7f0f51 0x1ef40fe82890016) (w 0x2c3d7802900aa 0x1241bb879e8093 0x18540dc404f8016 0x123c00b86750a56))))) (q (q (q (q (w 0x3840bd8337082a 0x2c3de82a301e2 0xa4024804f06ce 0x2f2014c00b0f5e) (w 0xbbc090404981de 0x294c1f08022809f 0x13a02dc17b16fe 0x13e32a8219023a)) (q (w 0x2241898985002d 0x58c0c7877f0832 0x13c3d484a30142 0xa404c87bd00b6) (w 0x1e7a02fc00b0042 0x1ec402d805f01c2 0x8641c2405f8016 0x1a460387a880d3))) (q (q (w 0x1ef4010805f09d2 0x1efc00580290132 0xa84119405f8016 0x2c3db81650a26) (w 0x1e7c1c382c280df 0x23845a185e100de 0x1edc0b28379038a 0x9b4334858903aa)) (q (w 0x5e403280210016 0xa43df80210016 0xa6005805f0f6a 0x1ea202fc00b01a6) (w 0x2c01482fb186a 0x1ebc3d9805f0f7a 0x9b202fc0090016 0xa402f800b0fe2)))) (q (q (q (w 0x2e00580650042 0x22c0f280ed0f45 0xa610c865504e2 0x17e0f081131119) (w 0x196005808b01b5 0x194425817d111d 0x17c005813102ca 0x6ea02fc00b03c2)) (q (w 0x19602f800b0116 0x47c1cd82d7064d 0xddc53e406f8cae 0x1e5403786110192) (w 0x594138811f011a 0x322037c00b0262 0x1bc42889f7179a 0x19602f80651166))) (q (q (w 0x2bc42681051139 0x17c032800b1126 0xfd40c0801680bf 0x22c2518a4d05a6) (w 0x17c00581270016 0x2c07483ca80cb 0x17c053812680df 0x27dc01d40838016)) (q (w 0x19442884c50042 0x212a02fc08300be 0x72a014c00b0052 0xfe4187829907c2) (w 0x2c01480658116 0x79407682c48053 0x216c13882190caa 0x422041c00b0116))))))) (q (q (q (q (q (q (w 0x20c03480bf13ea 0x2c01484c509d2 0xa601085a700be 0x84034c0e9008d) (w 0x1ab42a08aef0016 0xbe41b48035054a 0xcf4077897705aa 0x169c02f88df01f2)) (q (w 0x5f401483a305b6 0x169c005813102ca 0x19444740358052 0x2f3401440658016) (w 0x19401589f703ee 0x19600580290042 0x13a44f04035806a 0xa403283a3006a))) (q (q (w 0xa62d3805f0042 0x22c201ac0370379 0x1ba02fc02913ee 0x2a032c0210056) (w 0x1a2032c0650552 0x2c0328083979a 0x28c00540658042 0x23600f81088113)) (q (w 0x90a032c06510b5 0x4c40b283ab0a2a 0x33b2047c3790016 0x23c2a388fb090e) (w 0x13a400f8b7504be 0x84015813102ca 0x2c1388089031e 0x9c40458034811f)))) (q (q (q (w 0x63c1bc83c3057e 0x2c03282710112 0x223c010802b118a 0x153405a8c94806b) (w 0xef42e7844b0a9e 0x5940aa88e11196 0xe8c1bc800b0262 0x179c36f814880cb)) (q (w 0x61c0c885dd05e2 0x17c27e8bf512c6 0x13a4005813102ca 0x19a401086ab0fc2) (w 0xbc4470405f8a92 0x83c1bc8b090136 0x1f840ed805f10a2 0x13a42a4896104be))) (q (q (w 0xa4005813102ca 0x17e01086690056 0x1e9a032c03500ca 0x128c28681ad0302) (w 0x1941bc88e105a6 0x2c01a805f03c2 0xac03780be80bf 0x78202fc05f0042)) (q (w 0x17c0478065814e 0x4e44da408b8016 0x1adc24282d304c6 0x19642b3854911f6) (w 0xa4122803b006a 0x63c09880870622 0x84015808b0112 0x194005805f04e2))))) (q (q (q (q (w 0x12f202fc05f0016 0x224441818f004e 0x27dc42582710622 0xd4005813102ca) (w 0xa402f8885110e 0x9c041800a804f 0x37403640358042 0x45c19180ed042e)) (q (w 0x1f3c1bb83bd0736 0x9c4044818f01d2 0x2c0138035017e 0x95a013c05f0042) (w 0xd619182231a06 0x17e42d815b0015 0x4c40b289f70119 0x440a640658016))) (q (q (w 0x1a8407681731966 0x162431a80490bfa 0x32c03b8d450b22 0x1b8c08580c50006) (w 0x81c67186f70d8e 0xbe41b480e90faa 0x2f340778b99128e 0x4c40b282db0746)) (q (w 0x17c01482d50016 0xe0328027098a 0x1624048803f00c1 0xe941cf89ab041e) (w 0x1f246ca819b174e 0xc008c85101d2 0x2c01484c505aa 0x2132001c05f004e)))) (q (q (q (w 0x1541df403f8926 0x9c00582db05f2 0x9c2628003007e 0x2442b08a9e8007) (w 0x3a4164821b19f2 0x116c5e684b300de 0x17c1d18b9901f2 0xb5400880270016)) (q (w 0x9c0058029098a 0x9c001817f00be 0x462d6870c8007 0xfe00583110b69) (w 0x2c63580210b8a 0x126001833d0052 0x15401080290491 0x1260018049004e))) (q (q (w 0x84001831118e1 0x126024800b0052 0xc02483111ba9 0xe01080290016) (w 0xc00ac0150015 0x2f843ea4003804e 0x83a013c0030f92 0xddc4b182fd03a2)) (q (w 0xc00580e9004e 0x23940d287de804f 0x51c013885b05b6 0xc01086590452) (w 0x2c08c8bc30016 0x8c06e800a804f 0x2c013808100f2 0xc444544015802a)))))) (q (q (q (q (q (w 0xa6074800a804f 0x540148ae70f9d 0x8400986e70006 0xa009c015111a) (w 0x4e0098015003a 0x2c010801500d1 0xfc3f88002802b 0x2b9c0434015802a)) (q (w 0x4c01580030262 0x4e010800b002a 0x23840e2851b0081 0xe0c4b580270706) (w 0x2c00180150026 0x7ca005c24d0007 0x6843c48a730402 0x19a418680070746))) (q (q (w 0x5600180e28027 0x7600181890f51 0x5b2010c0030311 0x4f2013c51b0152) (w 0x9f402889fb0156 0x15413b40298006 0x1f4011403f8006 0xc182404180ea)) (q (w 0x17e00180f48093 0xd2a030c00305d1 0xc14140658006 0x1b600186f480d3) (w 0x2a02037c00315bd 0xc3f340758006 0x1e600181c680ef 0xc0203ec0030765)))) (q (q (q (w 0xc18540818006 0x21e00183fe8107 0x11ca044c0030635 0xc11c408b8006) (w 0x23e0018390811b 0x120a01ec0030079 0xc19840998006 0x28600183328137)) (q (w 0x19a051c0030639 0xc14240678006 0x1460018050814f 0x1fa054c00304f9) (w 0xc096407f8006 0xe00182b88157 0x2302048c5870121 0x6b404840ad900a))) (q (q (w 0xf241e685b28123 0x125415984a0815f 0x2a7c01140b38a92 0x2c3cf40b580be) (w 0x2d460687c68173 0x846078015011e 0x19a44cd80b8811f 0x23e010808f0132)) (q (w 0x1eba05cc0210f75 0x1f72047c08f0042 0x1dc16a801306f6 0xe405a40bd8012) (w 0x2f401ccc0f002a 0x232453740b58016 0xdac09b86f70d86 0xef454b82d504f6))))) (q (q (q (q (w 0x216205ec3a31642 0x2c01c87c9003e 0xce01980b5000e 0xe43ed8ad71181) (w 0xce04780330016 0x1cd437f88c70d91 0x240d080770962 0x2e942c4820c816b)) (q (w 0xd443a6825b016a 0x3fc13d80750ce2 0xef453c8a97128e 0x4c0f980bd026e) (w 0x220c44383a3005e 0x684019884b1116 0x24047800700ee 0xce01c889a8027))) (q (q (w 0xcc1bf800b0fa1 0xa22019c3a3077a 0x220401080330016 0x8a009c013109a) (w 0x202019c01500f2 0x4ac32b8b611272 0x17c01140758966 0x1d40094079802a)) (q (w 0x85c034803280eb 0x1fc18483230422 0x1f3a019c0a900c2 0xcc446801f0016) (w 0x1dc017805f00e6 0x217444580210f5e 0xbe004801300ea 0x2202039c0ab00f1)))) (q (q (q (w 0x4e009802f007e 0x4c017c06714b9 0xfc05d80e4807f 0x220201fc0130016) (w 0xbe01f8013005e 0x1dc04c8ad70f3d 0xbc52e80090146 0x2c32788dd0026)) (q (w 0x17c0b7403f8026 0x1d6327865900c2 0xbca03fc08b0025 0xa243e8801303da) (w 0x1fe01f807f0016 0x2134050801900e9 0x4c01f802f00fe 0x3ac03b87ae8033))) (q (q (w 0xbc44080130cb2 0x2e2009c0090032 0x6600980990056 0x62017cc070025) (w 0x4c5ad8013180e 0x1d60158098807f 0x215c07681110065 0x4c04c80750f76)) (q (w 0x1d0c08a407f807e 0x1da40ed8a1b05e2 0x2cbc1cf85d10bfa 0x15242e285891196) (w 0x1f4a040c4e90cd2 0x594040808b8016 0x242748549191a 0x2a408e83248103)))))))) (q (q (q (q (q (q (q (w 0x1ea410c865500c2 0x2e404080210f6a 0x1fe01f801300fe 0xacc05986951589) (w 0x110447d800b008e 0x229c0d08057018e 0x1524262802b048a 0x15e00485a70da2)) (q (w 0x20605482171955 0x2a402b82950075 0x15242628095017e 0x1ec30b825680af) (w 0x1a404480790d3a 0x5ea047c23f0cee 0x23c1378257002a 0x17c68c8032811f))) (q (q (w 0xfc02b88c110ae 0xce009807f03e2 0x23ec067850f1589 0x3ec07b825b101a) (w 0x7c42a481a103b6 0xcc03f86690026 0x15e00587da807f 0x7c4019803f191a)) (q (w 0xce009854900fe 0xcc04c80671a55 0x216201fc01316b6 0xfc0338d2b0266) (w 0x2ebc3cf403f8066 0xbe017803e80ff 0x7e4046887311c1 0x2560058834811b)))) (q (q (q (w 0x2340f885490266 0xbc01f80330026 0x16b4381806e805f 0x251c632828109a2) (w 0xce2c48549095a 0x684220862b0e65 0x11146a189c0807f 0x19bc6328033014a)) (q (w 0x12544068441007e 0x1a7c40181eb1612 0x229c45c88790b96 0x240d085491182) (w 0xfe0d0822a8067 0x2361d2839f0ded 0xfc0d0841d0515 0x22d4149803f011a))) (q (q (w 0x7c4019802b00ae 0x4c00c8b5b0026 0x13a405c4019805e 0x143c39b40338026) (w 0x22fc378825b1846 0xfe2a4866903b6 0x3dc01f80510129 0x5940098549180e)) (q (w 0x6401780330172 0x3ec07b803e8067 0xbc42b7403f8026 0x9402240578a92) (w 0x119c011880309ae 0x15c45789c3020e 0x68445d88750fc2 0x2294603885700c2))))) (q (q (q (q (w 0x38400486690a92 0x329c1cd839f0dee 0x32343ed88bb116a 0x243348549114a) (w 0x15240d0803f0f26 0xbc019801303e2 0x28c33240198032 0x124110869a804b)) (q (w 0x1abc46e8d2b0c6e 0x6404c802f80f2 0x2d6c01788588067 0x640098033007a) (w 0x1d1401e801c805f 0xbc00c80130a92 0x15246038094803b 0x7400981f1007a))) (q (q (w 0x229a00cc02f0032 0x7600488a50dce 0x27a409480150181 0xb1c1d1809f00ce) (w 0x1444984c500a6 0x4c0b3889900ba 0x28404f402f8032 0x59c44c802f109a)) (q (w 0x39a017c0190026 0xe8c38c88d312de 0xb1c44880338206 0x4c00c8053098a) (w 0x6c4449403f8012 0x144c1cd8925010e 0x23841de81c50a36 0x342400587d106fe)))) (q (q (q (w 0x225443080a900be 0x8bc44886691176 0x64017805300a2 0x2802022c0090026) (w 0x74c38e8635095a 0x6c46f786c500da 0x200c00188610b12 0x1bdc37d84c5058e)) (q (w 0x224433488bb0d3e 0x2134028822f112a 0x24009801900a6 0x31240d383f08007) (w 0x15e40180fd095e 0x1bec39580031146 0x8bc022869f1006 0x22ec01f884d00a2))) (q (q (w 0x14c26282c71122 0xbc334889510c2 0xe00480130032 0x14c46980110631) (w 0x131400c82c70206 0xbc33483a30026 0x4600c80051126 0x2264008803d1099)) (q (w 0x154001c0190006 0x4e00488830023 0x18dc00cc0490d35 0x740df852f03de) (w 0x229c3598013098a 0x7600480030ace 0x1eca017c5c90c79 0x111201fc0090042)))))) (q (q (q (q (q (w 0x153c15285ad05c2 0x1c343c48319151a 0xe8c08187450d76 0x4c01f84ed0cd2) (w 0x9c0aa403f803a 0x144117837f11c2 0x2400e803f109e 0x22c00e837f038a)) (q (w 0x943d9401d8012 0x9600480030d6a 0x1ad421c80670cc9 0xe8c002889f0006) (w 0x229400480250206 0x4e0048013003a 0x1ad400987d9109d 0x2400e88a50006))) (q (q (w 0xc02a87ae8027 0x3c446401d8042 0x3e18680110006 0x2c3e780710a11) (w 0x4400783a3003a 0x14bc09f8234801f 0xc44686b30c82 0x6c00140258022)) (q (w 0x5404080228037 0xef402f80278736 0x212c028801b06fe 0x5c02089848037) (w 0x6bc0a580150832 0x1d9c470878f0a1a 0x6c00587cf00e2 0x128c0088025001e)))) (q (q (q (w 0xafc08d400f8006 0x14409d83c100c6 0xc941cd832901f2 0x18405486550432) (w 0xfe00a805a8037 0x4400780591115 0x6d43e740458006 0x8144258025008a)) (q (w 0xc00e800f1116 0x5641ac400f8022 0xef434582330023 0x1e7c03f837f0a36) (w 0x232c2a687890016 0xe8c3db801302ca 0x9b433480a90f52 0x377200ec00f014e))) (q (q (w 0x29c00e8025807e 0xa00ec0090006 0x12600e80458122 0x1d141de801118d1) (w 0xdfc0e2851b0746 0x8cc02787b48023 0x17c11780810046 0x443d48051023a)) (q (w 0x1e7c03f851b0a26 0x1edc33488bb0016 0x4c0b2804904da 0x240124011801e) (w 0xc00e8011008a 0x53c01d40118172 0x235c18c86bb0b5a 0x131405f81030746))))) (q (q (q (q (w 0x13b4019401d89da 0x2da011c013001e 0x27ec1cf8a1b012e 0x1c3e4831f0326) (w 0x4c00786691176 0x96005802310a6 0x44054800f003a 0x8c01f8c708067)) (q (w 0x240078003003a 0x4f40e4877c807f 0xd9c48380650e42 0xb2a022c5c500a2) (w 0x1bcc37d8701012e 0xef41e1839f072a 0x114024c013001e 0x171402880c70b12))) (q (q (w 0x116009800f09da 0xec022800b0001 0xadc368801d0036 0x600784ed098a) (w 0x12b40f5806d0c69 0x1f2c4928c690dee 0x3204057401d8fae 0x741bf8aa30092)) (q (w 0x3640f381b10086 0x22ec011867d0b12 0x3c276822f0cd2 0x9c345403b8026) (w 0xec52b88ab10d2 0x14400d800b00be 0x3c276867d004a 0x20416640258002)))) (q (q (q (w 0xf0c1cd82bf002a 0x6c0058a57077a 0x942e2803f00a2 0x4c00784ed0006) (w 0x4401980010cfa 0x1f6c14d8b0a8003 0x6e098800b0746 0x215c001810f1182)) (q (w 0x4400080a9004b 0x1e4109808e804f 0x14bc359807d0112 0x6c0018567015a) (w 0x460088001004e 0x1e410b807b0069 0x4442b805f1a32 0x3a000c001004e))) (q (q (w 0x37bc2e6401180ea 0x2c0238ae106d6 0x13141de80f30782 0x13b402886d1056e) (w 0x2b841ae8a1a8037 0x6c00580470456 0x200c36882b7098a 0x4c028801109da)) (q (w 0x15c362401b801e 0x2b841c489070e56 0x131400d800b008e 0x13b440186d1056e) (w 0x3c028869f0022 0x17940eb86bc8037 0x61430084450eda 0x12c152863105c2))))))) (q (q (q (q (q (w 0x2a345f7831908ca 0x29e435d87191842 0x2fc081802f0746 0x1b4400884ed0036) (w 0x3c00985cb098a 0x6e01082528023 0x10420c89851839 0x1dfc00a81af0296)) (q (w 0x1e7c03f87670a1a 0x4400184a30016 0x400d809b004f 0x6c04880268037) (w 0x2e2a00dc0010006 0x2a8c1c4800d00de 0x19f41bf831f15c2 0x3634f84ed1006))) (q (q (w 0x3640d8800b0039 0x13b433480130b12 0x2b844e0401d801e 0x1bf437b872d00ae) (w 0x1f5c3e584ed1006 0x8bc006801d0016 0x19a445d80510d3e 0x76011800f0026)) (q (w 0x1f22006c1930019 0x8c006801d0016 0x3c00986691176 0x3600080110036) (w 0x34012400f8172 0x18ec018400f801e 0xf6c612840f00f2 0x18400a80d10082)))) (q (q (q (w 0xe6c3b38799185e 0x43c460837f1616 0x4251800b0fb6 0x3c006800300a2) (w 0x3629780188003 0x1c3452a8c2f1abd 0x8dc4da86690bf6 0x18ec0058c25001a)) (q (w 0x28b4251865d0c6e 0x2400180010d6a 0x60018001040a 0x223a001c0210f7e) (w 0x446280010072 0x460008084801f 0x4461400f801e 0x1f7a007c00f0027))) (q (q (w 0x13bc00f80198016 0x4001800f000e 0x3e0098001005a 0x1f7a009c4e9003d) (w 0x40c0058db70002 0xc00dc85b09da 0x3232007c001001e 0x3c461401d8a8e)) (q (w 0x178c346400f8002 0xac428c837f00d6 0x2c2c1d0851906fe 0x223a00ec01d16ea) (w 0x223a00fc00100e6 0x3c03980110002 0x1f7c10b80288023 0x401b800b00f2))))) (q (q (q (q (w 0x3c008801f09da 0x3e00088c30006 0x88c041821300d1 0x14331817b0162) (w 0x3c4628067002a 0xa2400e40118002 0x2c44e81f10fbe 0x22f40988007145a)) (q (w 0xdc008800310b6 0x19c52e888f1152 0x1e0048001001e 0x460008a2d1139) (w 0x1e0038133001d 0x1c0ca8a6700ed 0xc00587df0012 0x62007c0010126))) (q (q (w 0x1dc01588c50026 0x24003800110fa 0x4c01e88c28027 0x4001800f10b6) (w 0x15400d888e801f 0x341ab40138002 0x1ad445986370c76 0x230c0028011009a)) (q (w 0x22a4001885b0026 0x1c007889d0946 0x8fa002c0010012 0x5c0618a05013a) (w 0x545c9857d0082 0xd341b984190a1a 0x1e7415f828d035e 0x2c2c3b389fb053a)))) (q (w 0x144378800b0fbe 0x223c25188bd010a 0x1c000830d00aa 0x230c0508010800f) (w 0x3c44e8005000e 0x10006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  intro h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h96 h100 h106 h108 h116 h120 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2725057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,Z1809,(R Z2829 u56 56)⟩,⟨⟨(R u100 Z182 100),Z4124,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z3168⟩,⟨Z521,(R u74 Z1317 74),(R u101 Z2310 101),Z3546⟩,⟨(R u79 Z770 79),Z1518,Z2485,Z3896⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z983,(R u37 Z1878 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R u120 Z2053 120),Z3225⟩,⟨(R u79 Z550 79),Z1387,(R u106 Z2356 106),Z3639⟩,⟨(R u32 Z796 32),(R u32 Z1558 32),(R (R Z2591 u116 116) u122 122),Z3920⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u37 Z1907 37),(R u121 Z2940 121)⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,(R u32 Z1187 32),(R u106 (R u74 Z2161 74) 106),Z3322⟩,⟨Z599,Z1440,Z2382,Z3692⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2645 u116 116),Z3941⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R u21 Z1057 21),(R u37 Z1960 37),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u106 (R u74 Z492 74) 106),(R u57 Z1248 57),(R Z2219 u108 108),Z3488⟩,⟨(R (R Z694 u10 10) u142 142),(R u85 Z1487 85),(R u79 Z2421 79),Z3810⟩,⟨Z920,(R u106 (R u100 Z1753 100) 106),Z2770,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u100 Z1851 100),(R u120 Z2842 120)⟩,⟨⟨(R u100 Z186 100),Z4128,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1105 85),Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z533 u15 15),(R u74 Z1331 74),(R u101 Z2322 101),Z3559⟩,⟨(R u79 Z774 79),Z1533,(R u57 Z2490 57),Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4031,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z344 79),(R Z4147 u127 127),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1391,(R u106 Z2362 106),Z3645⟩,⟨(R u79 Z807 79),Z1571,Z2600,Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u32 Z1199 32),Z2174,Z3327⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1445 u96 96),Z2388,Z3703⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),Z2656,Z3945⟩⟩,⟨⟨⟨Z152,Z4089,Z152,Z152⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u57 Z3106 57)⟩,⟨(R u106 (R u74 Z498 74) 106),(R u121 Z1265 121),Z2229,Z3500⟩,⟨(R u74 Z703 74),(R u32 Z1501 32),Z2439,Z3816⟩,⟨Z924,Z1765,(R Z2777 u56 56),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R (R u100 Z1867 100) u116 116),(R u120 Z2888 120)⟩,⟨⟨Z262,Z4133,Z262,Z262⟩,(R u85 Z1109 85),(R u100 Z2044 100),Z3193⟩,⟨Z541,Z1358,Z2333,Z3603⟩,⟨Z788,Z1546,Z2541,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z372,Z4152,Z372,Z372⟩,(R u85 Z1159 85),(R Z2086 u42 42),Z3302⟩,⟨Z565,Z1423,(R u106 Z2368 106),Z3663⟩,⟨Z818,(R (R Z1601 u96 96) u127 127),(R (R Z2616 u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1037 u116 116),(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u120 Z1221 120),(R (R Z2191 u59 59) u171 171),Z3375⟩,⟨Z654,(R u21 Z1452 21),(R Z2404 u15 15),Z3747⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3952⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨(R u106 (R u74 Z503 74) 106),Z1282,Z2276,Z3506⟩,⟨Z721,Z1507,(R (R Z2460 u64 64) u176 176),Z3823⟩,⟨Z930,(R Z1788 u36 36),(R u120 Z2793 120),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u37 Z1873 37),(R u120 Z2901 120)⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,Z1129,(R u100 Z2048 100),(R Z3206 u122 122)⟩,⟨(R u79 Z545 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2345,Z3613⟩,⟨Z792,(R Z1552 u96 96),(R (R Z2566 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4042,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3317⟩,⟨(R (R (R Z589 u10 10) u28 28) u140 140),Z1430,(R u106 Z2372 106),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1620 32),(R Z2641 u116 116),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u116 116),(R u101 Z1939 101),Z3052⟩,⟨(R u74 Z486 74),Z1235,(R (R Z2196 u59 59) u171 171),Z3427⟩,⟨Z675,(R Z1470 u157 157),(R u79 Z2412 79),Z3753⟩,⟨Z903,(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2742 85) 101),Z3956⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4099,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨Z512,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3522⟩,⟨(R u79 Z759 79),(R u32 Z1513 32),Z2477,Z3866⟩,⟨Z934,(R u100 Z1799 100),Z2804,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,Z1811,(R Z2830 u56 56)⟩,⟨⟨(R u100 Z183 100),Z4125,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1085 21),Z2009,Z3178⟩,⟨Z522,Z1325,(R u101 Z2311 101),Z3547⟩,⟨(R u79 Z771 79),Z1519,(R Z2486 u108 108),Z3898⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R u37 Z1879 37),(R u120 Z2909 120)⟩,⟨⟨(R u79 Z331 79),Z4143,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1141 21),(R u120 (R u100 Z2054 100) 120),Z3227⟩,⟨(R u79 Z551 79),Z1388,Z2358,Z3641⟩,⟨(R u32 Z797 32),(R u32 Z1560 32),(R Z2592 u122 122),Z3921⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨⟨Z405,(R Z4166 u127 127),Z405,Z405⟩,(R u32 Z1190 32),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3323⟩,⟨(R u74 Z603 74),(R Z1441 u96 96),Z2383,Z3694⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2646,Z3942⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨(R u106 (R u74 Z495 74) 106),(R u57 Z1251 57),(R Z2220 u108 108),Z3491⟩,⟨(R (R Z697 u10 10) u142 142),(R u85 Z1488 85),(R u79 Z2426 79),Z3811⟩,⟨Z921,(R u100 Z1754 100),Z2771,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R u1 Z11 1),(R u1 Z11 1)⟩,Z957,(R u100 Z1857 100),Z2851⟩,⟨⟨(R u100 Z187 100),Z4130,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1106 85),(R (R Z2034 u36 36) u56 56),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z534 u15 15),(R Z1336 u122 122),Z2325,Z3560⟩,⟨(R u79 Z775 79),Z1536,Z2511,Z3902⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z346 79),Z4148,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1154 u151 151),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z557 79),Z1392,Z2365,Z3649⟩,⟨(R u79 Z808 79),(R Z1579 u15 15),Z2606,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1029,(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z421 1),(R Z1205 u56 56),Z2177,Z3328⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1446 u96 96),Z2390,Z3706⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2662,Z3947⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,(R u85 Z1064 85),(R u37 Z1972 37),(R u57 Z3111 57)⟩,⟨(R u74 Z499 74),(R u121 Z1271 121),Z2230,Z3501⟩,⟨(R u74 Z709 74),(R u32 Z1503 32),Z2448,Z3817⟩,⟨Z925,Z1782,(R u120 Z2790 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2893 120)⟩,⟨⟨(R Z270 u5 5),Z4134,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u120 Z2045 120),Z3198⟩,⟨Z542,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2339,Z3608⟩,⟨(R u32 Z789 32),(R Z1547 u96 96),(R (R Z2562 u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z381,(R Z4153 u127 127),Z381,Z381⟩,(R u85 Z1166 85),(R u121 (R u106 Z2093 106) 121),(R u120 Z3304 120)⟩,⟨Z572,Z1424,Z2369,Z3665⟩,⟨Z821,(R u32 Z1608 32),(R (R Z2618 u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),(R u101 Z1935 101),(R u121 Z3039 121)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u120 Z1224 120),(R (R Z2193 u59 59) u171 171),Z3380⟩,⟨(R u79 Z657 79),(R u21 Z1456 21),(R Z2406 u15 15),Z3749⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3953⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z3129⟩,⟨(R u106 (R u74 Z504 74) 106),Z1288,(R u37 Z2278 37),Z3517⟩,⟨(R u79 Z753 79),Z1510,(R (R Z2461 u64 64) u176 176),Z3824⟩,⟨Z931,(R u100 Z1796 100),(R u120 Z2794 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4021,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u37 Z1874 37),(R u120 Z2905 120)⟩,⟨⟨Z288,Z4139,Z288,Z288⟩,(R u21 Z1130 21),(R u120 (R u100 Z2049 100) 120),(R Z3207 u122 122)⟩,⟨Z546,Z1369,Z2349,Z3632⟩,⟨(R u32 Z793 32),Z1553,(R (R Z2567 u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4043,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1016,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3318⟩,⟨(R (R Z590 u28 28) u140 140),Z1434,(R u106 Z2373 106),Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2642 u116 116),Z3937⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u101 Z1940 101),Z3085⟩,⟨(R u74 Z488 74),(R u57 Z1239 57),Z2213,Z3428⟩,⟨Z687,(R u85 Z1475 85),Z2413,Z3756⟩,⟨Z904,(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2745 85) 101),Z3958⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4100,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R Z3155 u127 127)⟩,⟨Z515,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3524⟩,⟨(R u79 Z760 79),(R u32 Z1514 32),(R Z2482 u108 108),Z3868⟩,⟨Z936,(R u100 Z1800 100),Z2806,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z946,Z1817,(R u120 Z2838 120)⟩,⟨⟨Z184,Z4126,Z184,Z184⟩,(R u85 Z1103 85),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z528,(R u74 Z1326 74),(R u101 Z2316 101),Z3551⟩,⟨(R u79 Z772 79),Z1525,(R Z2487 u108 108),Z3899⟩⟩,⟨⟨⟨Z35,Z4028,Z35,Z35⟩,Z985,(R u37 Z1882 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u79 Z334 79),Z4145,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1142 21),(R u100 Z2055 100),Z3231⟩,⟨Z554,Z1389,Z2359,Z3642⟩,⟨(R u79 Z804 79),(R u32 Z1562 32),(R (R Z2593 u116 116) u122 122),Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4049 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R u37 Z1909 37),(R u121 Z2942 121)⟩,⟨⟨Z406,(R Z4167 u127 127),Z406,Z406⟩,(R u32 Z1193 32),Z2170,Z3325⟩,⟨(R u74 Z605 74),(R Z1442 u96 96),Z2385,Z3696⟩,⟨(R u85 (R u65 Z873 65) 85),Z1659,Z2649,Z3943⟩⟩,⟨⟨⟨Z146,Z4087,Z146,Z146⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨(R u74 Z496 74),(R u57 Z1254 57),(R Z2221 u108 108),Z3495⟩,⟨Z700,Z1496,(R Z2429 u127 127),Z3813⟩,⟨Z922,(R u106 Z1755 106),Z2772,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4013,(R u1 Z16 1),(R u1 Z16 1)⟩,Z959,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2858 u127 127)⟩,⟨⟨Z188,Z4131,Z188,Z188⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z538 u15 15),Z1341,Z2329,Z3598⟩,⟨(R u79 Z776 79),Z1543,(R u121 Z2516 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4033 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R Z349 u69 69),Z4149,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z558,Z1393,(R u106 Z2366 106),Z3651⟩,⟨(R u79 Z810 79),(R u79 Z1591 79),Z2613,Z3927⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u101 Z1932 101),(R u121 Z3027 121)⟩,⟨(R (R Z429 u10 10) u137 137),(R u120 Z1215 120),Z2183,Z3352⟩,⟨(R u79 Z647 79),Z1447,Z2394,Z3742⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),Z2700,Z3948⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R u57 Z3112 57)⟩,⟨(R u106 (R u74 Z500 74) 106),(R u121 Z1274 121),Z2233,Z3503⟩,⟨(R u74 Z714 74),(R u32 Z1504 32),(R (R Z2456 u64 64) u176 176),Z3820⟩,⟨Z927,Z1785,(R u120 Z2791 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2899 120)⟩,⟨⟨Z284,Z4135,Z284,Z284⟩,(R u85 Z1111 85),Z2046,Z3200⟩,⟨(R u79 Z543 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2343,Z3610⟩,⟨Z790,(R Z1549 u96 96),(R (R Z2563 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4040,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1896 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,(R u85 Z1167 85),(R u121 (R u106 Z2096 106) 121),(R u120 Z3307 120)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1428,Z2370,Z3666⟩,⟨(R Z829 u96 96),(R u32 Z1609 32),Z2633,Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1039 u116 116),(R u101 Z1936 101),(R u121 Z3040 121)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u120 Z1227 120),(R (R Z2194 u59 59) u171 171),Z3422⟩,⟨(R Z669 u69 69),(R u21 Z1458 21),(R Z2408 u15 15),Z3750⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3954⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4097,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨(R u106 (R u74 Z505 74) 106),Z1293,(R u37 Z2281 37),Z3519⟩,⟨(R u79 Z754 79),(R u32 Z1511 32),Z2470,Z3825⟩,⟨Z932,(R u100 Z1797 100),Z2796,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z289,(R Z4140 u127 127),Z289,Z289⟩,(R u21 Z1131 21),(R u100 Z2050 100),(R Z3209 u122 122)⟩,⟨Z547,Z1372,(R Z2351 u42 42),Z3633⟩,⟨(R u32 Z794 32),(R u32 Z1554 32),(R (R Z2588 u116 116) u122 122),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,Z1905,(R u121 Z2938 121)⟩,⟨⟨Z402,(R Z4160 u127 127),Z402,Z402⟩,Z1180,(R u106 Z2148 106),Z3319⟩,⟨(R (R (R Z591 u10 10) u28 28) u140 140),Z1435,(R u106 Z2374 106),Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2643 u116 116),Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1048 21),Z1958,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨(R u106 (R u74 Z489 74) 106),(R u57 Z1242 57),(R Z2217 u108 108),Z3446⟩,⟨(R (R Z692 u10 10) u142 142),(R u85 Z1481 85),(R u79 Z2415 79),Z3757⟩,⟨Z906,(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101),Z3959⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4101 u127 127),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z3158⟩,⟨Z516,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3525⟩,⟨(R u79 Z763 79),(R u32 Z1515 32),(R Z2483 u108 108),Z3870⟩,⟨Z941,(R u100 Z1801 100),Z2823,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,Z954,(R u100 Z1845 100),(R u120 Z2839 120)⟩,⟨⟨(R u100 Z185 100),Z4127,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1104 85),Z2020,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z532,(R u74 Z1328 74),(R u101 Z2317 101),Z3557⟩,⟨(R u79 Z773 79),Z1532,Z2488,Z3900⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4029,(R u1 Z36 1),(R u1 Z36 1)⟩,Z988,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1143 21),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z555 79),Z1390,(R u106 Z2361 106),Z3644⟩,⟨(R u79 Z805 79),Z1566,Z2594,Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1026,(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),(R u32 Z1196 32),Z2171,Z3326⟩,⟨(R Z616 u108 108),(R Z1443 u96 96),Z2387,Z3697⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2651,Z3944⟩⟩,⟨⟨⟨Z149,Z4088,Z149,Z149⟩,(R u85 Z1061 85),(R u37 Z1970 37),Z3105⟩,⟨(R u74 Z497 74),Z1256,Z2222,Z3498⟩,⟨Z701,Z1500,Z2435,Z3814⟩,⟨Z923,(R u106 Z1758 106),(R Z2776 u56 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,(R (R u100 Z1866 100) u108 108),(R u120 Z2887 120)⟩,⟨⟨Z258,(R Z4132 u127 127),Z258,Z258⟩,(R u85 Z1108 85),(R u120 (R u100 Z2043 100) 120),Z3187⟩,⟨(R u79 Z539 79),Z1353,Z2332,Z3602⟩,⟨Z777,Z1544,Z2537,Z3908⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4034,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z995,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z365,Z4151,Z365,Z365⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R u120 Z3301 120)⟩,⟨Z562,Z1422,(R u106 Z2367 106),Z3661⟩,⟨(R u79 Z812 79),(R u79 Z1596 79),(R (R Z2615 u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u101 Z1933 101),(R u121 Z3028 121)⟩,⟨(R u74 (R u65 Z434 65) 74),(R u120 Z1218 120),Z2188,Z3357⟩,⟨(R u79 Z648 79),(R u21 Z1449 21),Z2399,Z3746⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3951⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4092,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1068 85),(R Z1983 u167 167),(R u57 Z3117 57)⟩,⟨(R u106 (R u74 Z501 74) 106),(R u121 Z1277 121),Z2242,Z3505⟩,⟨(R u74 Z715 74),Z1506,(R (R Z2458 u64 64) u176 176),Z3821⟩,⟨Z929,(R Z1787 u36 36),(R u120 Z2792 120),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4018,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2900 120)⟩,⟨⟨Z285,Z4136,Z285,Z285⟩,Z1128,(R u120 Z2047 120),(R Z3205 u122 122)⟩,⟨(R u79 Z544 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2344,Z3612⟩,⟨(R u32 Z791 32),(R Z1550 u96 96),(R (R Z2565 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨Z396,Z4157,Z396,Z396⟩,(R u85 Z1168 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3313 u96 96) u127 127)⟩,⟨(R (R (R Z588 u10 10) u28 28) u140 140),Z1429,Z2371,Z3668⟩,⟨Z830,(R u32 Z1614 32),Z2636,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u116 116),(R u101 Z1937 101),(R u121 Z3041 121)⟩,⟨(R u65 Z449 65),(R Z1229 u96 96),(R (R Z2195 u59 59) u171 171),Z3424⟩,⟨Z671,(R u21 Z1461 21),Z2409,Z3752⟩,⟨Z902,Z1712,(R u101 (R u85 Z2736 85) 101),Z3955⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,Z1076,(R u101 Z1988 101),(R u121 Z3138 121)⟩,⟨(R u74 Z506 74),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3521⟩,⟨(R u79 Z757 79),(R u32 Z1512 32),Z2475,Z3854⟩,⟨Z933,(R u100 Z1798 100),Z2797,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u37 Z1876 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R Z295 u69 69),Z4141,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1133 21),(R u120 Z2051 120),(R Z3210 u122 122)⟩,⟨Z548,Z1384,(R Z2354 u42 42),Z3635⟩,⟨Z795,(R u32 Z1557 32),(R (R Z2589 u116 116) u122 122),Z3918⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1018,(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨⟨Z403,(R Z4161 u127 127),Z403,Z403⟩,Z1182,(R u106 (R u74 Z2152 74) 106),Z3321⟩,⟨(R u74 Z592 74),Z1436,Z2379,Z3691⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2644 u116 116),(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R (R Z3100 u116 116) u122 122)⟩,⟨(R u74 Z491 74),(R u57 Z1245 57),(R Z2218 u108 108),Z3447⟩,⟨(R (R Z693 u10 10) u142 142),(R u85 Z1482 85),(R u79 Z2417 79),Z3774⟩,⟨Z908,(R u106 (R u100 Z1752 100) 106),Z2753,(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z181,(R Z4102 u127 127),Z181,Z181⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3166⟩,⟨Z520,Z1316,(R u101 Z2304 101),Z3545⟩,⟨(R u79 Z764 79),(R u32 Z1516 32),(R Z2484 u108 108),Z3895⟩,⟨Z943,Z1808,Z2824,Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
