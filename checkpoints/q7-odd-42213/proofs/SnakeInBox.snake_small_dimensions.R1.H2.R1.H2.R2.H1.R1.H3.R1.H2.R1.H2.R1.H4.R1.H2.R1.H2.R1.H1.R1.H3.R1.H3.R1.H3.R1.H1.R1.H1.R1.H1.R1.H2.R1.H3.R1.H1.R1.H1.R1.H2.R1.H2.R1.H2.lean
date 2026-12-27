import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2720984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 15906250925) (lf 120960574963908) (lf 17181909224)) (node (node (lf 95118293082253) (lf 16644374648) (lf 95118293082253) (lf 95118293082253)) (lf 8120705077) (lf 9298154428528259072156) (lf 3227907)) (node (node (lf 10738671752) (lf 125359358771296) (lf 10738671752) (lf 10738671752)) (lf 1614019) (lf 128658163130562) (lf 3375425)) (node (lf 88521357631633) (lf 15906611405) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 6376087579) (lf 9372081034554964132026)) (node (node (lf 26939175854089) (lf 548928) (lf 26939175854089) (lf 26939175854089)) (lf 68723570860085) (lf 69825364418591) (lf 3326221)) (node (node (lf 33537319477275) (lf 16644923512) (lf 33537319477275) (lf 33537319477275)) (lf 954875284410613892) (lf 7449894983) (lf 3162443)) (node (lf 1351717) (lf 14966972615) (lf 7449731119) (lf 3375481))) (node (node (node (lf 4764917767) (lf 116558836432926) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 53332555767885) (lf 2089087)) (node (node (lf 12147957907) (lf 15033172035) (lf 12147957907) (lf 12147957907)) (lf 139100905906333) (lf 140202699612319) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 1477237857751449668) (lf 8121032805) (lf 3473751)) (node (lf 96218610196615) (lf 62128917192721) (lf 132507192107217) (lf 3359103))) (node (node (node (lf 9739988966106397196292) (lf 1925155) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1466515) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 954848893111255172) (lf 123159530176596) (lf 954848893111255172) (lf 954848893111255172)) (lf 17114325151) (lf 1585320401457250336) (lf 3309873)) (node (lf 35736342749209) (lf 1679437) (lf 1925347) (lf 3514795)) (node (lf 10994736881380318609442) (lf 5704933395) (lf 1007699) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228358203) (lf 53332690034719) (lf 3326211)) (node (node (lf 50029859676187) (lf 136354475212896) (lf 50029859676187) (lf 50029859676187)) (lf 1613893) (lf 13134568226422340206628) (lf 3506497)) (node (lf 123705863954577) (lf 6376005711) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 1155205) (lf 125354795368476) (lf 1155205) (lf 1155205)) (lf 12819226767) (lf 14832853203) (lf 1711436586065690684)) (node (node (lf 7674566190327676371080) (lf 15033172032) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723839311925) (lf 105785658223678075989245982) (lf 3326231)) (node (node (lf 10478164998020239958028) (lf 17047576702) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 5839118407) (lf 1612345847780524070) (lf 3293515)) (node (lf 10773348923200854310916) (lf 16040714383) (lf 132507191861423) (lf 3473785))) (node (node (node (lf 11208302727) (lf 10604077086) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 53332555702301) (lf 1720444884026638398)) (node (node (lf 14295670931) (lf 1925187) (lf 14295670931) (lf 14295670931)) (lf 35738356244511) (lf 140202699514015) (lf 3211559)) (node (lf 122608365592719) (lf 1477237857751433224) (lf 136904835899561) (lf 3440987)) (node (lf 97318121824421) (lf 132506252353741) (lf 132507057856689) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 17046683683) (lf 84122371432581) (lf 84122371432581)) (lf 33538661834789) (lf 123709890928845) (lf 141304224751857)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 35738356260913) (lf 123710025113761) (lf 3391797)) (node (lf 53330676293663) (lf 5436448781) (lf 62129722662989) (lf 3424613)) (node (lf 128655344124076) (lf 14698586323) (lf 679987) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 122060220809414) (lf 8523833435)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3449251)) (node (node (lf 102815008792731) (lf 15772450916) (lf 102815008792731) (lf 102815008792731)) (lf 5704818693) (lf 128108474425509) (lf 3195205)) (node (lf 123705863905425) (lf 5302181903) (lf 1957999) (lf 3441009))) (node (node (node (lf 1613957) (lf 136349911810076) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 9224371956933029675162) (lf 141304224768221)) (node (node (lf 7674638256168252833928) (lf 16107044928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570810909) (lf 123710025162959) (lf 3522841)) (node (node (lf 12684894365) (lf 138555109113976) (lf 12684894365) (lf 12684894365)) (lf 581639) (lf 7584161893) (lf 3391829)) (node (lf 125906229469349) (lf 7583965263) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 1080961229026328744) (lf 68725718556701) (lf 140204578693311)) (node (node (lf 12147957893) (lf 16107724912) (lf 12147957893) (lf 12147957893)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3162411)) (node (lf 8191210140627843104910) (lf 1679555) (lf 136355080077480) (lf 3293533)) (node (lf 128104984289445) (lf 1080987069898670284) (lf 141303419314353) (lf 85771570872336))) (node (node (node (lf 684626317392527492) (lf 1597608) (lf 684626317392527492) (lf 684626317392527492)) (lf 12685058213) (lf 123709890863261) (lf 1157564759124410608)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 4362575921) (lf 1153045214564942032) (lf 3522869)) (node (lf 53328528777233) (lf 6241755149) (lf 62129722466349) (lf 3359079)) (node (lf 4094009381) (lf 14698569875) (lf 2056371) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 11275567132) (lf 872488965) (lf 872488965)) (lf 3154436111) (lf 122060220809414) (lf 16980598971)) (node (node (lf 113811198828687) (lf 131953475846196) (lf 113811198828687) (lf 113811198828687)) (lf 9224227824150620029082) (lf 52232909938719) (lf 3358983)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 97926681115943859833552900) (lf 1062977070778040484) (lf 3424585)) (node (lf 303139) (lf 14027448519) (lf 69826572574799) (lf 3539313))) (node (node (node (lf 1543577607) (lf 98966650126366) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 53332555816989) (lf 1153060609606910140)) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (lf 139100906021021) (lf 123710025097375) (lf 3440925)) (node (lf 1302559) (lf 113263053914246) (lf 925801) (lf 3539285)) (node (lf 1026919682631049348) (lf 62128917192781) (lf 13577312605488510992432) (lf 3441021))) (node (node (node (lf 1677795335) (lf 524323) (lf 1677795335) (lf 1677795335)) (lf 3557187603) (lf 105181121517887267174711324) (lf 1153061708313116862)) (node (node (lf 14295474309) (lf 16913031292) (lf 14295474309) (lf 14295474309)) (lf 17114325179) (lf 53332689952801) (lf 3309867)) (node (lf 18144022470681) (lf 1794255) (lf 876643) (lf 3408225)) (node (lf 1044928033423917192) (lf 1080987069898653840) (lf 9445818464107209818288) (lf 9664200720))) (node (node (node (lf 42333143965709) (lf 15302197348) (lf 42333143965709) (lf 42333143965709)) (lf 1458342) (lf 139103053652125) (lf 1157563659344281824)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 565315) (lf 1153045214564843680) (lf 3522875)) (node (lf 53330676293657) (lf 15906513101) (lf 110016824881924623630434348) (lf 3506535)) (node (lf 7315234829) (lf 186922681647172) (lf 137454121795762) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 12684992677) (lf 1761367) (lf 2097401)) (node (node (lf 112710479126669) (lf 16912810108) (lf 112710479126669) (lf 112710479126669)) (lf 8120606745) (lf 1826911) (lf 3252619)) (node (node (lf 1269787) (lf 15033262176) (lf 1269787) (lf 1269787)) (lf 1630403) (lf 1876069) (lf 3408193)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 9592613182895642705925) (lf 116558702215196) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 12819226791) (lf 8255135771) (lf 2072701)) (node (node (lf 44533509398541) (lf 1597504) (lf 44533509398541) (lf 44533509398541)) (lf 68723570860061) (lf 69825364353055) (lf 3457297)) (node (node (lf 10478164998020239958042) (lf 16912449643) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1026932878448541828) (lf 1612349146718289990) (lf 3195211)) (node (lf 55528894341157) (lf 16040714439) (lf 110621361578709332567638062) (lf 3408249))) (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 68725987057749) (lf 1720444884832075870)) (node (node (lf 14295441555) (lf 15033983072) (lf 14295441555) (lf 14295441555)) (lf 851282596235411612) (lf 140202699579599) (lf 3227941)) (node (lf 86441664369572614550798350) (lf 12101532530699875680264) (lf 8121098345) (lf 3490135)) (node (lf 11342766215) (lf 132506252353743) (lf 141303419363561) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 16107044899) (lf 84122371432583) (lf 84122371432583)) (lf 12550824083) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 954862087250788484) (lf 125358553464916) (lf 954862087250788484) (lf 954862087250788484)) (lf 140200551768223) (lf 1585320401323032608) (lf 3277107)) (node (lf 53328528793625) (lf 5436448837) (lf 2056427) (lf 3539297)) (node (lf 1433773) (lf 6107619411) (lf 1007667) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 15771828248) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 1540282755446358038) (lf 8523849851)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 4228341811) (lf 53332690001999) (lf 3350935)) (node (node (lf 32437673615379) (lf 138553498501216) (lf 32437673615379) (lf 32437673615379)) (lf 5704884293) (lf 13134550210374361710628) (lf 3522881)) (node (lf 88521223381137) (lf 7449747535) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 16846135515) (lf 1711436586065559612)) (node (node (lf 7674638247921714299016) (lf 15301640256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723839311917) (lf 123710025195735) (lf 3375385)) (node (node (lf 10805813403) (lf 136355548954736) (lf 10805813403) (lf 10805813403)) (lf 647239) (lf 1612349146718060582) (lf 3342667)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 1080995317913600174) (lf 3506553))) (node (node (node (lf 13355786375) (lf 15771877406) (lf 13355786375) (lf 13355786375)) (lf 132503030833321) (lf 68725987057693) (lf 141304358985919)) (node (node (lf 10537345157) (lf 1597547) (lf 10537345157) (lf 10537345157)) (lf 69823350956091) (lf 9371954918371161194702) (lf 3227943)) (node (lf 855771900802187406) (lf 745549) (lf 136905372803241) (lf 3178845)) (node (lf 128104447402149) (lf 123709085556881) (lf 141303419347121) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 12080971828) (lf 92918464454789) (lf 92918464454789)) (lf 4094074917) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 17044108140551) (lf 136353669906516) (lf 17044108140551) (lf 17044108140551)) (lf 35738356260897) (lf 141302345490593) (lf 3424565)) (node (lf 35736342732825) (lf 6241755205) (lf 62129722662957) (lf 3457381)) (node (lf 1417261) (lf 14295916691) (lf 1666398938913718322) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 14899929298) (lf 8523833403)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 53332689936415) (lf 3482023)) (node (node (lf 120407194837147) (lf 131956697071716) (lf 120407194837147) (lf 120407194837147)) (lf 6778560517) (lf 130307766132901) (lf 3227973)) (node (lf 725166411895472272) (lf 7449862223) (lf 8523751535) (lf 3457393))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 1810525) (lf 141304224522429)) (node (node (lf 1204243) (lf 16643981376) (lf 1204243) (lf 1204243)) (lf 68723570745373) (lf 140202833862871) (lf 3277083)) (node (node (lf 14832378013) (lf 139654620758136) (lf 14832378013) (lf 14832378013)) (lf 5839118407) (lf 8121032805) (lf 3424597)) (node (lf 125905424130181) (lf 62128917192783) (lf 62129722695729) (lf 3375485))) (node (node (node (lf 891803995215036551) (lf 139648580960286) (lf 891803995215036551) (lf 891803995215036551)) (lf 1080961229026328720) (lf 68725718491165) (lf 1153061709118554334)) (node (node (lf 14295441541) (lf 16643981379) (lf 14295441541) (lf 14295441541)) (lf 69823216607263) (lf 1843297) (lf 3195179)) (node (lf 999903581619609742) (lf 1794253) (lf 1925227) (lf 3211615)) (node (lf 128104984289417) (lf 1008921229322190992) (lf 9445818464107210014928) (lf 86871082516496))) (node (node (node (lf 1155085) (lf 14228455508) (lf 1155085) (lf 1155085)) (lf 103366241173668) (lf 139103322218653) (lf 1157564759124410592)) (node (node (lf 47830836371463) (lf 125358687682646) (lf 47830836371463) (lf 47830836371463)) (lf 4362477601) (lf 1013431976714698912) (lf 3227961)) (node (lf 53330676293661) (lf 7315496973) (lf 68726792429645) (lf 3408231)) (node (lf 3020201997) (lf 1744981) (lf 1859795) (lf 86871619387416)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 1794139) (lf 17114816731)) (node (node (lf 927837190414786694) (lf 136351522422836) (lf 927837190414786694) (lf 927837190414786694)) (lf 1548349) (lf 69825364451359) (lf 3383707)) (node (node (lf 981886983818403986) (lf 16107044971) (lf 981886983818403986) (lf 981886983818403986)) (lf 125908377247941) (lf 1044961022799544484) (lf 3457353)) (node (lf 319523) (lf 14966989007) (lf 69826572574767) (lf 3359091))) (node (node (node (lf 2617319431) (lf 10603724830) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 68725718605909) (lf 1153060609606779068)) (node (node (lf 1466515) (lf 14228676692) (lf 1466515) (lf 1466515)) (lf 103915996946589) (lf 140202833862815) (lf 3522845)) (node (lf 52229017165847) (lf 117661100425350) (lf 991337) (lf 3359063)) (node (lf 1368103) (lf 7584096337) (lf 13577312605488242360368) (lf 3473789))) (node (node (node (lf 1140924421) (lf 1597475) (lf 1140924421) (lf 1140924421)) (lf 11289668610479358230546) (lf 105181121531399715324264476) (lf 1148555359906676926)) (node (node (lf 14295670941) (lf 17046683715) (lf 14295670941) (lf 14295670941)) (lf 140200551866527) (lf 1585320401457348688) (lf 3326251)) (node (lf 18144022470673) (lf 1794243) (lf 1007723) (lf 3440993)) (node (lf 1044931881915957384) (lf 1728595) (lf 9445818464106941382832) (lf 9664225296))) (node (node (node (lf 42333143932933) (lf 1376363) (lf 42333143932933) (lf 42333143932933)) (lf 1556646) (lf 9298167940976811344076) (lf 3162371)) (node (node (lf 1677910025) (lf 136353804124246) (lf 1677910025) (lf 1677910025)) (lf 581699) (lf 1153045214430625952) (lf 3211583)) (node (lf 53330676293649) (lf 14027432077) (lf 110016824868412175078228012) (lf 3539303)) (node (lf 11879686309) (lf 1531274456545771588) (lf 2039929) (lf 10201071640))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (lf 11611185293) (lf 52232641470487) (lf 2040040)) (node (node (lf 112711552868493) (lf 17047027838) (lf 112711552868493) (lf 112711552868493)) (lf 8120705049) (lf 53332690034775) (lf 3260675)) (node (node (lf 17044376608787) (lf 15772418144) (lf 17044376608787) (lf 17044376608787)) (lf 1728707) (lf 55531981545509) (lf 3440961)) (node (lf 88521357598865) (lf 1695823) (lf 139104396091565) (lf 3211631))) (node (node (node (lf 1122437) (lf 117658213859356) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 104576584825608357357961242) (lf 68726792364093)) (node (node (lf 82209907429036952849055752) (lf 14227767360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738221977645) (lf 105784551419033653416149022) (lf 3490067)) (node (node (lf 85837127663781805736280076) (lf 16913358972) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1026937276495052932) (lf 1612349146718289958) (lf 3244363)) (node (lf 55528894275589) (lf 13893165199) (lf 140203907735759) (lf 3424633))) (node (node (node (lf 79187223900077411688054791) (lf 123155906297886) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030849705) (lf 53332555767837) (lf 1720444884832075838)) (node (node (lf 12147990675) (lf 15301640259) (lf 12147990675) (lf 12147990675)) (lf 1135011022429847708) (lf 122609976598687) (lf 3309861)) (node (lf 86441664369572614550765582) (lf 1477237857080344584) (lf 136905372803301) (lf 3539287)) (node (lf 11745419399) (lf 123709085573265) (lf 141303419347177) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 1482805) (lf 121510733455517) (lf 141304358969569)) (node (node (lf 954862087519223940) (lf 14227955796) (lf 954862087519223940) (lf 954862087519223940)) (lf 1144019321196232862) (lf 141302345490653) (lf 3309875)) (node (lf 35736342749201) (lf 6241787981) (lf 1941613) (lf 3375461)) (node (lf 1532077) (lf 5839151123) (lf 811091) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 8389615707)) (node (node (lf 43432789811215) (lf 116560312827956) (lf 43432789811215) (lf 43432789811215)) (lf 4228341787) (lf 69825498701911) (lf 3391749)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6778626117) (lf 13134568224772871192612) (lf 3547567)) (node (lf 123705863938201) (lf 6375989319) (lf 8855504637150434525356) (lf 3375473))) (node (node (node (lf 13221601413) (lf 15771861020) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850316) (lf 876608) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723839311901) (lf 140202833862875) (lf 3408153)) (node (node (lf 10537361549) (lf 138554572243056) (lf 10537361549) (lf 10537361549)) (lf 712775) (lf 1612349146315407398) (lf 3359055)) (node (lf 95119098552453) (lf 1712209) (lf 1144045712696787118) (lf 3539321))) (node (node (node (lf 11208351879) (lf 131951999451166) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 12147990681) (lf 1925315) (lf 12147990681) (lf 12147990681)) (lf 35738356146207) (lf 8265145767599913156766) (lf 3309863)) (node (lf 999887088878043278) (lf 12175328519692063703106) (lf 136355549880548) (lf 3195229)) (node (lf 128104984289447) (lf 132505178579089) (lf 132507057660081) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 1376320) (lf 92919001325701) (lf 92919001325701)) (lf 1387141674136125476) (lf 123709890928797) (lf 141304224686305)) (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 4362592305) (lf 141302345474257) (lf 3473717)) (node (lf 53328528777241) (lf 7315497029) (lf 68727060930637) (lf 3506533)) (node (lf 3288703013) (lf 14698602707) (lf 2056419) (lf 138548129792016)))) (node (node (node (node (lf 106662426886276) (lf 86871887822876) (lf 106662426886276) (lf 106662426886276)) (lf 7449485359) (lf 14430126278) (lf 17114833147)) (node (node (lf 96217938927759) (lf 12080472116) (lf 96217938927759) (lf 96217938927759)) (lf 12685107355) (lf 69825498701855) (lf 3514795)) (node (node (lf 120407060603027) (lf 136354743648356) (lf 120407060603027) (lf 120407060603027)) (lf 55531042086981) (lf 128108474179749) (lf 3375433)) (node (lf 1008894837821505688) (lf 7449731087) (lf 7584211023) (lf 3482023))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 53332555817045) (lf 139104127525053)) (node (node (lf 1812127763) (lf 16912449600) (lf 1812127763) (lf 1812127763)) (lf 103916399665309) (lf 123710025162911) (lf 3326235)) (node (node (lf 121508719730829) (lf 139654889193596) (lf 121508719730829) (lf 121508719730829)) (lf 5839052807) (lf 860261) (lf 3473749)) (node (lf 125906229502117) (lf 6510223437) (lf 62129722499121) (lf 3391869))) (node (node (node (lf 1122313) (lf 1376291) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 105181121531399715726983196) (lf 1153061709118554302)) (node (node (lf 14295670937) (lf 16644595832) (lf 14295670937) (lf 14295670937)) (lf 11732417495893935505438) (lf 53332690051153) (lf 3244331)) (node (lf 999903581552459918) (lf 1925325) (lf 893035) (lf 3318163)) (node (lf 792726454291169416) (lf 1080978823360118928) (lf 9445818464107210014896) (lf 11275468816))) (node (node (node (lf 15944059559941) (lf 14362673238) (lf 15944059559941) (lf 15944059559941)) (lf 12752142502) (lf 139103053717709) (lf 1157564759124345056)) (node (node (lf 10256524826167014998022) (lf 14362173526) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11806208975238779502624) (lf 1153045214564941984) (lf 3359035)) (node (lf 35736342700049) (lf 14027432133) (lf 68726792429613) (lf 3424615)) (node (lf 7315234853) (lf 1531274456545771588) (lf 1859763) (lf 10200834072)))) (node (node (node (node (lf 2483134469) (lf 10469507100) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 6376104027) (lf 17114816699)) (node (node (lf 927837191354310790) (lf 138550545711156) (lf 927837191354310790) (lf 927837191354310790)) (lf 35738222026805) (lf 69825364418639) (lf 3293449)) (node (node (lf 981886983952621714) (lf 16108052592) (lf 981886983952621714) (lf 981886983952621714)) (lf 125907840311429) (lf 1062975421309026468) (lf 3490121)) (node (lf 417827) (lf 16040730831) (lf 8523735119) (lf 3391859))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 51133398294557) (lf 1139548160517701820)) (node (node (lf 1728659) (lf 14362001475) (lf 1728659) (lf 1728659)) (lf 139100905971885) (lf 140202699612375) (lf 3522847)) (node (lf 34636696870935) (lf 5436399685) (lf 66528037642341) (lf 3408215)) (node (lf 1324083581831888902) (lf 6510223377) (lf 13577312604388730732592) (lf 3506557))) (node (node (node (lf 1677795333) (lf 14227767331) (lf 1677795333) (lf 1677795333)) (lf 1482931) (lf 123709890978005) (lf 141304359002361)) (node (node (lf 14295670917) (lf 17047249022) (lf 14295670917) (lf 14295670917)) (lf 12819226783) (lf 1585320401457348640) (lf 3211569)) (node (lf 35736342749213) (lf 1925339) (lf 1941739) (lf 3473761)) (node (lf 1044931881915941000) (lf 5839167571) (lf 9445818463007429755056) (lf 13087408144))) (node (node (node (lf 9887797121270329483268) (lf 1925288) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12752142502) (lf 8265136760400524181660) (lf 3187075)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 680003) (lf 1859683) (lf 3309887)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 139104396091621) (lf 3178861)) (node (lf 12685025453) (lf 186923151433796) (lf 25233924200) (lf 10201096216))))) (node (node (node (node (node (lf 548871) (lf 125354526933016) (lf 548871) (lf 548871)) (lf 15906218149) (lf 52232641372183) (lf 17181909224)) (node (node (lf 112711552966797) (lf 12080119860) (lf 112711552966797) (lf 112711552966797)) (lf 171531867422744) (lf 69825498701915) (lf 3293443)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 1859779) (lf 13134568226422340206660) (lf 3473729)) (node (lf 123705863954585) (lf 5436465223) (lf 139104127590605) (lf 3244399))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 6493974569610265067656) (lf 14362001472) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35738221977629) (lf 105785658228184424664121374) (lf 3277079)) (node (node (lf 10478164998020038606860) (lf 17046683755) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1630279) (lf 13208364209916231598118) (lf 3260747)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 140203907735727) (lf 3449251))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 68725987057741) (lf 1720444884831944766)) (node (node (lf 14295474323) (lf 15302418532) (lf 14295474323) (lf 14295474323)) (lf 1564735) (lf 140202699579551) (lf 3326245)) (node (lf 122608365609119) (lf 1477237857751449608) (lf 132506789388457) (lf 3391835)) (node (lf 95668787273862) (lf 132505178595473) (lf 132507057856721) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 16912449571) (lf 92919001325703) (lf 92919001325703)) (lf 3557187621) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 17044108140563) (lf 15772319828) (lf 17044108140563) (lf 17044108140563)) (lf 4362592317) (lf 141302345490641) (lf 3375413)) (node (lf 53328528793617) (lf 7315529805) (lf 68727060930661) (lf 3391845)) (node (lf 1532079) (lf 14430150867) (lf 811059) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1540282755446259734) (lf 8389615675)) (node (node (lf 43433863667727) (lf 117659824472116) (lf 43433863667727) (lf 43433863667727)) (lf 8254873627) (lf 53332690001951) (lf 3416479)) (node (node (lf 87421711769747) (lf 15301697636) (lf 87421711769747) (lf 87421711769747)) (lf 6778691653) (lf 13134568226422339960868) (lf 3178821)) (node (lf 123705863938193) (lf 7449731143) (lf 9298240007368015970476) (lf 3408241))) (node (node (node (lf 1351813) (lf 131951865233436) (lf 1351813) (lf 1351813)) (lf 8781505959783715618958) (lf 14967070875) (lf 1711436585126035516)) (node (node (lf 7674638256168252850312) (lf 1925184) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810925) (lf 123710025195679) (lf 3473689)) (node (node (lf 12684861595) (lf 139654083887216) (lf 12684861595) (lf 12684861595)) (lf 5839052807) (lf 1908841) (lf 3375445)) (node (lf 125905692598437) (lf 6510223439) (lf 1974385) (lf 3187075))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 797232803100295312) (lf 51132995575837) (lf 141304358756543)) (node (node (lf 14295474329) (lf 16107044931) (lf 14295474329) (lf 14295474329)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3326247)) (node (lf 999903581619609754) (lf 1695949) (lf 131957033566376) (lf 3277149)) (node (lf 128104447402121) (lf 132506252353681) (lf 141303419314385) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 1376323) (lf 92919001391241) (lf 92919001391241)) (lf 12148170917) (lf 139103322218701) (lf 141303956250849)) (node (node (lf 47830433718279) (lf 139652204838996) (lf 47830433718279) (lf 47830433718279)) (lf 4362592289) (lf 141302345474209) (lf 3506485)) (node (lf 35736342732817) (lf 7315628109) (lf 68727060930605) (lf 3539301)) (node (lf 7315267629) (lf 14430134419) (lf 2056403) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 14899929286) (lf 16980599003)) (node (node (lf 113810124972175) (lf 15772057652) (lf 113810124972175) (lf 113810124972175)) (lf 16845889723) (lf 69825364451415) (lf 3547567)) (node (node (lf 120407194820755) (lf 138553766936676) (lf 120407194820755) (lf 120407194820755)) (lf 55531042021381) (lf 1062977070778040516) (lf 3408201)) (node (lf 1008894837821505680) (lf 100949364644900102929432590) (lf 7584210991) (lf 3506545))) (node (node (node (lf 1006706695) (lf 11275583518) (lf 1006706695) (lf 1006706695)) (lf 62125695688721) (lf 68725987057755) (lf 1153060609606910172)) (node (node (lf 10109185075051814371347) (lf 17046683712) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 139100906021045) (lf 140202833862863) (lf 3391773)) (node (lf 8117414157133615939724) (lf 118211393151111) (lf 8121098345) (lf 3490133)) (node (lf 1026915284316102788) (lf 7583965261) (lf 13577312605488510992464) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 12080021539) (lf 13745036271623) (lf 13745036271623)) (lf 3959857203) (lf 105181121531399715726917660) (lf 1153061709118423230)) (node (node (lf 12147990661) (lf 16912449603) (lf 12147990661) (lf 12147990661)) (lf 12819325087) (lf 53332690051105) (lf 3260715)) (node (lf 1318945) (lf 1695939) (lf 909419) (lf 3375457)) (node (lf 1044931881915957412) (lf 1080987069898670224) (lf 8892402629997261095088) (lf 98965710602256))) (node (node (node (lf 24740957921293) (lf 15033761888) (lf 24740957921293) (lf 24740957921293)) (lf 1556658) (lf 139103053717661) (lf 1157564758855909600)) (node (node (lf 10256777031044682629126) (lf 15772336214) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1597507) (lf 9445746397716005126304) (lf 3391803)) (node (lf 53328528744465) (lf 14832771277) (lf 110016382146554406048989228) (lf 3457383)) (node (lf 7315365933) (lf 186923151433810) (lf 1728691) (lf 11275534360)))) (node (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 6376087635) (lf 16846119099)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 68723839311931) (lf 52232641437727) (lf 3178765)) (node (node (lf 1286173) (lf 16643981419) (lf 1286173) (lf 1286173)) (lf 125908377182341) (lf 1062977070777794724) (lf 3539273)) (node (lf 811043) (lf 14027448463) (lf 8523735087) (lf 3252619))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 68725718605853) (lf 1153060608667254972)) (node (node (lf 10537345171) (lf 14362894422) (lf 10537345171) (lf 10537345171)) (lf 139100905971869) (lf 122610245099679) (lf 3326241)) (node (lf 52228882915351) (lf 7047094341) (lf 7584161893) (lf 3424599)) (node (lf 11745435815) (lf 7583965201) (lf 132507192107241) (lf 3539325))) (node (node (node (lf 1677860873) (lf 15301640227) (lf 1677860873) (lf 1677860873)) (lf 1532083) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 810733705035399300) (lf 117661971955796) (lf 810733705035399300) (lf 810733705035399300)) (lf 17114325167) (lf 12986944728738600452128) (lf 3244337)) (node (lf 53328528793629) (lf 1053962173398220994) (lf 1958123) (lf 3490145)) (node (lf 876603) (lf 6107603027) (lf 1007715) (lf 116557896908816))) (node (node (node (lf 86321394720901) (lf 16107503728) (lf 86321394720901) (lf 86321394720901)) (lf 4362510361) (lf 9298167940976811278492) (lf 3195139)) (node (node (lf 10805780617) (lf 139652339056726) (lf 10805780617) (lf 10805780617)) (lf 811075) (lf 827491) (lf 3350935)) (node (lf 88521357631641) (lf 13758931085) (lf 132507057823949) (lf 3195245)) (node (lf 11879686285) (lf 14832804051) (lf 17181909224) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9da49bc32d0811 0x182c323493984ba 0x24f61ee840a9277 0x24fe31385e107e9) (w 0x1a4434987b90e6a 0x14fc28787690ed6 0x191a349c567061e 0x1edc3b349418bc2)) (q (w 0x10424a2c78f1287 0x1f0c39d49478986 0x1ed24a5c7151293 0x253e3ac894d8f6e) (w 0x254e26e89518c4e 0x19544aac22704f9 0x1b040d4495785be 0x2566004867b0cfa))) (q (q (w 0x2aa4adc5930c89 0x25761af80890126 0xc8a4afc5ef0ca5 0x18dc200857d0062) (w 0x4624b0c3e90c2e 0x1aaa08cc12b0172 0x185431b412b9292 0x258e1ee83f68d57)) (q (w 0x1ecc4b2c7c30f81 0x1284315864712cf 0x25343c749698c16 0x25b62db862712d7) (w 0x25be130825f0235 0x227c4b8c65d0d55 0x224a4b9c89b113a 0x25d644c889d0afa)))) (q (q (q (w 0x25de45a866b1151 0x148a4bcc1870201 0x1edc35b497b89fe 0x1f043e187a08d6f) (w 0x1cec3e1872e92fb 0x1a6c3cd85ea92ff 0x260632e88b48f37 0x15f43554983916e)) (q (w 0x261e3d88722930b 0x1d5a4c4c6150c75 0x26363e0898b8f86 0x25fc1fc498f89c2) (w 0x264e1ee84091323 0x213a4cac6650c0d 0xaf431d4997830e 0x13824ccc6610c2a))) (q (q (w 0x131c209499b8eae 0x223444f899d87ce 0x13824cfc88f1072 0x1c244d0c6950ebe) (w 0x22a40c3883a9347 0x179420449a58202 0x26a64c188b2934f 0x26ae3bb87950e81)) (q (w 0x180a4d6c2e104f5 0x1ba413649af8cc6 0x26c617a87030d1e 0x9da4d9c5e50a15) (w 0x1edc39849b585c2 0x22aa4dcc759136f 0x26ee43688b30a92 0x138a4c5c98b0e75))))) (q (q (q (q (w 0x26fe34789bd8eb2 0x1cc24e0c75709c5 0x262c20449bf937e 0x1a6c3e086489387) (w 0x1d843af49c58eae 0x268e4d182f48ebf 0x271e3e5875f09bd 0xa3e211828f0219)) (q (w 0x18aa211c60b0c85 0x1e9c39949c98f7a 0xfec4e6c6b91397 0x12d420949cf8252) (w 0x10242f0864293a3 0x27564c7864693a7 0x18e24ebc60b0c89 0x1f0c38049d98c2a))) (q (q (w 0x2776330898893b7 0x52a4efc7c30f65 0x35441149e182fe 0x159431e49e39036) (w 0x35443549e58866 0x1f0c3c649e790e6 0x18fa4f5c77113d3 0x35447749ed8afa)) (q (w 0x25142de49ef913e 0x226406a88e893e3 0x1b643aa872893e7 0x9e24fac1e1069a) (w 0xe544e949f78386 0xb1c13b43918722 0x78434586da93a7 0x27e64a084088db7)))) (q (q (q (w 0x9da4fdc1c304f5 0x33c44649fd84c2 0x19224f1c9e3019a 0x1a2c35449ff8b26) (w 0x28060fd81e88d53 0x52374c7b70dd1 0x160c31f48d591aa 0x1bba502c4791407)) (q (w 0x1cd2503c7370ec2 0xfe4504c76b0f2a 0x14f44034a0b8a16 0x6fc13d4a0d901a) (w 0x284616c81e8941f 0xff24edc9db0f81 0x1d8439b4a13937e 0x285e2fb8414942b))) (q (q (w 0x1e9250cc18d1151 0x26dc3d14a1b8f4e 0x287e25a8416943b 0x1d94510c7c30ee1) (w 0x289630886469447 0x14a2513c5f704f1 0x11bc2784a239446 0x1b6636c81e09453)) (q (w 0x19143e0c9e90f81 0xfc408a843093d3 0xfc650e85fc822b 0x28ae2c2824b0bb9) (w 0x1ee241fc83f0029 0x112c3154a2d8f4e 0x28c615388a6945f 0x52519c4330c55)))))) (q (q (q (q (q (w 0x163a51ac0cb017e 0x10bc2654a3786fa 0x54c0a583a1085f 0x28e60b487f28997) (w 0x1cfa51dc3090681 0x28fe3e38a3d8f4e 0x1e9c38c4a418812 0xd1c522c75b1487)) (q (w 0x194a524c4e1148f 0x1c641a34a4b8c2a 0x1e7c3404a4d8d22 0x294600486d5149f) (w 0x145c28d82070b1d 0x80410381dc94a7 0xaf40f4458f8b1e 0x293c3924a55856e))) (q (q (w 0x136a527c34d0012 0x17c432d495192a2 0x1a3c3da862a94af 0x296e4a7862a94b3) (w 0x1e7c3924a5d89c6 0x2986246840894bf 0x298e39887b70e2d 0x299608984670861)) (q (w 0x7a2533c29b05e9 0x191a15cc2b90582 0x12544ea4a69931a 0x1a2c34449d585a2) (w 0x1a7c3d787208d13 0x172c51b468b869a 0x14640ee851b0402 0x179428345cb8362)))) (q (q (q (w 0x1cc43b383f5146f 0x31400a47678d1e 0xab43fc87f101ae 0x1d843a14a6b8552) (w 0x29b612f81e88e87 0x137431582eb1275 0x1a443ab87b30f8e 0x102439d873f0d36)) (q (w 0xbae221860b07ba 0x1fe239fc60b0c4d 0x185c2fc4a6f9272 0x29ce22283f694e3) (w 0x138253ac60b0c55 0x253c2714a778776 0x270e4e184dc94f3 0x137253dc30f1155))) (q (q (w 0xeec2714a7d9372 0x2a0652d84dc94ff 0x7a2541c98b09b9 0x15bc314461d8c3a) (w 0x2a1e3b0871c950b 0x1382358c6970d61 0xc3c1fa4a898782 0x2a364e587b89517)) (q (w 0x1594184862707fa 0xfda547c5190a36 0x1cdc548c62b0bc2 0x1bbc34886950f72) (w 0x1a0400446918dd6 0x25fc53046818d06 0x53a341c3dd07ee 0xc3c44946958222))))) (q (q (q (q (w 0x1cde12e82728dd7 0x1bc2549c2970bf1 0x29440f046978d2e 0x29460da87368de3) (w 0xd0254aca4509c5 0x1b540f04a978776 0x2a6654683f68dab 0xd3254dc5df0a0d)) (q (w 0xad40f447258e4a 0x22bc40e82b58576 0x2a7e2f0862a953b 0x1a3c39887b507ea) (w 0x1e4e3ca87928d1f 0x138c2de87b58eba 0x2a8e52283409543 0xc3c29f8aa589c6))) (q (q (w 0x14fc1a04aa78776 0x197448c4aa9861e 0x198c4964aab922e 0x19a44974aad8cba) (w 0x10c2557caad126a 0x2ac630d84c10226 0x284a559c4451425 0x250c38b4ab58776)) (q (w 0x2ae65438340956f 0x1c6a55dc6690c01 0x1abe357871b8f2a 0x146255ec4451035) (w 0x5b440e4abf8b12 0x178c3234ac182f2 0x2b164db86ac9587 0x22563c44107e9)))) (q (q (q (w 0x137233dc67d0cf6 0x1234175467d888a 0x18762b1861c85d7 0x1032562cac507ed) (w 0xfdc397869b0e76 0x12345418a608d37 0x2a0e30a86548e77 0x2b2564c2e10cb5)) (q (w 0x262c2704acb8102 0x2212567c40f159b 0x17e2568c875091a 0x2b3a569c3eb04c2) (w 0x1f0c38a4ad58776 0x2b6603780ae95af 0x29ca2edc6690bb5 0x26fe1ee8445137e))) (q (q (w 0x21d256dc1850201 0x159c3134add8826 0x2b861f3841295bf 0x2b8e2b782af0c51) (w 0x10224c5c98b09b5 0x5a44e14ae5947a 0x261c3a94ae7891e 0x12a62548987869a)) (q (w 0x2072574c23d05e9 0x1ef456f4aeb8562 0x2b661268ad895db 0x2bbe32187c10b71) (w 0xfd2578c39909e5 0x2bce187862f151a 0x191a57ac3ef0bf1 0x18aa57bc4a105a2))))))) (q (q (q (q (q (q (w 0xac42288963151a 0x276112809c95f3 0x103a4f4c9e90b71 0x148a57dc32d0942) (w 0x2bfe2068afd8bca 0x3f2580c45112c5 0x2ba095cafb0256 0x164c3214b03812a)) (q (w 0x2c1e22883f6960b 0x2c26083810913e9 0x1f1a585c7c10b75 0x7941284b0d8f4e) (w 0xb92128c22105ca 0x1da2587c1e303ca 0x2c4e3148b11945a 0x104258ac02f0e6d))) (q (q (w 0x105258bc3ed0956 0x26cc1fc4b1987de 0x25fc1fb4b1b861e 0x1d843bc497f927a) (w 0x2c7e25d8656963b 0x3f2590c6b101f9 0x29ec1fc4ac5958a 0x277e4ef87709647)) (q (w 0x13fc2b385250c52 0x1c463d88710964b 0x1144593ca990c55 0x1032595c60b1653) (w 0x1c72596c52b1356 0x1abc07e471d963a 0x1edc3b946af868e 0x2cbe0288278963b)))) (q (q (q (w 0x2cc62ce859f13e9 0x1e42599c5e50a51 0x88c0e34b358f4e 0x17dc5138277166f) (w 0x2cee0dd85249673 0x2c9259ec0490201 0x1a6a59fc60b0b26 0x16e234dc3dd065a)) (q (w 0x177c2914b41928a 0xfec546862c9687 0x1da63d38768968b 0x48a5a3ca090a0d) (w 0x2c343ba4b498212 0x1dde3ca8776961b 0xfe258ecb1d0e61 0x13e25a5c3dd0dd6))) (q (q (w 0x2c225a6c3c30962 0x159c3144b4f8116 0x24d4250885096a3 0x6ec13c4b5391fa) (w 0x1dae3ca876a96ab 0x20725abc0250201 0x34c51a88a515f2 0x2cd438c4a359146)) (q (w 0x18ac51687a48e33 0x2d663058a2d8bfa 0x103c5adc9490f41 0x17f25aec32d0bfa) (w 0x2d6c2054b5f92fa 0xa625b0c3dd0bfa 0x2d7c49d4b638222 0x17f450e83f696bf))))) (q (q (q (q (w 0x2d962be8638943b 0x2d7a5b3c59311d1 0xcb447c4b698942 0x28061108a0096d7) (w 0x225adcb5b0bf9 0x1dc58446898d12 0x2db60ad81230252 0x14725b7c4b3082d)) (q (w 0xcb42954b718402 0x2dd604a815296e7 0x48a5bbc29305c9 0x1cf435c8409027e) (w 0x1cc439987b70f4e 0x1cc616889688d73 0x18aa399c2df1421 0x79c162496988a2))) (q (q (w 0x255e30a8956858b 0x97449c822304f1 0xbd44ed86488447 0x88c0f449db8b26) (w 0x1c641a34a118c32 0x2de61df85930b76 0x2dda5bdc4ff0a49 0x2c1a5bbc9390446)) (q (w 0x2dfe1ee8b7d87e2 0x104a3d2cb350f49 0x1e8c2fe4b358966 0x2e0e163827a9703) (w 0x2e1e3248b858376 0x4025c4c5930b71 0x1c343854b8b89d6 0x1f345c6c2f50e17)))) (q (q (q (w 0x2e4616882f4971f 0xb7413d822502a5 0x2e4e1df85bc844b 0x14a25cac7331271) (w 0x2e661968b9789fe 0x128457b8a3f0815 0xcb41a24b9b8c16 0x164c1968b2c973b)) (q (w 0x9744ab8a54965b 0x2e7e1ee8b2a92af 0x2e86024804d014d 0xd125d1c0bd0bf1) (w 0x19223b8c77115ae 0x164c2958ad7961a 0x1e9c3ba4ba5865a 0x1e9e1ee897e8eeb))) (q (q (w 0x25fe3e384a115c9 0xb443058b8f15ed 0x1af638686bc95cb 0x2bda5d3c3270829) (w 0x169c30e4ba98c16 0x1c4a5d5c6590cae 0x26d252fc34d14be 0xc3c48b4bad84ba)) (q (w 0xac10281b6975f 0x276026809c8057 0x16b2310c5630c41 0x157c2d545ad8abe) (w 0xce618183388b57 0xc82280c3070a01 0xc0419143218602 0xc9618083248647)))))) (q (q (q (q (q (w 0x163219dc3030675 0x15542bd458d8aba 0x15e62aa85788af7 0x6f22bbc5550aed) (w 0x67412d41bd8336 0xc6617c831884b7 0x168a0d3c199034d 0x6640d445a38aae)) (q (w 0x2e6629a8b988353 0x163a57dc0ed15f5 0x14c459f455d8aba 0x25861ad89608b1f) (w 0x2e921c8c49d0721 0x14e45964b3f8a72 0x2cc62ab8b30965b 0x2c92535c7ff14d5))) (q (q (w 0x14e45bc4b258a62 0x2576008895c96f3 0x256251ac00b1469 0x1a1c00449598332) (w 0x19fe33f80088d0f 0x8a004c6850011 0x1a6402240238d1a 0x2de35280b6808b)) (q (w 0x782342c6d103c1 0x1b5c0f0468d8da6 0x1a66371825a83c3 0xa4212dc6e504b5) (w 0x1bdc14846a58dea 0xa4637c82908da3 0xd32369c7210699 0x1c9c1a646d78e46)))) (q (q (q (w 0x1b96394834c8dc7 0xe5a1a6c72b0699 0x1d1c21243978e5a 0x10963a484248deb) (w 0x1122f5c79d0bd5 0x1f0c35240458f86 0xe5e3e183968d4b 0x1b42011c7b70045)) (q (w 0x1edc37a46d18f6e 0x17ae3db85ea8deb 0x2da351c7950d45 0x1c3435d40b78ec2) (w 0xa4638682908d77 0x1b4a342c7af0d09 0x1ec43a646d38f5e 0x1be63d8877e8def))) (q (q (w 0x1a3233fc7b10cfd 0x1ec436b468d8f62 0x1b0e3cf86c28daf 0x1bca365c79f0d95) (w 0x1e7c38946f38f3e 0x263c480088e1b 0x1b8a0f0c78903c1 0x1d5434e46e38f12)) (q (w 0x1c4e3aa87508d3b 0x1b92343c7550d0d 0x1bfc36346e58eaa 0x1ad637f86b48d8f) (w 0x1a82367c6ff0d9d 0x1bfc35f46a18dfe 0x1bfe46680148d7f 0x521abc3570029))))) (q (q (q (q (w 0xc0400a4305860a 0x1c8642d80148603 0x52391c8cb0029 0xc0c00a42f785ee) (w 0xc1e18380148607 0x521a8c3510029 0x21c400a435b86b6 0x1ca646380148e4f)) (q (w 0x52395c8bb0029 0x236400a472d9146 0x1d2646e80148e8f 0x523a6c8d10029) (w 0x1ffc00a4751917e 0x1d8646180148eab 0x523bfc88b0029 0x208400a47898fba))) (q (q (w 0x4e009835e802b 0xd7a006c00d06bd 0xd4c4b040118022 0x1e560b489d486bf) (w 0x172a3cec53b16b9 0x2c4ae45cb8a92 0xa9c15488328f3f 0x4400988d48f5f)) (q (w 0x1a6a3d8c921001a 0xf741588b070d72 0x4235cc451065a 0x2dea3dbc4ad096e) (w 0x82431d47c3970e 0x94a3ffc58d0fbb 0x1ccc13b42538442 0x30c06987269043)))) (q (q (q (w 0x8f42b38b9290b7 0xf94197868090e3 0x1b92445c40b081e 0x2262451c49f0932) (w 0xc3c48c48bb8b26 0x230e2a08918917f 0x23a2463c54111c5 0x206a465c8e30a7a)) (q (w 0xc12466c2a9055a 0x18da468ca270386 0xf0c27847ff8ffe 0x1ffa46ec4b711b3) (w 0x224a4aec40106fa 0x2d3c0a249618a82 0x27560a2808d0282 0xefc2fe87a50b79))) (q (q (w 0x5e453f4b4f8a86 0x2e1e1d680b096bb 0x253428485df0c4d 0xf7c5274b939286) (w 0xeec1a44ba587c2 0x2a5654a83489763 0x195a5d9c9b707f9 0x81c0db4bb58c2a)) (q (w 0x18ec2f88273005e 0x121c5124bb78c7e 0xecc1dc834c944b 0x2ee62f784148773) (w 0x279627189e50b79 0x194a244c48909b9 0x29925ddc5910906 0x299630b84bf07da)))))))) (q (q (q (q (q (q (q (w 0x2ef637287810af5 0x121c512898d09b9 0x10d41fa4bbf886a 0x2f0e24384dc9783) (w 0x10d42444bc5886a 0x2f1e1c0858c8913 0x26dc4b2894107ed 0x2f2626e87590eae)) (q (w 0x18ea5e5c4bd0f61 0x10e45e14bcd8c32 0x2f3e0fd81b69787 0x18ea5e8c37f0111) (w 0x1c641a443818702 0x131425f87b08e33 0x13fc2c9852297a7 0x44009872c97ab))) (q (q (w 0x1fc0584bd7801a 0x34008874897b3 0x15942db4bdb9252 0x24404080a697bb) (w 0x15542ab85b697bf 0x67c284885e97c3 0x68439b4be38332 0x2f9e2b3850697cb)) (q (w 0xbe417f88c511ae 0x156c314892297d3 0x182c5a84beb8aaa 0x2fbe2ad862697db) (w 0xa8c5f8c60f0c55 0x84c10a864497e7 0xbf417c83f497eb 0x1b4c3be857897ef)))) (q (q (q (w 0x2fee0f78bf98aaa 0x2ed25fec65f1495 0x15642844bff85c2 0x2fbe2aa8bee9803) (w 0x300e2b983150ecd 0x22da602c29f17e1 0x14a2603c83b098e 0x8445bd40418082)) (q (w 0xe4c2914c09842a 0x10601f80409817 0x185417084c70cad 0x24d42638850981b) (w 0x304627f8506981f 0x190a609c36f17f5 0x22c260ac55b0aae 0xdbc2834c178cbe))) (q (q (w 0x306e27f80409833 0x300260ec2e110a1 0x2a6c3144c018aaa 0x308627f879a983f) (w 0x3400980110e51 0x309606e87469847 0x191a613ca870f55 0x120c20b4c29858e)) (q (w 0x2f5e4578bd69857 0x104a287c1a10a1d 0xd9c3b34c2d8bee 0xc9c6154c2f86c6) (w 0x15542ac85069863 0x30d630986449867 0x1ea261bc5a51495 0x16144ec4c398eee))))) (q (q (q (q (w 0x262261ec2bd1877 0x1e042bb4c3f8cbe 0x15942ee4c418dca 0x311632f8c3c9887) (w 0x4c00680110ea1 0x29141a44c4791ee 0x1ccc32b4a4589c2 0x30f630a865f187a)) (q (w 0xfd2523ca4709c5 0x186431e4c4987be 0x313618983449897 0x1ec2627c95f0821) (w 0x2c442834c518c2e 0x3156193841698a7 0x315e39b8b15036d 0x7a452a85850c71))) (q (q (w 0x316e1f7841898b3 0x315a62ec6510bf1 0x2dde49c8b77161e 0x317e24884870dc9) (w 0x318624884870e49 0x2f02631c4451791 0x4c5ed4bc187be 0x131c41e4bdb9252)) (q (w 0x13145eb4c6591b6 0x19744ec4c67897e 0x31ae2b385bc98d3 0xf42636c43309b9) (w 0x110c26e4c6f8732 0x31ce22584dc98e3 0x1d9a63ac3270831 0x5263bc4430ace)))) (q (q (q (w 0x137a63cc0db01ba 0x189a63dc5bd0f6a 0x32463c4c7d8c1a 0x31fe4dc83fc98f3) (w 0xfda2b0c5610a01 0x320626e89b99372 0x320e39b82bf01c1 0x292c642c22b0b55)) (q (w 0xe046344c87976a 0x13744c686429913 0x160c23a86aa931b 0x323604a80ac9917) (w 0x255c62b4247848e 0x32461118a54991f 0x1cda649c091014d 0x255c6478639040e))) (q (q (w 0x17fa647c65d0c2a 0xe342704c958cc6 0x141a64bc3af0682 0x24fa64cc30d0ae6) (w 0x25344db8573062a 0xe2c1c385229937 0x24403f872c993b 0xd0264fc0af0162)) (q (w 0x1e142d14ca1864e 0xbec17c83409947 0x329e24984e0994b 0x9d2654c1bb03b5) (w 0x12f42084cab837e 0x32be0fa81a6995b 0x28b2658c31707f9 0x286c2fe4a2d8bc2)))))) (q (q (q (q (q (w 0x32d626e8cb38eb6 0x188265bc2a90c51 0x136a310c64b052e 0x1a9c07a464b8776) (w 0x1a9e1de84e081eb 0x24da65cc1730cf9 0x6ec13d4cbb8bc2 0x164c305896c997b)) (q (w 0x534114809a997f 0x182c5774cc1829e 0x16ac32a4aef8b26 0x331633586029987) (w 0x1f14663c94d16a1 0x332e33286029993 0x27a62b3860b13d1 0x17f2666c3dd1439))) (q (q (w 0x19b431b4ccf8a66 0x208410389d899a3 0x334e39b825d0cc2 0x220443f823d169d) (w 0x81c0db86030afa 0xb9413b41b78aca 0x335612e86190446 0x2d3a0dbc1b70c71)) (q (w 0x21fc31e823d0aca 0x19ac33684ef1102 0x2c546698cd5036e 0x1f540c3887d0e6e) (w 0x21f4648886d0322 0x13be29d85fc836f 0x304648c0490e4d 0x97413c80d10202)))) (q (q (q (w 0x335612e827899a7 0x18da0dbc1b719a5 0x12c42d4cd38afa 0x335e1f38101082a) (w 0x3366440828110d9 0x6de0db886b198a 0x2e0266dc7cb0c91 0x2df25d9c30f1766)) (q (w 0x14ec5bec451145a 0xab4301888119bb 0x220c0c6881910da 0xa044f34cdf836e) (w 0x220266fccdf10da 0x337e66f8ce18c06 0xbd4380896512b5 0x21fc30582d1047a))) (q (q (w 0x338e332866f110a 0xa044f3ccdd13cd 0xab466f8ce31102 0x20dc40c87d510da) (w 0x55c0c3818d0322 0x21aa66fc1b71106 0xab44f34ce3819a 0x220c1408ce31032)) (q (w 0x12459b49e7836e 0x2c2a59bc27704f2 0xefc11e895b0b26 0x18c13d87d5058e) (w 0x2cdc13087270092 0x19bc297860b10fe 0x332c3018605110a 0x1c644384b378202))))) (q (q (q (q (w 0x2d5c59b4719877e 0x6dc44189e71102 0x17945a241b799be 0x28541fd49e78bbe) (w 0x18b428385e10eda 0x250c5c0462d93ce 0x2cde1968b7893cf 0x12c45a2c04b0671)) (q (w 0x32425bcc413082a 0x15fc28f4cdf84c2 0xe641ce8c4e99cb 0x6de0db886c989f) (w 0x404673c04904f1 0x12341968a4899d3 0x268c11e887e99d7 0x123c44086030cc6))) (q (q (w 0x21b441b8281054e 0xef46758885135a 0x9ec3ea82c702e2 0x40402a804900c6) (w 0x6dc43b8cd710ea 0x14bc067881910b6 0x335c3028cd899af 0x33b64a4840a99af)) (q (w 0x14bc3024cef8eae 0x33ce4a784de99e3 0x18ba67ac48315c1 0x33de154856718a6) (w 0x270a677ccef09b9 0x173c6374cf9865a 0xd4c04482210156 0x133c587819705ca)))) (q (q (q (w 0x97c13d864f028e 0x2cbc19b8051009e 0x2b3a67dc4150826 0xb3409e89f50652) (w 0x31ec4d1837303f2 0x64522413d8776 0x8ec36c401f803e 0x41409e8687046a)) (q (w 0xeec00f81070212 0x1a041f28936827b 0x16ec10e828d0daa 0x1f5411e80771346) (w 0x7c09e8837030a 0x21ec43788550776 0x1e4c3ab8949006a 0x7e0ab84dd0eba))) (q (q (w 0x19a44428a751105 0x48c00f887f0cc6 0x1d6435d894d0252 0xa9c0ab84dd0ec6) (w 0x33ec00fc8750a5e 0x6dc43b886d0c0a 0x216c0698cd701fe 0x181209ec0cf1032)) (q (w 0x4f443683e7003e 0x335c0db88770c06 0x7e067881910b6 0x5542d583590235) (w 0x97c02681c50cb6 0x26d417089ad0be2 0x123c41b86030cc6 0x120c67a887515a2))))))) (q (q (q (q (q (q (w 0x30c42d81b710ee 0xccc295413d819e 0xb2c3c689f51442 0xf044ed85bb059e) (w 0x1f540f58593047a 0x20dc12f818503d2 0x2cfc16382d104ee 0x215443e81bb038a)) (q (w 0x14bc0ab887b10de 0x184c0838290851b 0x61436488370d1a 0x8ec3e687d5037a) (w 0x192459f823d046a 0x9e4163825513b6 0x21ec42a828d04f6 0xa362c9803502ae))) (q (q (w 0x21d263dc3e719f5 0x21fc1538c7b051a 0x1974334888510da 0x206443b86050c06) (w 0x112422584391106 0x3fc0db8877003e 0x206442d80d319ae 0x21d200fc13d019e)) (q (w 0x32cc270413d882a 0x120c2478adc851b 0x2b762258cb490b7 0x1f1266bc5f704ed) (w 0xac449d860b14b2 0x7c66c4cfb8896 0xac42f08a80803f 0x13743ac89b7160e)))) (q (q (q (w 0x150c2fe4cd98886 0x150c1dd828c99fb 0x4045ab8cde851b 0x123c41b89b5135a) (w 0x206266fc87515a2 0x15143024cff98c6 0x340e4a489369a03 0x21fc682c6690c05)) (q (w 0x138422183bb1106 0xaa45484d0789ba 0xb444ff4d098886 0x21fc32e88851a17) (w 0x34244418d050c06 0x25943ac894d136e 0x21cc0b48d070eae 0x21dc1408881003e))) (q (q (w 0x1052683c86d036e 0x2cbc59c4d09944e 0x216c43a85f7082e 0x21dc6838483091e) (w 0xe8419c4d07836e 0x2ce4687c4131a1b 0x32440804d1180a2 0x17dc13b814716ae)) (q (w 0x344420b8b19082a 0x40402587269923 0x104c130814716ae 0x3424513827904f6) (w 0x5fc67f4c919922 0x5ec6754cff82ae 0x15403187d5077a 0x33fc5ab81010e4e))))) (q (q (q (q (w 0x98416386050a5e 0x9e413d888515a2 0x33ae6488875135a 0x33fe1638bc91109) (w 0x9dc4da844502e6 0x1c9c05f80bb1032 0x337c5ab81010092 0x1f541de89be8177)) (q (w 0x55c0bf81851032 0x324443a8ceb0176 0xa044408d07106e 0x21cc0db887710da) (w 0xcb4567401f803e 0x338a05dc3bb091e 0xfbc43a4c91803e 0x105266fc48f10b6))) (q (q (w 0x33ae1f78ce39a1e 0x148a683c06315b5 0x27fa687c5950656 0x138a688c2d1092a) (w 0x19f2689c5bb0f6a 0x3443934d159966 0x120c568841307de 0x9dc1638bc9175a)) (q (w 0x2eb4442844504ba 0x2f2420b8ad09a2f 0x1240288101028e 0x9dc13c8d17058e) (w 0x111412e8bad110a 0x346659784169a2f 0x216c66f8875060a 0x4f242dc483091e)))) (q (q (q (w 0x2cbc1fb83db07ba 0x4f40608726827b 0x216c33e8759136e 0x34441b825d02e6) (w 0x345c43b8819088a 0x5cc439801f10d6 0x324440c81b710ee 0x32cc271413d90da)) (q (w 0x21ac06a813c9923 0x29e4317401f803e 0x29e62c4863c827b 0x54a66fc25f04ed) (w 0x32cc26d409b8136 0x346e49c886a9a2f 0x24da68bc48f1a2d 0x28840dd8b339666))) (q (q (w 0xb1c3d0827b1292 0xcb429d8b5f0bfa 0x347e0b989be9a3b 0x24dc2c9874319b5) (w 0x34864db83f899b7 0x348e0b4848f09c1 0x9ea692c2dd04ed 0x1e842fe4d27844e)) (q (w 0x34ae2198cb49a53 0x18025d9c5411765 0x34be3318d2d8a8a 0x136c2ef833f0a51) (w 0x1a3c3bb87570c56 0x1cf43a08949129a 0xcb422183dd126e 0x34ce06d88189a63)))))) (q (q (q (q (q (w 0x1374221844b10e6 0x1fdc13f886b02f2 0x255269ac759003e 0x112c69949558456) (w 0x7c3fb827f10d6 0x3f405087d49a67 0x65407681451742 0x8c444289b5106e)) (q (w 0x1af44b282f51276 0x1d8c3ab870b0d62 0xb1c13c84d309ba 0x1cc06e80c90e4e) (w 0xab40bc89390252 0x21ac12e80db1032 0x34cc00f87f704fe 0x1052039cd350d6e))) (q (q (w 0x1cc43a80a187ce 0x3740648727165e 0x1fdc13f886b04ba 0x3c0704073803e) (w 0x158462e4d338016 0x1ccc43a81b50832 0xfdc44283db07ba 0x34cc15a87371792)) (q (w 0x21f449c8223058e 0x110c69a89b702f2 0x974597807310e6 0x7c3fb827f10d6) (w 0x2064062872698bb 0x18ac14d82ad162a 0x110c62e83f70bc2 0x26dc4a6807310e6)))) (q (q (q (w 0x1fdc13f886b1a6a 0x6ec5cc4073803e 0x88c0e382789033 0x9fc62ec86b04ba) (w 0x34d600f87f71a67 0x21f449c8b9519fd 0xb2c3784cff836a 0xfdc5e483e1059e)) (q (w 0x323c65881eb110a 0x26dc67f887918ae 0x215443e84dd0eb2 0xd40bc887b10de) (w 0x220c1f98c8304e2 0x2c142888100e6 0x9fc4358d35001e 0x1492378c01f0fee))) (q (q (w 0x164c298895b161a 0x182413c81bb09fe 0x2214334863d10fe 0x315c6478bb7040e) (w 0xb1c12e887d10f2 0x1d7c53b48799272 0x15f443f8d110f96 0xa5c16b863d106e)) (q (w 0x1ccc442822303d2 0x6d643c887d036a 0x5e413886f10866 0x21ac1f98c831272) (w 0x2204039888304fe 0x2c00f87f7050a 0x34b2378cd35001e 0x178467648798cd2))))) (q (q (q (q (w 0x2ede27087950eae 0x88c52a81b50e6d 0x1cc441817910fa 0x21ac14288811272) (w 0x6d600f87f704fe 0x1cdc2fc85110a01 0x181430186330c62 0x1bc443981b507fe)) (q (w 0x97443e80731106 0xa14440827f10d6 0xff2039c01f0fee 0xcb420741b5861e) (w 0x2b3c07d8a488a03 0x18c653484dc8a23 0x2fe2319ccbd1731 0x3bc34446f183ea))) (q (q (w 0x1c941a6888b01d2 0xe461c8839694d3 0x25944a485990652 0x315e4d58522959f) (w 0x13fc5f34c83881e 0x1f063e085b697cf 0x1002647c593160a 0x1cc4364cb187ce)) (q (w 0x9fc5d6886a80e7 0x32f600f87f710da 0x1fdc436828519c1 0x255430e4ce1803e) (w 0x187639986590cae 0x7c3fb8d3310d9 0x33b4005885a99db 0x9740398cbd106e)))) (q (q (q (w 0x1fdc436827f10d6 0xc3c5054837803e 0x32f627f853510b7 0x9e40e3825d1a31) (w 0x97441b8ad10446 0x1fdc436827f10d6 0x1ce0398483003e 0x2bfa41bc05f166d)) (q (w 0x16ea568c9491442 0x18fa57fc4f3075a 0x2c343224cff88d6 0x34ce5a383f89a33) (w 0x3ec2064d35861e 0x1cd44a4871b068a 0x3ee1ee83f90e5e 0x34e61968d37861e))) (q (q (w 0x2f9215dc2bb14a1 0xf745964a518536 0x21b413f8d1a97cb 0x14aa68dc01f0fee) (w 0x14e42c9832d16aa 0x9744ad87c70eea 0x19bc43f827f10d6 0xb1c33588830c16)) (q (w 0x338433288851a36 0x1fdc43682851102 0x34ee0398877003e 0xcf43ea823d0b75) (w 0x94429580af07f2 0x12d40dd8049009a 0x21cc1ed84eb09ce 0x28420a841704f2))))))))) (q (q (q (q (q (q (q (q (w 0x1dd43c98d3b10ea 0x1f143e387c9136e 0x2cbc2c9895b0a72 0x9fc435825d19da) (w 0x2214305866f10fe 0x338433588830cca 0x1fdc43682851102 0xb1c0398877003e)) (q (w 0x28dc1fc401f9a36 0x13fc2988508809b 0x29fc4a7862e80e7 0xfda128c4470ada) (w 0x2fa220fc41d083e 0x139e462853d13ce 0x138a3eac0310801 0x110c5fb47f782da))) (q (q (w 0x28de1fc88b890ff 0x19625fbc48d1971 0x150c54b4ce18b4e 0x1f2676c2f905f6) (w 0x12c45784d1b8d3e 0x309e613834495e3 0x34ee009800d05ed 0x105269ec5b10c91)) (q (w 0x133a69fc4130742 0x104a6a0c4150742 0x5a426e4d438986 0x351e2a4886e9a8b) (w 0x17fa6a4c337082d 0x25142db4d4b8cde 0x321432b49458a0e 0x3544444c858ca6)))) (q (q (q (w 0x2a1c3d585fc9a9b 0x33b667685431a9f 0x104a4c9c9931171 0x3544c94d518bde) (w 0x354e2a3886e9327 0x34ee46480111a75 0x17f26aac2210bb1 0x309e17c82fb184e)) (q (w 0x355e25584b11a75 0x3566256861b0861 0x356e1cd839d0cb1 0x2a126aec77717a9) (w 0xefc2dd4a858556 0xfb42094d5f847a 0x358e06182f69ac3 0x19bc6b2c54b0c0d))) (q (q (w 0x1de45438ca49acf 0x32926b4c5390a46 0xeec49b85391296 0x164c6b4494b85fa) (w 0x19226b4c2ff05f6 0x34c6b14d6b931e 0xf3404180b09ac7 0x35be24184129adb)) (q (w 0xbda2eac5a90ba9 0x13726b8c06700da 0x28da6b9c15f091e 0x6cc4374a3781aa) (w 0xfbc19b851b05ee 0xcde20984170be6 0x15f44db887f11ad 0x33b42fe88cf0f46))))) (q (q (q (q (w 0xf9c28b88b90a76 0xe8446084150be6 0x181446983371aae 0x207c0c587da866f) (w 0x1d7c1a0867d077a 0xbec2fe87ab150e 0x35d6080815705f2 0x23046ba84011171)) (q (w 0x104c2418d57084e 0x14ec19b8d3b07da 0x319219bc60511a6 0xac456e8b5902be) (w 0x11a423a88c111ae 0x100440f84830866 0x35406784131112 0x34843d14c6587ce))) (q (q (w 0xbe417e8d3b8bfa 0xcdc63288b91aaf 0xcde30288d30a76 0x21bc44480c11ae1) (w 0x98413c4c658502 0x35de63288a09aeb 0xcda6bcc3ef16f1 0xcde30288d31aee)) (q (w 0x123c46d8bad1079 0xa044448993091a 0xcdc45e82f905f6 0x22e24c9c8c11142) (w 0x1cbc1fc82811a9a 0x147a6bbc2f905fa 0x6c41398b950412 0xa040db888904ba)))) (q (q (q (w 0xa0444441b79192 0x12840db88da9af7 0x22846bb89490812 0xbf417d8979107a) (w 0x31944c98337117a 0xbe417e8a36836f 0x6de0db88a0866f 0x6de0db860511a5)) (q (w 0x13944c9cc7b0201 0x28de0508ae10096 0x233a632cd47036d 0xefc3ed4c7b9aa6) (w 0x23045438191194a 0x4042fe8ced0f56 0x355c45c80c31ae2 0x31ec469852f10de))) (q (q (w 0x22820dbcc65036e 0x31ee4448c658502 0x186030869d0d99 0x76445081b11af5) (w 0x15f432f86368d3b 0x19743014ced8c2a 0x2fa4504887e9aa7 0x35743a0487f91ae)) (q (w 0x21fc6a988db14c2 0x14c446282fd05f6 0x10cc67b487f918a 0x17dc12e84011112) (w 0x288429481bb04f2 0x235c5f488a10eca 0xbfc17c82fb1aa6 0x252a6abc52f118a)))))) (q (q (q (q (q (w 0x18146ab88db091a 0x21fe0db887f1172 0x20f44d681bb172d 0x298420488db091e) (w 0x1e846abc9491442 0x21fc469853d0bfa 0x6dc46282fd05f6 0xbf417d8d5690ff)) (q (w 0x355e2998d290a66 0xb1c2f5825504ed 0x19a446b893b0c16 0x1cf43a187cb0c06) (w 0x26bc46d848d14c2 0x234c17f82fd05f6 0x231443f88cf1aae 0x55c695487f836e))) (q (q (w 0x358c02581010802 0x104c20a84830a82 0x231443f88bd07ce 0x14cc69d4d2b836e) (w 0x355e45c82f905fa 0x355a6aecc390bf9 0x34ae0db88c51a56 0xce26abc445103d)) (q (w 0x35de1d08d7180a2 0x9dc2fb8413082a 0x284a6bec27b1af7 0xeec0ab80cb1aae) (w 0x33ac17b88cf0202 0x21bc0e1854b039e 0x34ac46982f90c0a 0xce26abc87f117a)))) (q (q (q (w 0x10541d08d7f965e 0x51c0804d818826 0x355e6ab88b89b07 0x152c46783bb1ad1) (w 0x181432788db10de 0x355c51384130c06 0x22f469588d31afa 0x28dc6b14d5790fe)) (q (w 0xf9c20080d3019e 0x34ac46986030c0a 0x21fe6ab887f117a 0xab444480cd103d) (w 0x1dac3dd8b510552 0x233c450860b17d2 0x332c337852f11b6 0x6dc46286030c0a))) (q (q (w 0x21fc4608cc511ae 0x6dc2a088c490ff 0x234a0dbc87f11a6 0x358a51bc87f18ca) (w 0x11ac2004c6580a2 0x11ac33086aa9a57 0x22244db83369aaf 0x21fc4698b81146e)) (q (w 0x12c68441b7836e 0x70c43743378092 0x28de1a984ce90ff 0x35325c0cd470c09) (w 0x2e044698d478502 0x6ec2944d639142 0x35f629782ff05f6 0xbf417d848f0811))))) (q (q (q (q (w 0x361e20988bc9b0b 0x230441e8d850c9e 0x182c46d8ccb05c2 0x9ec13c82550f36) (w 0x25245108d7d144e 0x180c2978be90eca 0xbf427388d30c0a 0x2fa66b1862305fe)) (q (w 0x21bc6b1c54b0c09 0x2fa4467828111a6 0x2b725f4c8a11a9a 0x351c4504add82be) (w 0x98443f82f69a8f 0x361a43fc1b70062 0xf044d18483091a 0x2c3c68387db047a))) (q (q (w 0x5cc43f827b058e 0x222417b881f054e 0x17dc12e8261019e 0x331446081b70062) (w 0x233c4508d5311b6 0x1f6e5f488d71a0a 0x29843a087771af9 0x21fe30282fd05f6)) (q (w 0x22f41f38c650829 0x236c66288c110fe 0x234c5f488d71aa6 0xcdc4c9487f9a8e) (w 0xbd469e8d229327 0x1d0c38587570f96 0x22f453087451292 0xb7441e84951326)))) (q (q (q (w 0xbdc0f482a702e6 0x9843ed881f1112 0x33c163825d04be 0x233c43f827b04f2) (w 0xc446088db1142 0x33146a986031a0a 0xbec6a388d30c0a 0x235c0db82fd1192)) (q (w 0x2e0419247db97d2 0x20f63ed81b70062 0x234c17b80c118f5 0x3574294487f907a) (w 0x76429d81bb1703 0xbfc17d80270066 0x21bc41e88d3036e 0x70c033869c8067))) (q (q (w 0x234c437803310fe 0xefc0304033907a 0x14a46528597037a 0x1eac5108a870a46) (w 0x233c2fe8c270f42 0x1c00282fb0a8e 0x20f446980f905fe 0x1643780330a5e)) (q (w 0x1f6c00280310649 0x12dc61b4005836e 0x34009872a800f 0x1caa019c8e70022) (w 0x1caa030c0c101a2 0x29f20dbc0bf0196 0xbfe2228a7302be 0xc961b7841d0699))))))) (q (q (q (q (q (q (w 0x6f234ec2bf1039 0x1f6e29185290436 0x20f62b389e70a0d 0xedc313836b0681) (w 0x14e4687486f8ada 0x279e0bc8a3890ff 0x28e60f482b91895 0x1d52347c4430d1d)) (q (w 0x202c00680110026 0x2fa63998a8294fb 0x18dc104829303d1 0x940ea4c278c76) (w 0xfb46564c37805e 0x182c1588a2e9897 0xef40b384e0945f 0x8b41d485aa98cb))) (q (q (w 0x2e644d5840e845b 0xab45404c7b865a 0xa5c5d14ca58896 0x7a43908561052f) (w 0x97443081ab0386 0x2c5413c88551747 0x21841118a5504e6 0x6c442a4cad84ba)) (q (w 0x88c52a8273195a 0x32b649c825d10c2 0x152c42f869310c5 0x291a349c1990a92) (w 0x1a4c3024d0f8776 0x219c064885d08a2 0x88c43082b5102e 0x11443494d3d995a)))) (q (q (q (w 0x374012885d03ba 0x219c0e18d3d0e42 0x97415a881704f2 0x7a410181fd195a) (w 0x218411189390526 0x6c45d1469390aa 0x1a4c58a827310aa 0x97449c822304f2)) (q (w 0x218619685288d27 0x2c125d1c9d30c89 0x1492656c5fd12fa 0x12c419c4d3d8b26) (w 0x3536187850a9a8f 0x1fd26bec19f0332 0x30e42924d85850a 0x30406887209873))) (q (q (w 0x1c8612e82790386 0x361261ccc390bf9 0x216434988650e42 0xcdc080469390aa) (w 0x159414d863c8e43 0x361e1b683409b0b 0x325256bcad70a49 0xdf41904c958a96)) (q (w 0x362e2418b049b13 0x34f60cf819b1a79 0x3636305848d0c85 0x18a26c7c44312c5) (w 0xef42714d918aee 0x9b415888169b27 0x215c0cc819d019e 0x159c4314d958d26))))) (q (q (q (q (w 0x15242a5885f17c6 0x9fc42b4be38a5e 0x215a6cbc8590d26 0x21526ccc6930502) (w 0x366442c4be397c6 0x97c13a486590ca 0x217e6be885e9b33 0x13ea581c2431605)) (q (w 0xd9422c4d7d8736 0x367612f8b629b37 0x21526cfcd0d0829 0x1a5c1364da19ac6) (w 0x164c15385250ef6 0x180c32e886910b2 0x67c0cc819d0336 0x3684431869310ae))) (q (q (w 0x1fd406788170a5e 0x36543fa419b9b2e 0x67e0cd88671b2e 0x67c376876b17c5) (w 0x66e302819b10ce 0x2174297854910bd 0x2154302819b8336 0x21a20cfc6ed0ed6)) (q (w 0xaa44338d531a7a 0x66c3b28a2104da 0x6640ce885910aa 0x1a4c42b8da110c6) (w 0x2194302852f033e 0x66e184850c8333 0x13e20cec5850c7d 0x2c120cfc191079e)))) (q (q (q (w 0x143fe4693961a 0x18606a8060800b 0x2e5a3fac66711b9 0x14cc5bd47fd8a66) (w 0x21562998c1a902f 0xc9242bc3e71a85 0x118c1af43258aaa 0x21662988bd486bf)) (q (w 0x326a42ec53f10e1 0x3c675485f889a 0x219630a8c8890c7 0x20f2433c5551779) (w 0x5b4559483d8a7a 0x1c6629f871890d3 0x2b3a438c181193d 0x5b463148dd893a))) (q (q (w 0x2e5e2468bb6959f 0xf5a5dbc5351a71 0x21921ebc3d9069e 0x113460143d98cba) (w 0x2ef61b28c2e90cb 0x23725eac48d19b5 0x234420a48dd8762 0x11041a64be39632)) (q (w 0x19845254c03886a 0x2aee2a58aba9837 0x2e62617c5610bf1 0x3a42064c63963a) (w 0x2c1a644c32d07ca 0x178c2f4862b151a 0xeec2b3813c9937 0x34e61968522993f)))))) (q (q (q (q (q (w 0x24446114d3d89fe 0x350e30a85f89847 0x36562c282bd0c7d 0x164c206803f0a55) (w 0x23741a68689065e 0x66451089490bca 0x28762f28a1c9b2f 0x214201dc03b0379)) (q (w 0x70c0ec4da1975a 0x2c0724da380ce 0xccc5274da5801e 0x66449e840901d2) (w 0x1b5c3a984a6949f 0x1d4e196840c894f 0x54c0aa817f0235 0xef40b88c908237))) (q (q (w 0x123c47f41558896 0x12344294da7892a 0x13d26d3cda71086 0x86c2dd4d7d9afa) (w 0x7bc4334da98422 0x2c12433c5b70b76 0xaac315498f931e 0x2c2e58586489b57)) (q (w 0x14241b6856b13e9 0x190a6d6c1990a16 0x27d26d7c611092e 0x36c60cc8497093a) (w 0x36ce270836509b9 0x2db2584c1991611 0x6645984b6d8332 0x19ee0cc867a9663)))) (q (q (q (w 0x19fa004c1990011 0x6645d2467f8332 0x1a260cc8688974b 0x1a1a340c1990d01) (w 0x66436c46878332 0x27560cc89d48db3 0x1b5236dc1990db5 0x66434246d58332)) (q (w 0x1a360cc868c8d0b 0x222a0f0c19903c1 0x6644fa488b8332 0x6660cc8a6893eb) (w 0x244c534c5490c09 0x13c1804db59256 0x1bc06180ab082a 0x36de682880f0fd6))) (q (q (w 0x36dc47d887911e5 0xc245e8850d1b6a 0x21e62ef84010faa 0xf9c47d8d0511f1) (w 0x152c2ed487990f2 0x24c46b1892c8bb7 0xfcc22c811f10f2 0x34045d748798866)) (q (w 0x3406476892d07f2 0x36d4474830f0a19 0x143668085df0bb6 0x245429485471951) (w 0x1bc187833d067e 0x203c49587eb07f2 0x24dc43c850d11d6 0x1d2c0f5823903da))))) (q (q (q (q (w 0xe2c3698c1313ea 0x13846d983ad0b62 0x177c2ab859109ba 0xcfe10a8231000a) (w 0x143603381c303b5 0xbd22d8cb0f0371 0x28543af8703067e 0x1ba44a48a210ed6)) (q (w 0x5a437386ed0dde 0x289449d86491282 0xb4424a86470c26 0x27d41868506867f) (w 0x1bb66018bc88bb7 0x23e41a083e7174d 0x244c1de8937061a 0x25245218d110482))) (q (q (w 0x36cc5b387570eb6 0x15242ce89f50dda 0x1b74302852f0a96 0x8540f6868d0db6) (w 0x289432485571282 0xcfc13680050c26 0x5a4140827f003e 0xb4424a86471586)) (q (w 0x244c0d18b308ddb 0x1c243af8db313b6 0x18142a5854905ea 0x184c51286490dda) (w 0x7c19f826d000a 0x2b0c0b4828104fe 0x1bb616884950c8e 0xed4283836f09bd)))) (q (q (q (w 0x167c0d189f5061a 0x24ac2a389150b3a 0x1c244a1875f13b6 0x14bc2ab82f50e06) (w 0x21e624a8c648ddf 0x23ac609c0cf1061 0xdbc1b983fb0252 0x1aec4db89430a0e)) (q (w 0xc3443c87630eb2 0x9042a389151662 0x28944a081691256 0x14bc40780050bbe) (w 0x8542ab868d0dba 0x125432386130c92 0x1bbc0f68d1105a2 0x184c2ef8a250c92))) (q (q (w 0x7c19f826d000a 0x191c14086ed04fe 0xb440b484951586 0x24dc67588fa87f7) (w 0x1fac43c87571292 0x774036806f11aa 0x125416889410462 0x27d2377c80f1b46)) (q (w 0x137c052837103e6 0x2352052c055077a 0x65c1b8c0bf0196 0x16742cf80a50202) (w 0x155c24a84d30272 0x6844078da3000a 0x9340ee409f813e 0x27c49587eb00de)))))))) (q (q (q (q (q (q (q (w 0x1c24351875f0b26 0xfec37782f50e0e 0x9b40d086ed101e 0xa0413f801f067e) (w 0x28943248ac302d2 0xb4424a86470c26 0x296371874e813f 0x20a219fc427099d)) (q (w 0x1a1c36c43fb94d2 0xf9c6a08ae08d47 0xce43ea89928ddb 0x105406783a108c6) (w 0x180c33a8ae10dda 0x152c47c88e907ce 0xc3c5fd85068ddb 0x66a377c4890886))) (q (q (w 0x7542008bfb0342 0x24dc0dd83db07c6 0x13fc11886ed1732 0x19d431185491226) (w 0x152c26988e90c06 0x244c03784ff0dde 0x10cc1d783bb0fd2 0x13742708db318ca)) (q (w 0x250c24a81390c82 0x1f1c3ba8a3d0f8a 0x1417a87cb0ebe 0x15242a5852f04fe) (w 0x27c3e6870b003e 0x20320cdc16905a2 0x12542a5819b14ee 0x7c13f87cb0ebe)))) (q (q (q (w 0x9b20cdc169013e 0x66c30246ed84ae 0x1bbe1de87ec8337 0x21e61de83bb0fd1) (w 0x175c04483a90155 0x2261a7857d1472 0x19cc3058c430c51 0x6e24c9c6411262)) (q (w 0xcf429440898112 0x250c29a84ff0a16 0x28963e387750f8a 0x22453bc5ad0bad) (w 0x24540d781b30afa 0x6ec0df8993144a 0x1bc0ee81db0342 0x31941dd87eb1256))) (q (q (w 0x13742708433075a 0x1254269864104ca 0x1f2c3af87c5129a 0x248400f82f50462) (w 0x9fc140819b101e 0xb4404f87cd0e16 0xeec495408982d2 0x1bb434649938a8e)) (q (w 0x14240f782410dba 0xeec1de84ff1812 0x1f144a187cd0d2e 0x14bc48f87c70eea) (w 0x1b42376c993122a 0x1a342bc860f0216 0x1b7c34085070df2 0x904198833d0dba))))) (q (q (q (q (w 0x13fc0dd8c090a52 0xed43f5806f03aa 0x7b40d283bb077a 0x245437681a104ce) (w 0x1dd43e289431326 0x14bc48f82310f8e 0x66c407808909c2 0xa0413f801f000a)) (q (w 0x1f2c385875f05ea 0x1254168809f0f9a 0x6fc13c408982d2 0x27e31e8a390be2) (w 0x186413c81bf03d1 0x14c456b410b8be2 0x4020cdc4ff0b26 0x1b7e0c586dd80de))) (q (q (w 0x1bb636a86cb0379 0x20c440786df0fd5 0x28961dd8b0a8df3 0x2f22585c3bb0b75) (w 0x34843b94bfb891a 0x402621cd3d061e 0x32c46a8ca980ce 0x216e27f885a99d7)) (q (w 0x4c00680110ec1 0x1a241a64d01920a 0xebc19483409a23 0x31ce0b98c729a83) (w 0x18da6dac3ef0825 0xe242db4db78be2 0x1e844b285990c86 0x10226dcc7a90f26)))) (q (q (q (w 0xb0a6ddc49d0652 0x1c926dec1e303ce 0x29b26dfc48b090a 0x9ec13b8a6d837e) (w 0x9ec53688209b83 0x29b6399865a9043 0x35126e1c30b1a21 0x3b42054dc58886)) (q (w 0x404405440b8942 0x3726305895a9b8f 0x2cc24f4c59313d1 0x372e322893b0936) (w 0xd026e6c56f13e9 0xf942f54dcf865a 0x30406886fe9ba3 0x196c170884a8dff))) (q (q (w 0x157c2b18483091e 0x158e51384128abf 0x1422425c281115d 0x1b6a0f8c1f103ee) (w 0x300c6e9c29d054a 0x375e4a089369bab 0x27a26ecc94912ca 0xcb459949e98a62)) (q (w 0x24442b389249667 0x371a6edc5490cba 0x371e457815702f2 0x3776306843b0c4d) (w 0x10626efc2e1163d 0x14420a4de1944e 0x25245108b329bc7 0x7340e4851e9bcb)))))) (q (q (q (q (q (w 0x379e14288ae839b 0x136a6f4c59713e9 0x70c37f4deb9b7e 0x177c5108d388dff) (w 0x14e4270898f0eae 0x37b624685930776 0x1d626f7c9490ea5 0x1b325aecb5d18ee)) (q (w 0x37ce3ed8df18d0e 0x34e26fac2c71b91 0x28f43ba89370bca 0x37de2468d8d0f8e) (w 0x37e624a8163131d 0x164c3058cc90c89 0x37ee24684da9993 0x2d442dc82e912b5))) (q (q (w 0x1ddc4a6878d0f92 0x164c2b387731442 0x157c28842e98c16 0x144619683bb02f2) (w 0x5ec3f3806f1b8d 0x35444b455f915e 0x371e1dd813d0552 0x2ade2838ab70681)) (q (w 0x371c22580cf1059 0x157c55b830f11ce 0x14bc19685111016 0xeec27f887d115e) (w 0x27d2288c911123a 0x10cc4a88c050c1a 0x16542cb823b0802 0x141c2db85bd0612)))) (q (q (q (w 0x250c4a687931932 0x120c27087590eba 0x23242a983e715c2 0xeec27f86050a5e) (w 0x110c5ae455382f2 0x14bc2a988e7061e 0x33c23f45538c0a 0x250c28383090802)) (q (w 0x2b8424184e10eb2 0x14bc1ae835507ce 0xd5648284ff0c0a 0xc3c2218c771379) (w 0x1814297835511ce 0x157c48283bb124a 0x144447b85531016 0x354c6ed8905124a))) (q (q (w 0x152448888af0cca 0x21f4301854b123a 0x1b743f343558c0a 0x55c0bc817b1016) (w 0x28844b287c286bb 0x2aa2288c4e10eae 0x105c19388590e3a 0x14442418ae111ce)) (q (w 0x164c2a489110a5e 0xd746f688f70776 0x24a43358905115e 0x152c48e860306aa) (w 0x16da1aec60510fa 0x250c3c98507067a 0x2e0c6e487c50f92 0xba442c8b7b0376))))) (q (q (q (q (w 0x164c1ae89250ace 0x247427f83551252 0x21f42a4854b1222 0xd5645786050a5e) (w 0xd762b5856913e9 0x189c288ca8d1515 0x157e5208b048aa7 0x1f1c2f287751a71)) (q (w 0xcb42c98b050abe 0x1f0e1ed83f68e3b 0xfe23f3c04f0671 0x110c5d9482d861e) (w 0x22be2468d1c90fb 0x23262858caf0a0d 0x239e248859d0c85 0x1022362c6c5034d))) (q (q (w 0x23de19683e3092e 0x138a342c6850ef9 0x24161da830d1832 0x202c1aa8de71241) (w 0x24461658c349017 0x247607480ef0d11 0x249630782a10c51 0x20f2494c60b1609)) (q (w 0x16da41ec4ff061e 0x1b42520c5bb03de 0x110427146d184ae 0xb3c16586d896bb) (w 0x2ece5a1895a8db3 0x6ec2954c198b26 0x34762c98caf84f6 0x9e2425c84b112d)))) (q (q (q (w 0x7c12e880b0dfe 0xd561aa89211096 0x149237fcbc517f1 0x164c582880b8bbe) (w 0x9ec0dd8b329097 0x375a44bca211292 0x1e8244bc897058e 0x1492490c5fd1a06)) (q (w 0xc82599c217043a 0xc3c4d94027804e 0x2f1619c84189367 0x371e1c983890b75) (w 0x10326ebc2ad12d1 0x24743448ddb866a 0x77c34c879a9bcf 0xccc60541df8ab6))) (q (q (w 0x1a040ef8725149e 0x28844a483dd0012 0x1b8c3a784568013 0x18f45ee88b083bf) (w 0x1a6645b8615187e 0x115a12dc28b04b5 0x182432144578e96 0x183c6c8474b8c7a)) (q (w 0x10ec36989f50efa 0x1df630786288e9f 0x115e369874f08ad 0x16f23a7c5b71235) (w 0xd545ca4a4f847a 0x2f76066881c972b 0x10ec4fa829f08ad 0x302e14f877c88af))))))) (q (q (q (q (q (q (w 0xca618883291a21 0x21326c8c0cd1069 0x1a7434c4ded975a 0x2e144ff4699916a) (w 0xd54508469d9096 0x182461482769423 0x61c0c887d2970b 0xe1c1c785b69bfb)) (q (w 0x155439f89229bff 0x14e04880529c03 0x190c12d838f0dc9 0x96e60a85e31586) (w 0x1cca561c35517d1 0x10ec392473386aa 0xb3436a4be9889a 0xdb431742c98592))) (q (q (w 0x380e676891a859b 0x22a2702c66d1151 0x20ea703c8b70cc2 0x20ea704c6151592) (w 0x30f44934e0b97fe 0x3c405b4e0d9236 0x19b444c40b7820a 0xd547064e0f9122)) (q (w 0x38462f685169c1b 0x7a2709c6090ca5 0xd543cf41e986aa 0x172e1aa85ca8f3f) (w 0xad215cc3550571 0xd5452942b586aa 0x28061aa8a0094a7 0x255a52ac35514a9)))) (q (q (q (w 0xd54006495786aa 0x461aa8010801b 0x1eda009c3550025 0xd5461e47b786aa) (w 0x31661aa8c58987b 0x309a30ec3550c39 0xd5451c4c2786aa 0x37061aa8dc09473)) (q (w 0x29b204fc355013d 0xd544104a6d86aa 0x42e1aa810a9043 0x1fea1aacbef1245) (w 0x343bf4bdd97ba 0x20545d6883497df 0x385e4aa8a6c9c2b 0x201444880cd104d))) (q (q (w 0x266439986569c33 0x20444ccc6610c2a 0x386e3fc88051026 0x1fea70ec0130e8d) (w 0x38864438e1f8506 0x142a711c9b71515 0x445f74e2589fe 0x160428c4e278026)) (q (w 0x147a714c547035e 0x151c0d78e2b8b02 0x38be17088209c5b 0xb844da85f10cad) (w 0x2eae3998baa9c63 0x338652a82e319c1 0x16aa171c2e303d1 0x13dc31f839d0b82))))) (q (q (q (q (w 0x38ce0d58b948b83 0x18ba71ac0410fb5 0xa0444f4e378552 0x340088e1c9c73) (w 0x9e40dd87fc9c3b 0x38f614087f89c77 0xa143fc4e3f850a 0x390e2d38a549c83)) (q (w 0x39162a3857d0a3d 0x9ea70bc6151c2d 0x8b40a94e4785ba 0x5fc0c287d09c93) (w 0x20540c587d29c97 0x338461f47d39c96 0x385c52a4ce18cbe 0x1a642c88e089c2f))) (q (q (w 0x38260e182748d33 0x6c42c6873306a2 0x30fc39b863d0356 0x97415f80c501ae) (w 0xa143f84c3f8c2a 0x7c6d08699187e 0x110c24784330906 0x1ea43c984d5088a)) (q (w 0x385234ccccd0bfa 0x123c2228699019a 0xa144544699999a 0x385a61fc699100a) (w 0x11444858737057a 0x30fc07c8e331c32 0x1a64666848310ee 0xa1440e487784ba)))) (q (q (q (w 0xa143964c3f8fe2 0x208639988209b43 0x1cb2655c7331955 0x97406b80c513ee) (w 0x1d5270bc01f1c2b 0x35c70b828513ee 0x30fc12e801f018a 0x5261fcccd08a2)) (q (w 0x97406080d113ee 0x114400f8c3f019a 0xa1445a4c3f999a 0x386670d89991c2f) (w 0x30406889f70e8d 0x266470dc01f04ba 0x1a6443b8c3f1c32 0x1a662418ccd0866))) (q (q (w 0x392243bc095014d 0x16ec11e87d70302 0x196c3c988990b22 0xb8430a87a90cbe) (w 0x221c2fe881b17fe 0x111426a8839113a 0x3334241848f0886 0xa1444349998d32)) (q (w 0x1a6470cc7f9187f 0x393607887529c93 0x32c727cca90efd 0x206c724818d017e) (w 0x22444358ccd08a2 0x1702724c6991332 0x195c16f8c1b0572 0x309a2e0c6610c2a)))))) (q (q (q (q (q (w 0x394e32b8e5185be 0x227472ac6150cc2 0x1a644cc88911c92 0x1a6666684330906) (w 0x22a24ccc2811431 0x92c0f44e498502 0xa043fd4e57848a 0x1a6472dc2831cb3)) (q (w 0x397e0bf883a9cbb 0x20ec39682e113f5 0x207405f80cb10da 0x54c116865a90db) (w 0x1114140886c9cc3 0x1a6472e848f199a 0x16ac1ac811a9cc7 0x392434c411b845a))) (q (q (w 0x60c41d4e639cc6 0x399e0c6881c9ccb 0x3c407983110d01 0x25241fc832d081a) (w 0xf743d187a1136e 0x21b42fe80f9000a 0x333420e844d0e4a 0x21b424f80f9000a)) (q (w 0x170440e486d9cba 0x120c733886d116a 0x39747318ccd0866 0x376e0798dda90db) (w 0x21b634c828110d9 0x10cc2418e551169 0x398c666886d08a2 0x1cda34cc6990502)))) (q (q (q (w 0xb5c0f4486d8362 0x13fc3ed4e5d85ba 0xa1406688128fb7 0x114441a889f116e) (w 0x1a02731c699199a 0x376c46d83111c9a 0xa0445b4ddb87ba 0x398e34c8e631c9b)) (q (w 0x204c1428699116d 0x364471c4e698d32 0x1a6473488b7088a 0x376c1fc4e6b999a) (w 0x17f41ee87a3136e 0x236c20e8725094e 0x33346c8844f1cd6 0x2952253c6991cd2))) (q (q (w 0x21b413d8d9185ba 0x25ec29589190376 0xe4c24f88531aba 0x129a6edc885071a) (w 0x398c49a8ddb16b6 0x1a6445b8e390d32 0x1a660768b60894f 0x2ed454183a70999)) (q (w 0x2d6e2338bd6899b 0x376e32f85850d55 0x330a731c1ab0e6d 0x26d471885f10992) (w 0x5ec5444cc385c2 0x31406b87549513 0x9744fb4e698fe2 0x24861ee89209cd7))))) (q (q (q (q (w 0x70c3a344a7894e 0x1de43a184089cdb 0x1416282879a9cdf 0x204a738c4451069) (w 0x6643fd4e73850a 0xbec2468dbb0622 0xdac3d0894914c2 0xf741fb843507f2)) (q (w 0x129c2fe87a3136e 0x2dfc70a881c8333 0x391a17dc887003e 0x391e52a8dbb837e) (w 0x1a243a280571641 0xc5c1a6891d1bce 0x2cc27f8a0b062a 0x2c5445581a101c2))) (q (q (w 0xf741f9886d0e6e 0x1fec253849d092e 0x6243ec8e471142 0x128441d81570306) (w 0x2e40a74057894e 0x6ac72e89fb0e5a 0x391c590c737162a 0x22a445a883b00ae)) (q (w 0x12842418199003e 0x15e44382fb094e 0xa2c0ccc5210f35 0xa2e30589650c86) (w 0xb54078825b0331 0xbe437286fd043a 0x10244b28643071e 0x102414583dd1292)))) (q (q (q (w 0x10ec4db894907f2 0x2d843d187a1089a 0x182c5af85fd199a 0x7a20ccc4a707ba) (w 0x6fc05c825b8532 0x42c4fd827b0e5a 0x1cdc58a81ab1cba 0x20ea145ce4704ba)) (q (w 0x66445a828b0d32 0x221c02b801f0ff6 0x33342288bdc80af 0x36444fd419981f2) (w 0x304068872d1642 0x61c0cc88b50533 0x15c00f88a91076 0x129c250848d0906))) (q (q (w 0x8845074057910e 0x66652a81c103aa 0x6e202bc0571241 0x7060ea81db0a8e) (w 0x1f6a17dc3111b85 0x115a290c80710aa 0x39a222bcdc90b3e 0x1a665bf82851cd6)) (q (w 0x1d4a37ece4710d9 0x14823cdc94907ba 0x20443cd84070dfa 0x1b342508a210fe6) (w 0x129c24e84970dca 0x1e8434c828505f2 0xf741fc8ccd06d6 0x15c2fe87a3136e)))))))))) (q (q (q (q (w 0x166c3224521803e 0x1bf672e827a8d33 0x19140f5830f08ad 0x544fd82c71cba) (w 0x25343058b7f102a 0x3e400287a112ca 0x26dc1ee83f906d6 0x129c66685fd0f46)) (q (w 0x1e6e52a886c88af 0x70c0ea81fd1cb9 0x6c4436806713f6 0x39723edc9170e8e) (w 0x29544fd87370356 0x2c8606880c10e52 0x2d8669c85df12b5 0x3443ed879b1641))) (q (q (w 0x6623cdcdbb0182 0x20fc0d8886d00ce 0x3043cd8851108e 0xf741fc830f01a2) (w 0x115c2fe87a3136e 0x15c06680c101a2 0x129c24e84a1091a 0x6664908521003e)) (q (w 0x22ea22bc3dd1a75 0xb1c72e86451c5a 0x32c05f877f13f6 0x148630584511036) (w 0x13dc7078d970081 0xbec01c8347075a 0x22243d58a871442 0xc2c18881991122)))) (q (q (q (w 0x17f43d08949081a 0x7323cdc3dd094e 0x9242dc86fd0aca 0xeb43eb80b10462) (w 0x22642c988671abe 0x1b4014802f1c8a 0xcb43cd80b30efe 0x22740ef811f1b4a)) (q (w 0xc3c66684330a42 0xfcc0c386eb0616 0x1ea43c987a112ca 0x21ac44480570bfa) (w 0x224424e84970906 0x129c2508839091a 0x390422b83090332 0x15e490819900ae))) (w 0x1998502 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(3,9445881522748665897167),(4,37726170785759898581276540879451865729101782368260),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,168),(17,15384890822040441913349),(19,116561924366473),(21,125355601207437),(25,981901280825409620),(29,161631296610313),(32,1612345847780139015),(34,124824173590529663033212935),(38,107606942218118060183298116),(41,7305658338148032249991),(43,4464589504578656575540),(48,99516071067732),(57,1603343596999450660),(68,4685909879624235917343),(77,549707644132965457774102315142),(78,113260906135695),(79,76473265944723369867157661),(80,14430150854),(82,12876304794493026664514),(91,129660504256460463764906003),(93,4169401057653117149206),(122,14757530380152145592326),(125,3837314627233110327321),(133,139105066647721),(138,9224371956933029240979),(140,102265387204763),(141,4868370107317572902643869789921426),(149,38386604650365533942890504),(158,37782916796576829731733536),(170,4612231011163414175761),(204,4464589504578656575553),(205,4685981957011764920358),(206,9445872508950931800237),(207,9445818456959444263057),(211,1315079681447600132),(212,1315106069726666756),(218,186923755470933),(219,954849442934079572),(222,161631296610310),(224,596741507091464576815783280772),(239,2515281263158786803703400460992540),(240,1806001728584532012),(244,12483674284),(248,13134550210374361653293),(273,1482927),(274,122057536045215),(278,16108085391),(291,72845455265533977341075596),(296,4612194978516762591264),(297,1080968925809049744),(301,75564874335436931207626906),(325,1139510222869749824),(326,544997683829129248),(327,1270082716897075218),(328,130870721258093759498174490),(331,1017918531697000595),(332,626464761939873582009638133824),(346,103915996954781),(348,139100905914525),(349,125906229502109),(354,1135011021691650204),(356,14610298723676822274079),(358,14020088496555383365692),(369,1148522920823586975),(372,108505778346419773464420417),(373,38388006895679902000398401),(379,80273342496835),(381,262470492295739758674184388614),(383,3579091735399373201437),(384,108311694327940),(385,109411205955716),(386,116008275722372),(387,124804368744580),(396,11953940565911115702276),(400,116561924366468),(401,125358017388676),(402,15053034108739421585474),(404,17614096576441723279861470218716069894),(411,14429528199),(412,13826056326),(413,14362927238),(415,9371954918371362455710),(422,15053020595190753755202),(424,112709740839044),(426,208924121587804),(427,113809252466820),(429,120406322233476),(430,2292182188181463838263381710028846),(431,1153060609002791125),(440,1116979029519417464),(448,9445872513899875115196),(456,68629144009654251201440942259461283910),(459,124825649582289029129879566),(476,123314603042287727034376258),(491,131956429430928),(492,1148557009912176828),(504,22885113960),(509,1121489226417602588),(517,12618144951404268347417),(527,186923352809557),(529,1720444885033402462),(530,126941712488478997090025498),(535,9371954918370892693659),(555,544992735355641924),(580,12986944727088862855199),(595,4649124500410815144021),(596,2555846082063747991168796903096350),(613,628941247698974383220416831630),(614,633902378470176560832933511326),(627,1135032458544029763),(631,3080313),(640,188022797295638),(642,124826092335673094391087141),(646,1044931881915850887),(647,13134824933800324931652),(648,1715926989540073554),(681,37783433354955438108090450),(686,76171182140357687318487176),(687,38387896287276902206029894),(688,1868003),(689,14899929254),(699,13429734148748914294828),(700,13429788193594314162220),(701,13429788191944442740780),(710,1080994217999302828),(711,4686036006804832878630),(721,13503584177088541343790),(725,131957436039342),(726,139654017433774),(728,76775202121113060097900676),(736,77078356066365883634942109),(741,636377351706831180215142916232),(746,77380144848956864486310063),(749,3969679664935341329451999059053977205614166060),(757,1878068121400131634),(782,1153061707239014572),(784,1157563659545428159),(790,7707625167042290613445145177653308),(792,38387896215219308503482400),(793,196825332883543),(805,1585329197751713884),(829,1751936540138848260),(830,12986944728738130296861),(831,1769950938648330244),(832,1787965337157812228),(833,4685909894469455093830),(834,1643872141999194156),(835,1823994134176776196),(836,1842008532686258180),(837,9924825742699498405954),(838,1769972931565568044),(839,15385147560759206117436),(840,1391681010508931132),(841,1616862093402579038),(842,8191210155471317229725),(843,3547445),(844,14093884496544566591535),(845,50583374045206),(846,14094924830807268589662),(848,3350797),(849,262463237744553761983627837444),(850,124826092160020613624643610),(851,1585320401456857105),(852,3350807),(853,1153061709319864540),(855,31435023104301719850500104),(856,3547417),(858,3350811),(859,3416349),(860,37782141979261094703915037),(861,3547421),(862,3547423),(863,3350817),(865,3252517),(866,1819482839713095684),(867,3350821),(869,3252519),(871,3350823),(872,126035017979635242799374362),(873,14352044320389790793794),(874,1783483730447679532),(875,14499618272979467206722),(876,14905541226988472623148),(877,1842030525603495980),(878,92919471218833),(879,92919269892241),(881,14794766178158820032578),(882,14942340130748496445506),(884,3416373),(885,1026919676791791668),(886,3910970977696532979718),(887,1134986279256858705),(888,307042983687519092713074475045),(889,3252537),(890,126035018123768025208995866),(891,3219805),(892,9150346234869540126736),(894,11544084639),(895,3925104038989091344091778979019548262719127584),(901,3547457),(902,3252549),(904,3219781),(905,3318109),(908,37783101282018770190213128),(909,3481929),(910,4686022496006152372311),(912,118208238657671),(913,80273342496875),(914,14610298737421724516418),(915,92368775725188),(916,1026900988382969956),(917,954843394345042004),(918,80273342496832),(920,38388006873161902521286687),(921,17114325164),(923,12617949348),(925,38386973855493775927328800),(927,1711437685778645084),(929,3514711),(931,1134987379439861884),(932,1143994578694602878),(933,945862663279975253389777682526),(934,1080944183911415920),(935,111230030337156604477898832),(936,963850593599782998),(937,188022327492630),(938,684627416702812184),(943,3514721),(944,1008886589873487968),(947,126034501659974905484714052),(948,3449189),(949,3481957),(952,1616849445528829960),(954,3449191),(955,3481959),(958,1711436585125773371),(959,810728206269186100),(964,657604719426961424),(969,3481969),(970,4686022487208448499743),(974,66526762426390),(975,4422080338314117699579800034803847),(978,3088753),(979,423388948346871830),(983,1134992872366907445),(984,1117012568181407864),(986,3023201),(987,1148541615004549255),(992,14130714927699797540944),(993,186931137445973),(1001,725163654659670032),(1002,120960574963845),(1006,9445872513899875238061),(1011,13826056335),(1018,1148550411231920335),(1019,12986944727638283100185),(1022,1612355193830686758),(1023,77380587633869427754893516),(1029,1612356293946572838),(1035,1612355194434920486),(1036,196823789379671),(1040,17114169513),(1046,186923755413586),(1051,4685981949312096215057),(1054,563016481458921557),(1055,711649014467035166),(1061,115465624213973144286511142),(1066,1612355193830301703),(1067,140202162692303),(1068,1612358493171130438),(1069,468429892288659492),(1070,13577366650332836798481),(1071,1878069770868924493),(1072,1612345847780663334),(1073,1761427),(1074,15385147564608570695757),(1075,500916249433740747871160036878566971506754),(1076,3579051200253008257049),(1078,125906699329705),(1079,940933566386332928226974343238),(1080,515036254945552998896938057792),(1083,53199193144132843315757192),(1084,131951059804241),(1086,563016480653582421),(1087,196820165476431),(1093,119998505593084561080893444),(1099,124835685727983674915012695),(1105,122407650373614628820762655),(1111,572025880273756247),(1117,1080962875139153972),(1119,1144039658134085701),(1121,1144039658134380649),(1123,1026937271394050132),(1124,881501563393400308432514744324),(1125,8855464092651978825812),(1126,810733703222796349),(1128,116009819324548),(1130,1116972980930379896),(1132,9445818456959444811983),(1134,1860056472676393039),(1139,1720444884831969359),(1147,188025011920983),(1154,881519697280694527872081698848),(1160,1720444884026400827),(1166,15089828501747556081668),(1168,544992735825420373),(1170,1711436585125765173),(1172,1720444885033427038),(1179,188022797295698),(1180,1556661),(1181,1720444885033271358),(1182,1540282755446382614),(1183,114860497212369227316109380),(1184,1720444882952806462),(1185,3416421),(1186,279807698323500494243930701892),(1187,1148536116574019782),(1188,3383639),(1189,508960090515759171),(1190,3416445),(1191,3121505),(1192,37783433354953239219109968),(1193,37783433354953239219109920),(1194,16040476847),(1195,1153061709319479477),(1196,30225580658762184805892100),(1197,1720444884832100414),(1198,5192923331761425261497770068058322),(1199,1153061708313116883),(1200,1026919679208005684),(1201,186923151450197),(1202,3383679),(1203,3137917),(1204,14020088513048594579485),(1205,3121521),(1206,309521886228302930912586989648),(1207,119858781192347),(1208,1148557009912430812),(1209,71334740735372763992096820),(1210,8744567407048492089396),(1211,1157562001754161216),(1212,123705729687688),(1213,1612349146718314566),(1214,3137913),(1215,14130777965448451899423),(1216,1157565308677881920),(1217,1157562001888608320),(1218,9445881522748665929948),(1219,12950091770787864870978),(1220,1153061709319733436),(1221,1544788004811014224),(1222,38387896273767753061204000),(1223,38387896287278551943217184),(1224,188571949088836),(1225,74961998030262588937085009),(1226,140204444549345),(1227,9150598458997050638366),(1228,5940558740996733272117),(1229,1855536379099480096),(1230,140202162692255),(1231,6641395367373124829214),(1232,1932097572764778528),(1233,240188780329896536974230421536),(1234,689125516221349918),(1235,1540285504695230534),(1236,1157494381789249600),(1237,2941271),(1238,17114120351),(1239,17114800369),(1240,160950945671151469605503139872),(1241,13134550210373489418276),(1242,17114218655),(1243,3416405),(1244,194069977014354),(1245,128101158518848),(1246,1873550777474744352),(1247,3579060210201847398429),(1248,1855536378965262368),(1249,29319919527919614859722784),(1250,1589840494832894014),(1251,14130642861308592652320),(1252,1927609368179343420),(1253,3449173),(1254,2793757),(1255,227806659927749087301925576716),(1256,123709488251039),(1257,1458239),(1258,3189150858733424164177580376726053472253952017),(1259,1720444885033402430),(1260,1153061709319864508),(1261,314470925601171357020625174560),(1262,1148557008301686972),(1263,3121511),(1264,7010478906672380321934),(1265,84118277095452),(1266,500954135271504611083693451522241779335200),(1267,711652310518341665),(1268,4686036006804832895024),(1269,3023207),(1270,9445872508951536042172),(1271,1143998426448035892),(1272,13171484234767120597040),(1273,1080948030725324852),(1274,262470492037476332793191841836),(1275,11946762375),(1276,115465033918152339079348286),(1277,12752068743),(1278,1556627),(1279,1720444884227964990),(1280,105015844151461),(1281,9445872508950931939516),(1282,9445872508949925167261),(1283,2793781),(1284,2924885),(1285,31435797993682746101760036),(1286,8855464059666629992472),(1287,12752117929),(1288,139105066721452),(1289,3579082728199984545824),(1290,3514709),(1291,14430027955),(1292,725165861937872960),(1293,3449209),(1294,544992736161005653),(1295,123709488152735),(1296,3383655),(1297,1607842248153153574),(1298,314470926191642827008533577776),(1299,1728678),(1300,9445872500154973159629),(1301,77380587593332631719485609),(1302,4612231011163079073852),(1303,14020097521897922011165),(1304,963817603351355421),(1305,1711489362825265212),(1306,46246319997200202142842933),(1307,9371954918370355814558),(1308,9335115471767049961629),(1309,1477288986652835910),(1310,3449175),(1311,3137879),(1312,13577312605488242360365),(1313,3449161),(1314,31435650401713008196976648),(1315,31435650392705809076453384),(1316,31435650401713008331194376),(1317,1153061709319880926),(1318,1896072623096905736),(1319,111225344855152482161532945),(1320,12147204133),(1321,76171182117838041390874820),(1322,139100905971886),(1323,1148548761762906291),(1324,1878069772278267964),(1325,1589839396126556220),(1326,37783433305410893599178784),(1327,11990861078954968186946),(1328,12618144956902162448454),(1329,2793801),(1330,1139531116677685405),(1331,11806767423241975103520),(1332,16711983273),(1333,5608413749481610649624),(1334,1148555359906676908),(1335,104463805612056),(1336,1139534965237235890),(1337,1531277205324840989),(1338,1711437685778513980),(1339,628946386445513113324024627374),(1340,9335178527112722612397),(1341,125350030385216),(1342,981897982155882520),(1343,1585329197751697440),(1344,37783433305411993916112928),(1345,1153061709319880894),(1346,14020088513050473668653),(1347,3514697),(1348,12987016787982039916561),(1349,1531279404817883218),(1350,3121493),(1351,574473397570256365456716431445),(1352,14021056788618216644668),(1353,1017928977325973682),(1354,31435650392705808942235656),(1355,12101573076292473503812),(1356,209463139803218),(1357,13134635782615975370820),(1358,851279847052804124),(1359,1711436584052219964),(1360,279807093712985204193264795680),(1361,1589827848435712068),(1362,31435650392705809076748320),(1363,34155881083315910609518624),(1364,12101573074642400837702),(1365,9482747975546707083364),(1366,1157565308677881968),(1367,1157562001888608368),(1368,9408830389920510238877),(1369,3579051200253008281629),(1370,4169401060405453291552),(1371,32644834507279763107266628),(1372,1932101420115869764),(1373,139104932995241),(1374,6641530481409864146996),(1375,9335097462319832473764),(1376,85768416796697),(1377,1153061709319880876),(1378,27808430166941764950343688),(1379,12544222866021097775172),(1380,1148555359906676895),(1381,62870636653085369849487502),(1382,1544788004810915872),(1383,38386973864499874327928857),(1384,15237506058023544078358),(1385,137454121820307),(1386,34155733495849772264980502),(1387,38387453524888936023310374),(1388,72845455238512379174199438),(1389,87421443252360),(1390,37783396443450693290024989),(1391,14020088513050473963612),(1392,14899929301),(1393,14020088513050473570349),(1394,314474552120375782775898505247),(1395,29319845718422572300247071),(1396,96718234826099057001496593),(1397,702630265642000437),(1398,15790975944126590918748),(1399,38388006967749042185682992),(1400,8302025743298712887456),(1401,37782916814591228576940092),(1402,1126024166086426771),(1403,14093884496542821785631),(1404,4612235505416387600413),(1405,1540300897387798553),(1406,1612349146718167110),(1407,7464483874264993413778714647134256),(1408,1531292598621872157),(1409,62870599741582824055120008),(1410,1720444884832100446),(1411,1531292598487629853),(1412,2150128559605231334346751075393563),(1413,13577312605488242499632),(1414,3137895),(1415,139650795937950),(1416,3121509),(1417,1607853794636169276),(1418,12617949317),(1419,123709756727494),(1420,14430027923),(1421,13135613061535890055204),(1422,2941269),(1423,9445881521098324426911),(1425,1531349223336460352),(1426,37783433377478384651042854),(1427,4612235508165166907452),(1428,4612235504316674703389),(1429,4686035991410395021341),(1430,4685981949314378022934),(1431,13356122247),(1432,38387490355314592152240172),(1433,1612345847780466735),(1434,140202833797330),(1435,4685981949312096149512),(1436,14161346694),(1437,1612380483202383970),(1438,91819959591047),(1439,4685981953163004461094),(1440,13171484235866900856880),(1441,1612356293946572870),(1442,13826056329),(1443,12581165904211053658180),(1444,85837127803408787548921885),(1445,12544812889799421239348),(1446,9445818456958974943392),(1447,544997684566949905),(1448,14020088513050473963580),(1449,9372081014208897974367),(1450,1458215),(1451,10738671749),(1452,4686036011203080978492),(1453,9335047910078071152704),(1454,12986944723789992796192),(1455,4686036011203080994878),(1456,945894393560868001294305648702),(1457,75564874335441879278280861),(1458,9445872513900143747260),(1459,1080980467325198420),(1460,38388007003775639040278559),(1461,131955757547591),(1462,386578382959305069783817540949021254983697),(1463,140202833797318),(1464,8449626707038779580580),(1465,1612349146718199846),(1466,8191210148874247463057),(1467,1144039661825753246),(1468,123709488251017),(1469,1612349146718314534),(1470,4612231011162609123357),(1472,544992736093716518),(1473,1359935),(1474,1720513058311233630),(1475,6493974569610130817105),(1476,13577375657532561621040),(1477,1157548814258872456),(1478,15975173135897138167840),(1479,14130498728526183006240),(1480,96718751334932020552007711),(1481,126035128867289459990429732),(1482,17114243244),(1483,314466089639706037113791438870),(1484,196819360079910),(1485,38388006850641155605127190),(1486,1477237858221195272),(1487,4686035992510107975709),(1488,6494006103054195196039),(1489,1720472922714226798),(1490,262468981064678267941168398340),(1491,14430126151),(1492,14093884498192089227295),(1493,1153061708514443436),(1494,17114243231),(1495,1135032458745126981),(1496,12101573076292473487368),(1497,945894393560868001294305509438),(1498,1153061709319749822),(1499,55531176370201),(1500,16846086342),(1501,1153061709117513823),(1502,15385052987366054699085),(1503,4685909893919564873760),(1504,1531277205727518788),(1505,12987079838376621506589),(1506,999917328870785158),(1507,1080994217999442092),(1508,38386973864503724162400288),(1509,77078171589914098054824056),(1510,1153060607593251003),(1511,1026918033095172228),(1512,887303695062114436),(1513,9150589481488032718968),(1514,4685981954812272066622),(1515,119860593524800),(1516,62870636594536924620849285),(1517,1144034165945630846),(1519,435807185773826451725500874887),(1520,1657386792460812368),(1521,118210788925572),(1522,4685981949314579349526),(1523,13134644792564009181252),(1524,119688268305299409180672066),(1525,208924121587772),(1526,14020097521898996146236),(1527,65894058146388948185825332),(1528,1711436584052031547),(1529,1711436584052023325),(1530,1720444884831576111),(1531,106390158035979087915786269),(1532,307042983687519092713074475052),(1533,38386973855493776128589856),(1534,1148557009375576286),(1535,1153061709319749791),(1536,1603340298196131876),(1537,123314344747336099095494722),(1538,1711436584052072507),(1539,1004420922859847710),(1540,1612345847981678639),(1541,1711436585125814331),(1542,1153061709319692447),(1543,9298163434072474353694),(1544,1603340847951945796),(1545,1117009815844880412),(1546,210015244607582),(1547,1157565308946219072),(1548,115465624213973144286314558),(1549,1148557009174143198),(1550,1148556456263385118),(1551,940942028867007175288410374204),(1552,1860053723091976242),(1553,1026940575633997924),(1554,9298118379385845235836),(1555,9445872513898734149806),(1556,1720480069539807326),(1557,14430027871),(1558,14899929267),(1559,137454256013490),(1560,14429184071),(1561,1603340298196131908),(1562,1720444884026376251),(1563,96768366002309),(1564,544996035031482406),(1565,9445881522748665594029),(1566,1148557009375445173),(1567,98964167098393),(1568,2271899778577775274351287710793772),(1569,4058752126108524257362),(1570,1148557009375109293),(1571,981902380337037398),(1572,1531274456948449348),(1573,140202431144134),(1574,12101532542244747280389),(1575,9445881505704490705103),(1576,9335183041156771053688),(1577,14056905430107817787460),(1578,14899929159),(1579,1544795152307732550),(1580,77380587633869974691815598),(1581,122060220711059),(1582,11275386932),(1583,122408425186410819356295234),(1584,119688342092277903713206338),(1585,187473511243814),(1586,1585320401456848913),(1587,1004420928095117376),(1588,1148557009912430780),(1589,111225787599528250737033264),(1590,1585388571379613728),(1591,1080987069898653895),(1592,12987070831177568526368),(1593,12987070831177568362525),(1594,122060220809287),(1595,1032479775865302696979031826500),(1596,117110136160284),(1597,454915245249708054),(1598,1711436585126035547),(1599,194069977014340),(1600,3579091739247865643040),(1601,33249297403574080259014678),(1602,9445881521099331322062),(1603,9445881522748598763726),(1604,188022327025683),(1605,9445881522748665798861),(1606,62870636662092569238446220),(1607,38387896287284599928373328),(1608,4464580493531446640672),(1609,53198639737299335484866695),(1610,140204444623017),(1611,106397573658627413702639648),(1612,13134644787616005505101),(1613,4612100396326377119773),(1614,1612345847780614223),(1615,37783101282034714921107488),(1616,1477290086164463684),(1617,14462814868921438027822),(1618,37783433305411992103944221),(1619,12986944721041146249247),(1620,92919471218823),(1621,1148515773259808937),(1622,4686022500404802945118),(1623,1612393127586103366),(1624,120960709206212),(1625,23690420328),(1626,4464580493531580956704),(1627,14020088513050138124341),(1628,12986944728738130567197),(1629,188024743510103),(1630,55531042127908),(1631,38388006967749042185666640),(1632,67102983767833649421090950),(1633,1153061708446941343),(1634,16980582625),(1635,15385147574504980783164),(1636,4686036006804832895036),(1637,17114800353),(1638,544992735691202645),(1639,25233924197),(1640,9335178533710866424028),(1641,9445872513900143747292),(1642,1482918),(1643,1728702),(1644,37782510954692559136620573),(1645,4685981953163004624958),(1646,563016479579537437),(1647,1556667),(1648,77078356138423477673042079),(1649,14430126214),(1650,8892375604549394137252),(1651,11946500231),(1652,97867273543815),(1653,74959636536266184971141240),(1654,1148557009375502556),(1655,29319919527919614859411478),(1656,2039913),(1657,14056855885013754445856),(1658,14430150751),(1659,2535581006341135292622127065735221),(1660,3579091739247999860768),(1661,38388006895683748747452445),(1662,25233924209),(1663,9445872506202488479932),(1664,1008926177124515936),(1665,227055460081746),(1666,16980582641),(1667,87421443252359),(1668,14430027942),(1669,14093884491595489222687),(1670,14966907014),(1671,34155991763780351859884040),(1672,262470492037476332790507159556),(1673,279807698175895011507852148768),(1674,36573843403010710727557149),(1675,36573843403009611350540319),(1676,1616862093402554430),(1677,14315015698960621871108),(1678,13208724510531811868742),(1679,3579060210201847668765),(1680,229253879316548),(1681,12986944724889504325663),(1682,11946811551),(1683,16040575151),(1684,27649843304),(1685,1139534415078768836),(1686,140754200436965),(1687,140204444623077),(1688,37782510954693660795961382),(1689,32644834507279763442909252),(1690,3984965149814424248402),(1691,3837377678728411791385),(1692,1612349146718290007),(1694,1612349146718314583),(1695,14430126287),(1696,12101532540046865457220),(1697,1148557008368713906),(1698,12986944728738600329247),(1699,1013432526134894726),(1700,122060220784775),(1701,136905372795105),(1702,13134550210374361849892),(1703,22079807592),(1704,16846143703),(1705,17114833145),(1706,77380144857966262831538351),(1707,1148557009039925461),(1708,9408852908469007302810),(1709,1153061706366836926),(1710,24093073512),(1711,13577312605488242237457),(1712,14899962071),(1713,16712081577),(1714,140754200436905),(1715,136905372737705),(1716,69826572320835),(1717,38387453493361538668937248),(1718,72845344589573134576918664),(1719,14430126175),(1720,13826056359),(1721,12986944727638752878621),(1722,1360019),(1723,14966907047),(1724,123709487734921),(1725,14429962407),(1726,1153045214430617760),(1727,13826056370),(1728,14430126258),(1729,1004407730935636104),(1730,1139548159443050557),(1731,12101555061892823228486),(1732,130306356584580),(1733,1720497661725851761),(1734,14093884498193632993367),(1735,1531292599292977237),(1737,1585320401322639377),(1738,9445872508950931742893),(1739,4605276765716465148867941405634022596596088836),(1740,12752216230),(1741,105181121517887267174752284),(1742,9224227824150619873437),(1743,122609976623238),(1744,657599221734514713),(1745,1044928033289609351),(1746,116560313417863),(1747,1144031963700273247),(1748,13577312602188096593959),(1749,14020088513049064382509),(1750,3969686470582679748221268326546125840978395172),(1751,1720444884026613847),(1752,2576128491667288936085707345477676),(1753,1585320401457225760),(1754,14899929235),(1755,1153060608667254963),(1756,113945944521174806136946767),(1757,11745435807),(1758,103915929854108),(1759,119687567288493311217205314),(1760,12752093353),(1762,106390084249006641368277023),(1763,13577312602189103489072),(1764,1720444885033427006),(1765,63473212974271281556346314211920805919),(1766,20771479616327491572077834781940203566),(1767,1477237858221293636),(1768,15385134050510213890067),(1769,15089914069593136472110),(1770,17614238568164229386743457245607403566),(1771,14020088513048594620445),(1772,1860056471401324606),(1773,1148557009375428781),(1774,1711436585126027349),(1775,1153061709118447775),(1776,122060220711078),(1777,118211594215559),(1778,1860043827017605158),(1780,2292187139941215097370564656316460),(1781,8032705744873831698113613118668866),(1782,1148549858522431518),(1783,227054990278678),(1784,1328598175166021636),(1785,886396503815519383892395081732),(1786,1720480069539831921),(1787,4686036005155767066711),(1788,38387896287278551003291673),(1789,12987079838376689066064),(1790,1013398437112299536),(1791,13577312604388730724423),(1792,1711506405389590620),(1793,9408979014206442307691),(1794,1157564208629153856),(1795,1157564200911634496),(1796,104465551401095),(1797,9445881522747389509662),(1798,9335052399928568316011),(1799,9482765963555997745204),(1800,1130533264413204676),(1801,1153061708313116795),(1802,99517144997952),(1803,138546787590169),(1804,98966248038452),(1805,138550613057660),(1806,1135026966690889852),(1807,83571004407861),(1808,98966248038464),(1809,1878056576125411410),(1810,1603338648727093284),(1811,981897982156111924),(1812,1085493419445690537),(1813,8892375604548789969060),(1814,1085493417432424617),(1815,140199276650655),(1816,140754602934431),(1817,140199880630437),(1818,13209192872247667769367),(1819,14020088505352482988085),(1820,1144013269855313985),(1821,1612386531254509638),(1822,810731503931105304),(1823,98966248038465),(1825,9408979020804787773621),(1827,1139514621721649311),(1828,123153423269941),(1829,725166961448943632),(1830,139646433435701),(1831,54407897602815289508003892),(1832,9445881522749269835967),(1833,9445881522749269852380),(1834,1148557008301703388),(1835,132503634845865),(1836,83571004317720),(1837,10201538613),(1838,12819202207),(1839,725165861937610782),(1840,77078245453455433774923935),(1841,103366241132713),(1842,1013398437381013534),(1843,1013398437112578076),(1844,815235104430587928),(1845,12148088967),(1846,9297920213305659523196),(1847,1616843949111656518),(1848,9371648620262064889941),(1849,1143997876692525121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720984,get4 s2720984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73633683c309ed 0x148672e869503d1 0x89440e8b231c5a 0x372416389fa8d2b) (w 0x207451a80bf0e5a 0x259414086951162 0x17f43d187a1136e 0x129c1ee860b08a2)) (q (w 0x1a560c3830900ae 0x26a3cdc66d1169 0xf0c1e78da51cba 0x894716879b09ee) (w 0x26e45588b1030e 0xfc0de82170c89 0x164c69c852b0bbe 0x26a3cdc32d081a))) (q (q (w 0x25943cd409b8906 0x17f43d089491442 0x77c08f81990136 0xf741f9830f0d2a) (w 0xc24246805704ca 0xdac36b86c90866 0xbe4253849d092e 0x32ba04dc48308ae)) (q (w 0xa0441d4199858e 0x26c25384a100ae 0x392402b409b999a 0x26e253848d0136) (w 0x396a0efc59b0b71 0x15e00f80570136 0x248204dccdf03d1 0x15f4708405780ae)))) (q (q (q (w 0x280222bccd30a8e 0x27ec6d1850d05ae 0x1a563658724894f 0xd941a0479b837a) (w 0x1f6e14288ac86cb 0x24862ac85571675 0x17f43d08a2104f2 0x30044874a3580ae)) (q (w 0x37c2590c1a10362 0x95451a4b3b8036 0x156c2fe87a30bd6 0x15e02b855907ba) (w 0x1706239818d0b81 0x28d63a989ab1731 0x26525bfccc51139 0x29a44494bdd8a92))) (q (q (w 0x337e3da85ba999b 0x34ee3e38a3d126d 0x364602c8df10075 0x1d5a6e1c16919dd) (w 0x340c3ab4de79bca 0x397415a8e629be3 0x27dc46a4e1185ba 0x97406280d71c83)) (q (w 0x11144dc4e4580ae 0x39024dcc3dd17ee 0x15c12e80d10182 0x182c1568b2897ef) (w 0xc5403c89ce9c83 0x283c12d49cf889e 0x6ac05c8e5d1422 0x391c58a873701c2))))) (q (q (q (q (w 0x24c45fb825d07e6 0x15c1ee88311c82 0xe5401b8d1084b7 0xfe4324801b020a) (w 0x1f2c07e8141028a 0x1d0c35886bd136e 0x113c21e87450e7a 0xb4407687a7127a)) (q (w 0x5ac12d884f0942 0x39144188bf7101e 0xde02b88d307ba 0x96e187805f0e31) (w 0xdcc00c83350011 0x4a4206862f020a 0x1aec4a487bd0246 0x1ce43978a150932))) (q (q (w 0x11445838ac50f4e 0x177c4e4400987ba 0x11445838009142a 0xf7414d8a551262) (w 0x9cc076805711a6 0x26d411181ab109e 0x2fdc407816b1042 0xdc4998e451062)) (q (w 0x2fea004c25d00ae 0x2a4a00cc1790886 0x35c17288d1060e 0x9e40e18e11018a) (w 0x97432089390446 0x1d247198736806f 0x88c13c81c3056a 0x97401b80c501ae)))) (q (q (q (w 0x34046628e1c806f 0xd441ab89b91c82 0x344060801506b6 0x2c34295439587ba) (w 0x20bc38cc5931b92 0x64413832d1ace 0x661ee8e410fe2 0x26dc07482fb07f1)) (q (w 0x125c24e852b0ee6 0x2cb459f859301de 0x242c6b3892d065a 0x20cc40888d71372) (w 0x17e200cc01907ba 0x6ac2b080bd1422 0x2c5439b886d01c2 0x70c1ca801914aa))) (q (q (w 0x88c13c82c70376 0x2412e83f31272 0x114434d4019806e 0xfea070c835126a) (w 0x8540f04395946a 0xa3c2ef86b30a4a 0xbd4091862b180a 0x1c2c35d8a210f7a)) (q (w 0x4e439c872f142a 0x2c3c0b58451160e 0xf744098835126a 0xe520f0c1eb058e) (w 0xf7440a87f101da 0xe561ee8b29051f 0x245c42880ed1469 0x18241ca83fb9022)))))) (q (q (q (q (q (w 0xb8453485610bf2 0x2cc06080bd03c2 0x3082059c25d07ba 0x308c64d872f0c12) (w 0x1144583851d0bf2 0xd441ab83010e8e 0x234400a830706b6 0x1ace13c81c307ba)) (q (w 0x204c0f080e901c1 0x1cbc510886081c3 0xe5414785df160e 0x38417083fb07ba) (w 0x34401281dd0a92 0x7f410480b30d66 0x9c41498a5503d2 0x9e40dd83dd0536))) (q (q (w 0x2ce12e89390446 0x20840f482970e91 0x1cdc43681ab0ac2 0x9e40e180b3162a) (w 0xdc00c89390446 0x22ca004c25d0012 0x2470a401980ae 0x18ac2ef8860806f)) (q (w 0x1cbc50a8a210f7a 0x295445a8451160e 0x7a2059c3dd0536 0x6ac2b080bd1526) (w 0x2c5439b886d0e5a 0x88c49c881d0166 0x97413c81c30376 0x1922004c009006e)))) (q (q (q (w 0x19744c440379176 0x2ea42508d3a8167 0xf745ea40bd9072 0x384662889081c3) (w 0x3861638abb1132 0x786065817f1c9d 0x152444c89e91125 0x30dc0ec82311cae)) (q (w 0x2ea2104c025005e 0x78405e428f92fe 0x38444e820901c6 0x97c13083dd07e6) (w 0x15c004889b04f2 0x2d2a05ec27b058e 0x26dc4b9889d0b12 0x270c39e84330886))) (q (q (w 0x2244247893702d2 0x226c1ee832d1996 0x26b441c889f00ae 0x2f4070c89f1042) (w 0x318c5a540bd8012 0x226c53480e39126 0x2f400481bb00ae 0x177c27e8a8e817b)) (q (w 0xfdc3978a210a52 0x224432e889d0886 0x15245ee81af0c02 0x226c1ee832d01c6) (w 0x2c7442c40e380ae 0x152419688931696 0x19ac6b386011132 0x26e47208891113a))))) (q (q (q (q (w 0x6ec07141e187ba 0x78444f882101c2 0x2f440d80571136 0x2600488870012) (w 0x2d4205ec1af157d 0xf2c3d840e192d6 0x5ec6c940e3878a 0x8262478dc283c3)) (q (w 0x73214bc4b90f61 0x16a42ec43958972 0xfee52a8635048a 0x334a31ac06517bd) (w 0x164c5a146b38cda 0x15f42a385188e8b 0x1446288862a8f4f 0x1d22430ca9b15bd))) (q (q (w 0x25946e4493d80ce 0x1c2c3cc49738f66 0x1e346af497f85ea 0x26ae4d58d3c9313) (w 0xeec4e4c567156d 0x77e5fa81de951f 0x2a4e3a98a3f12b5 0x146c28c80311b11)) (q (w 0x18d612486349537 0x373255fc16319dd 0x2d1c1fa4ac58ada 0x28542ef8aec963b) (w 0x2bb62b383f5163a 0x189a55fc48f157d 0x2c7450a85df0f7a 0x2ca62b9831507ea)))) (q (q (q (w 0x18021fdc3c307f5 0x332c4974b3f8a92 0xc3c58e4b43920e 0x117c2378e26963b) (w 0xf744c88752968f 0x68442d4b4b861e 0x1540dd81d517ab 0x1c5c3b983451732)) (q (w 0x1744187832d1a42 0x2f540ec45d187ba 0xd145cc80550376 0xcb469087170ee6) (w 0x203a5eac30f07ba 0x17445ea4bdd84fe 0x20b22e8c057122a 0x1ee44e58bdf87ba))) (q (q (w 0x159c1ee8d3497ef 0x245fb8cb70bbe 0x308602b892b0ace 0x15c49889150ba2) (w 0x2fc033874c8ba3 0x20bc0c680cb0202 0x30de49783dd1c82 0x318e1548bf716a1)) (q (w 0x34d261bcc370012 0x177c305892f0ace 0x203261bc3dd186e 0x243378c9b84fe) (w 0x1da42b380729a77 0x204c3058b510f72 0x99c28283f89b13 0x1ecc3dc89cb1b12))))))) (q (q (q (q (q (q (w 0x9fc409860b16a2 0x30dc69d82a907ba 0x99e004866f0cca 0x310a282cb550335) (w 0x30de49a83dd0b26 0x24b2621c32d10b1 0x1994133866f186e 0x19c39442678ba2)) (q (w 0x211c05f8979186f 0xca42044d3b8196 0x10ec4db8a3d07f2 0x3cc3e287c7089a) (w 0xca639884a101e2 0x231469d8af71736 0xf7472088290c16 0x34ee13f8806947b))) (q (q (w 0x199448c82a9147a 0x174413389170012 0x63405f8cea84cf 0x182c57c8a3d9062) (w 0x15c498800917ba 0x9dc1168a569b13 0xb8425d818702a6 0x4741a9832094af)) (q (w 0x7fc2fa81370a3a 0x75413c820103fa 0x79405f88d50386 0x57435c4dc3835e) (w 0x370e0658dc29b9b 0x213c0048dcd1479 0x28f602b866714ae 0xd1c1638b8d0e3d)))) (q (q (q (w 0x59411e83bf04ee 0x1bc46a87eb04c2 0x2f7238fc05500da 0x24c46c48933147a) (w 0x344251ec00900ae 0x39746e04b8d865e 0x370613f88129b13 0x99e51e8a6904cd)) (q (w 0x34e416385df1525 0x1d040dd877704f6 0x164c1ee875317ca 0x213c2478dc4947b) (w 0x1d643b98819135a 0x2e72549c30f0d1e 0x77434780550e2e 0x92c71681af0612))) (q (q (w 0x17445cec5471042 0x19e448486730552 0x99c00480571262 0x2f565ea89008ba3) (w 0x27d469c821b1731 0x15d438b87731a82 0x177c306860f0d1e 0x2ca4288830f15e6)) (q (w 0x29d25f2c3dd0886 0x110c15483dd1532 0x3e40028be49533 0xaa45ea8a991232) (w 0x99c33a854b0012 0x13fc6994bd58ba2 0x241c2b383dd061e 0x4025f2c9010cc6))))) (q (q (q (q (w 0x2dac71a4d3382fe 0x1dcc6a0834d0d9e 0x1a3c2ef860d0e2e 0x100c187851115da) (w 0xf742218b290cc6 0x35162478d448a23 0x2415485111695 0x14465f280f9000a)) (q (w 0x26b413081c30e51 0x2b9c4234e11936a 0x20a419680cb1c22 0x244c1ee83bb1a3e) (w 0x2f9422185110cc6 0x2b9e38b8aa88a23 0x1744133851117a9 0x2f5613f88048a23))) (q (q (w 0x2f96288800904ce 0x198c406856715e5 0xaa41ee8a991026 0x2bce004827f0886) (w 0x201a6f5c3b91bd5 0x14445f2827f15e6 0x24da288c5d10012 0x26461ee830f1322)) (q (w 0x24da579c48d122e 0x2cbc18149ab9356 0x242c579893497cb 0x1c5a579c51104ce) (w 0xeec1968aa91a42 0x2ab4690c3dd061e 0x245c133890b15e6 0x174453485d10a22)))) (q (q (q (w 0xdf4036855c84cf 0x98428d85190602 0x348a288cda30bea 0x20722aec48f1bce) (w 0x19c57c872d017e 0x17460c3897916ae 0x174441d84a10e39 0x19bc45888b70c16)) (q (w 0x2400c88a90cca 0x10ec4fa45d184ce 0x37d413d4af3889a 0x1d0c0dd87cb1bcf) (w 0x365a596c753165a 0x148c1a2886f00ba 0x2854510871b0f7a 0xbec1fc872f0e6a))) (q (q (w 0x127424b80e901de 0x164c38e832d165a 0x19bc45888a107ba 0x1fec33288b70c16) (w 0x174445482670032 0x25dc498401984ce 0x6613380570032 0x37aa2e8c30f15d9)) (q (w 0xc5c30686810d12 0xf745768b2915be 0x99c459486f8886 0x1a142bb4aed80ae) (w 0x110c19686828d0b 0x6413388b5116e 0x26ec28888aa8d07 0x98439681ad0ba2)))))) (q (q (q (q (q (w 0x22d417089b513f6 0x144641086631162 0x17461dd898b126d 0xf74288883b091e) (w 0x22c445a844300ae 0x1a0c00c87fb0cc6 0x1a6a288c26715da 0x99c00c88b50886)) (q (w 0x21bc4dd86049317 0x15c4c580e901de 0x1a0c33188b11142 0x1d6450a87bd15da) (w 0x110c1ee83f7136e 0x99c2888019116a 0x24dc2ef8c568033 0x164c246871d065a))) (q (q (w 0x1ddc3e5869c81d3 0x2452077c7410e86 0x7542a381a110b6 0xb5c72b81db04cf) (w 0x2fc46a89fb0386 0x2352288c84f0196 0x32c2888067017e 0x1a0e3058c628a23)) (q (w 0x1f243f587931abd 0x7542c9895b0492 0x70c1638e5d035e 0x32c05f88d513f6) (w 0x8f459b485b9256 0x154037886f8fd6 0x1a0c48a885b1317 0x20c442785111256)))) (q (q (q (w 0x24c430583dd15f2 0xca45d4451180ae 0x234c1ee85111736 0x15c00489310552) (w 0x144625d8e308653 0x23540e182670a19 0x373441880cb017e 0x15c410824b07ba)) (q (w 0xc3c3b8881884cf 0x17741e483208d07 0x1a0c48a85811c5a 0x98413c81cf065a) (w 0x154036806711aa 0x20841f9824b04ce 0x99e02b8511109e 0x9e40ea85f516e1))) (q (q (w 0x11c446a83210386 0x6340658dc3017e 0x213c1f98dcd1062 0xcb438f4471835e) (w 0x308448a847100ce 0x213c41080090552 0x2413380571256 0xca449985111262)) (q (w 0x6402b89091166 0x24ca133c057101e 0x2e7448a43299532 0x2415480571526) (w 0xc4434082c888e3 0x1a3c4d180f101e6 0x213c3ac848f0412 0x5ec11e8cc309c6))))) (q (q (q (q (w 0x208437c81e303d6 0xeec22188d307ba 0x24ac1dd8d1f1256 0x24154832908e2) (w 0x78c661420980ae 0x82413342c99042 0x15c49888b30032 0x99e16e827c8413)) (q (w 0x15c459827f0411 0xf2427d42098012 0x11c613f88b68653 0x204a341c27f1039) (w 0x64301447188e2 0x1b2c6df40198412 0x27fa38fce350413 0x2e0c4ad4771961a))) (q (q (w 0x34e429585df0376 0x164c1968a2112ca 0x6bc12481d490b7 0x25e2549c06f0dfa) (w 0x22cc33089331316 0x262e02b866d1256 0x3be19680ef0811 0x128454cc92b1266)) (q (w 0x19b4499898b109e 0x262e02b83dd0cc2 0x24dc0bd83bd1599 0xf7445989b90df2) (w 0x203c4c58909091a 0x2cc43a546f980ae 0x1d0c21984410f96 0x15f419689371386)))) (q (q (q (w 0xa6c152829d177e 0x5a404482d10cee 0xf74246864111a6 0x984675474b9212) (w 0x348a566c17f136a 0x2b34427848f1be2 0x24ac1dd8d1f1062 0x1be449989a90cbe)) (q (w 0x188c1ee898b1212 0x1be600c8057101e 0x32c05f84a711a9 0x27c2f680bc894f) (w 0x259434e409f8c7a 0x90c0f4498b9442 0x9fc4594acd8492 0x2437c805715db))) (q (q (w 0x282c2f3826c8df3 0x1b760c886dc9417 0x2ca622f846f0f61 0x213c3f582490df9) (w 0x8c417a813b02de 0xa9c50581a103aa 0xb1c27b84731062 0xd1413d83ad00aa)) (q (w 0x288438d88190682 0x1cbc39a870b0d2e 0xf7418783f90e72 0x4ee203848300ae) (w 0x6941fc8a071415 0x3c41a68689062e 0x273c24c849f01e6 0x20c43f5884f054e)))))))) (q (q (q (q (q (q (q (w 0x55c0c68191030e 0xc5e02b88d307ba 0x15c484813b1165 0x24244598b4b062e) (w 0x203c37c80190012 0x2ffc499413b80ae 0x123c4278019091a 0xc5e02b84830df2)) (q (w 0x24aa09dc9910276 0xc242198457147a 0x1cf44db83f907ee 0x15c1ee89330ea6) (w 0x309c219869a88e7 0x18544108bb503c6 0x245437c848308e6 0x11ce00c80570276))) (q (q (w 0xe5435983c918a1 0xd041858866872b 0x216c2c987150f1a 0x13dc1d683951256) (w 0x24cc48a88d30c46 0xea40a9439580ae 0xf0c51585d31cba 0x24aa1d4c5470afa)) (q (w 0x1ec439783a910b6 0x10cc22f846f07ee 0x128424b884f072a 0x24541ee8933093a) (w 0xfda1cac0570906 0x4fc2198123139a 0x213c61382a702ba 0x14445da81e31062)))) (q (q (q (w 0x120c30a88210b82 0xe5425089968933 0x15c1ee84991266 0x1be40048473080e) (w 0x242400c813b101e 0x17b43d3439580ae 0x6bc08544078d66 0x11ce2be8cd1080e)) (q (w 0x2a6224cc23d13b5 0x340c397449f8c82 0x11cc2e0c43307ee 0x15c1ee849f08e7) (w 0x16242e08636893f 0x127c49986151042 0xe5402b890907ba 0x6409d89150df2))) (q (q (w 0xe5602b88b300ae 0x151c54c4317862e 0x83c36d449f894e 0x16243ca81e90772) (w 0x18fc30486191256 0xee6469863b13da 0xa741dc843317f5 0xb445df829b054a)) (q (w 0x127c42781690112 0xf7432089b91062 0x245437c80190012 0x203c18b83950276) (w 0x17d43d3449f80ae 0x38bc16489b5035e 0x1bf616088208593 0x162423387330999))))) (q (q (q (q (w 0x185437e89d90c76 0xbfc41844cd8592 0x24cc164884f099a 0x641ee8403093e) (w 0x15c09d89150df2 0x22cc18b839509a6 0x4ee004827f00ae 0x2b6a164c0571166)) (q (w 0x357c3f182ff80de 0x243442d85930f1a 0x25dc0048bd5062f 0x211433489070c46) (w 0x19ac32e890d0942 0x336a1cac2c90032 0xf7418b884505a2 0x25dc0048bd5121a))) (q (q (w 0x197433489070c46 0xe5416480190cd6 0x27c23c8320862f 0x162406582c10a3e) (w 0x2aac41a8549035e 0x36241dd8d211a3e 0x100c6d383f31026 0x19743118aaf1306)) (q (w 0x260c004827f091a 0x6431182c9091a 0x9fc4c1409f862e 0x127e07788b0872b) (w 0x97c2868a011b45 0x70c48982790a92 0x2fc3a6899113f6 0x26e4406882f0196)))) (q (q (q (w 0x27c1ee80ee899b 0x1bf61ee80e88df3 0xf0411e8cdf1511 0x19a437c84cc8f2b) (w 0x27c18b80190592 0xb2433483dd093e 0x1d2224fc09f0032 0x2041248a931742)) (q (w 0x32c3f78d89017e 0x348c0ab817b10a6 0x2aac4a4875709c2 0x347c41a8d21126e) (w 0x260c55788130776 0x197431183dd093e 0x27c18b82c90032 0x22c204fc00904fe))) (q (q (w 0x15c4d486690dfa 0x27c00c83170c46 0xb2400cc6030592 0x16dc3da84e0813f) (w 0xc5e66289008593 0x7a24fc47916b5 0x285453940198032 0x19541d38bb4899b)) (q (w 0xbe417d46f98c2a 0xbee2f88b8485f3 0x6237ecd35121d 0x14bc2ff4019915a) (w 0x14e445847a78032 0x643d386690f6b 0x19a621387b08033 0x27d23d3c4451061)))))) (q (q (q (q (q (w 0x1d6426d459b8b36 0x28844b2884a9033 0x4a403c8b6c9097 0x260e29b889890b7) (w 0x24524cbc5371225 0x14e449549a98a6a 0x273e29b88b0939b 0x22cc4edc53b00ad)) (q (w 0x2f408540198032 0x14cc455410b8bda 0x281e2c281e893db 0x2b0a505cd9d03d1) (w 0x28ae15c82c10b4e 0x1ccc2d286690cad 0x18ec2c285831586 0x19a632f861513b2))) (q (q (w 0x209a2dfc5bf1585 0x1c5944a3d82d6 0x16142df4985930a 0x2a264b28c288b7f) (w 0x2a0a16dc2db05c5 0x2d0403942e38b56 0x162472e8a0a9527 0x11e431b4a0b8c7a)) (q (w 0xde43ff4a998b0e 0xb8e37c82e29557 0x18da37cc2930585 0x162c31f4aab9556) (w 0x26a596c2b903d2 0xbbc4d0409b9cba 0xeec5858a250f2e 0x2cde2ca8de89343)))) (q (q (q (w 0x2f425a0c2e11cc1 0x33c0db402d805a 0x1e3308006836f 0x2e924c9c5491325) (w 0x14dc5c442fd85fa 0xba629882e896b7 0x28aa05bc3e5016d 0x17142df4a2b8cbe)) (q (w 0x17160b48b968b7f 0xd72562c5551589 0x155c59b435d8aaa 0x1c7629c871c966f) (w 0xfea077c53901dd 0x14c454943fb8cda 0x27560ad89d49527 0x34f25b6cc011b59))) (q (q (w 0x60431a4b858a6a 0x2afe0768abe8c6b 0x281a505c2b91415 0xae431d863f0c32) (w 0x186405e81e8940f 0x625c4ca0b0bda 0x19ac3004b9784fe 0x15542ac86fc9737)) (q (w 0x9fc44a46fd813e 0x2e9629c809e973b 0xf7429785490df9 0x14e440646fd8c0a) (w 0x1bf637e801e97a3 0x9f25fdc4a11a15 0x12bc14b4c018be2 0x226c5cb880e852f))))) (q (q (q (q (w 0x92c4954b978dfa 0x2454036853103ba 0x9b405e88d50342 0x27ec12a85f504c2) (w 0xb8471789b50d2e 0x29cc15389330e72 0x242425388311372 0x4ec297889b07ba)) (q (w 0x7c37e891f0032 0xea43d844a7972e 0x19b422f846f052e 0x42c29c892b0d66) (w 0x129c0c38535122a 0x7c09d852f172e 0x42e37e891f0032 0x213c49984a11321))) (q (q (w 0xee214bc6fd0216 0xa7415284330e96 0x2245df8bc90536 0x128448f890902d2) (w 0x24cc14b891505a2 0x226c00c810b109e 0xf7423943a98dfa 0xa5c48a801f0942)) (q (w 0x1bf4085884f1266 0x3bc49542978752 0xf7449984a1052e 0xa5e37e810b109e) (w 0x247c00c85350275 0x33b21d4c01f0dfa 0x245414b83dd0b82 0x213c484848f0752)))) (q (q (q (w 0x4ec4e686fd0216 0x1bf448f8019003e 0x19844c289a88217 0x4ec14b810b139a) (w 0x6437e891f003e 0x3344dc88308217 0x6437e89330216 0xafc3d3873a852f)) (q (w 0x264448a886d065a 0x5e4499848d07ba 0x6437e8297101e 0x1bf448488810216) (w 0xafe37e8880852f 0x21b420383fb1651 0xea448a82bf0362 0xa5e14b86fd0216))) (q (q (w 0xea672e8b750a41 0x247c44085390275 0x1bf414b892b0032 0x19a47218ac2852f) (w 0x33821dccc450cbe 0xe044ec43fb8976 0x14e41dc892a8703 0x42c14b82bf0276)) (q (w 0x6637e891f0032 0x27d2085c113029d 0x5e43f8413b8c22 0x4c5f7414f82e6) (w 0xa5e25b84ad0f6e 0xafe11d82350db5 0x621dcc5f504ed 0x14cc403401993b6))))))) (q (q (q (q (q (q (w 0x29545e681e8880f 0x129e299899688e7 0x1382299c0670601 0x1f7435545c199be) (w 0x25bc0a546698c2a 0x54c1cd80ae8d57 0x11d43d846fd812e 0x8840f4473b88c6)) (q (w 0x1e9e13f88a88e97 0x22923dbc3b70b6d 0xa0c44347dd8502 0xd342b487b69103) (w 0x19402947b79b5e 0x2616063877e92df 0xc6c00880130601 0xa0c5764991863e))) (q (q (w 0xd1c1868b8c932f 0xd8c1a249a98692 0x2bb671f889a86c7 0x389a5baca2b1409) (w 0xb0a5c6c46308ea 0x11244fa42c3852a 0x22dc250883a972f 0x30c06987609793)) (q (w 0x94e5878252979b 0x34aa054c0910151 0x3400983050602 0x35f41af83c90022) (w 0x2fbe336846b09f6 0x9ea610c3231a55 0x19a44104c29838e 0x7040618532988b)))) (q (q (q (w 0x54a299c4010faa 0x25437e814b085e 0x1bf602f87ea885f 0x17623cfc04b0f3d) (w 0xe6c628c58503fa 0x115c30b899098af 0x365472e445799a6 0x2b0c62b8a4a98c7)) (q (w 0xa044484c578b4a 0x395c2ea81e89987 0x15f42f68619017a 0xf2427845d58a8e) (w 0x31145ed84d189a2 0x11ac5f7818706be 0x29f42568bb48c33 0x204c64586690e66))) (q (q (w 0x1866201861908d6 0x18645edc283187d 0xd7c2688bd6987f 0x387c2358bef030e) (w 0x134644386410806 0x9c40ea80550255 0x4ae0768159037e 0x39740acc9fb0e59)) (q (w 0x10c408b80dd04e3 0x18ec095883b095e 0x36c40e861707d2 0x11ac6ca8473048a) (w 0x36dc4aa85d8822f 0x45c5eb85830792 0x11cc12280d50ff6 0x45e23584d11b2a))))) (q (q (q (q (w 0x11ac3fa8e39116d 0xeac3cf833a8257 0x19640e681930452 0xd641a784b707f6) (w 0x365423985a90786 0x64c73988b68327 0x36542018473048a 0x11ac09580db01aa)) (q (w 0x18ec2f785328257 0x78c1228dbd037e 0x11ac3ea8c208327 0x17dc6138276839b) (w 0x6340c981cd0bde 0xd3c710846b17de 0x8a62ea84568327 0xb0a19dc3051a55))) (q (q (w 0xfa46ac80d5019e 0x1be2161c46b13ba 0x13c40c68d5b01aa 0x34421d5c4b71afa) (w 0x1d4c644887f07c6 0x115e2358c4487f7 0x4c437c8dbd05c5 0x4c623589dd0cd2)) (q (w 0x76a299cd9508e5 0x178407745a9849a 0x29422c40ef8e3a 0x1654199897a814b) (w 0x175660a892688b3 0x103a38ecded1131 0x24dc19685e51c6a 0xb4e16986488f3f)))) (q (q (q (w 0xf8c36486f71b35 0x28844a489370f3e 0x25944a488968def 0x1b2c4738724912f) (w 0x24dc3cf85e107c6 0x259460a8a211292 0x3086067881c91cf 0x2b6458180970b59)) (q (w 0x16b62eb818500de 0x1e8400c86230ded 0x1b3c3cf45d78bfa 0x10e445686f7869a) (w 0x13746d983af0bae 0x2524510875f09c2 0x142fe87a10f56 0x225437b443981f2))) (q (q (w 0x28844a480f9000a 0xf8c49b45d781aa 0xebc69489490bae 0x10e414084e11b66) (w 0x57c61044399966 0x27e445b45d78872 0x25bc4d682c7064e 0x30c39681c313f6)) (q (w 0x5c441d87d901a6 0x1e844b289490872 0x30842eb801f0bfa 0x5cc14089e28baf) (w 0x10e600c84390bae 0x16b22ebc28d1161 0x155c5c245ad849a 0x15542ab874e8def)))))) (q (q (q (q (q (w 0x1e7e06a88388e9f 0x2e6436b821b1945 0xc624b7c6f7170a 0x27e61a383410036) (w 0x20ec56485911709 0x288445b86151156 0x123424185fd0f42 0xea56cc439091e)) (q (w 0x165c1a389050412 0xcb45c28b9909fe 0x1437b82098776 0xa0456c46f781f2) (w 0x2ffc61e883895b3 0x2a1c37b4b038cbe 0x1e843d589431442 0x1c7444985fd0f46))) (q (q (w 0x1e7c5818bad091e 0x10e4241848f15b2 0x13fc48246f79966 0x3e400285af12de) (w 0x1c74104892e8e3b 0x250c5108a870ebe 0x17f43d187a10f56 0x1437b89271232)) (q (w 0x1214245848d01f2 0x1c346df42098872 0x1bde1a0836b13f2 0x123c41d82810f3d) (w 0xa04705470d8872 0x46a38ec65f1606 0x9dc5078ad304be 0x1c741708ac90772)))) (q (q (q (w 0x120c00f86150e1a 0x3242386c439091e 0x17f43d58a870dee 0xef42d687ee8def) (w 0x15f419686f7075a 0x3e400280190a8e 0x369c24689270a06 0xeec49745ad8806)) (q (w 0x1400c85ad0dee 0xcb4493850301f2 0x7c104870d091a 0x1c3445b42098872) (w 0x20d22d6c439091a 0x16b40b986f7819e 0x82421c848d0e1a 0x3244fd87548413))) (q (q (w 0x16b610487fa8873 0x23446a1470d8502 0x185400f856115a6 0xaf46558a548e3b) (w 0x21b438e479f84ba 0x97400f80dd0f3e 0x239c2248cb48e3b 0x10e606e84388893)) (q (w 0x36c3f880050891 0x1c343fc871d1026 0x34a2224cd290412 0x38fc2d6470d9316) (w 0xb8421c871d8412 0x123424788130fe6 0x1126104801f0892 0x5cc3f880db0e39))))) (q (q (q (q (w 0x82610485ad0892 0x82414288870506 0xffc2b08d428893 0x9743cf886d0c76) (w 0x20ea1ffc615182e 0x8243ce80ed0516 0x824142801f0892 0xb8406481588517)) (q (w 0xa1445b883b01ba 0x1124145848d091e 0x20320acc209003e 0x14ec0ac42098a6e) (w 0x2e605c80de82b3 0x252457b84a11975 0x4c427d428b92ca 0x185433080d51556))) (q (q (w 0xfa4558413188d6 0x13ee4f788128893 0x18622d6c1591151 0x564702819309a2) (w 0x16b400f87fb01aa 0x22dc6ae8c428e3b 0x129c45888ab0262 0x2e1238ec5ad0e3a)) (q (w 0x1c743fd48e79aba 0x64c2688c3e8e3b 0x8ba0c9c1591c0a 0x45c41d809905ba) (w 0x9141ff88b715f6 0x16440dd81930a66 0x16bc00f8b851732 0x16b423581591c0a)))) (q (q (q (w 0x17f43d08a211292 0x266455871d13da 0x221a08bc2651101 0x11ac4ee81170f3e) (w 0x22da08bc1591152 0x288445881171886 0x45e45585fd0f42 0x16dc6d485690f35)) (q (w 0x26425381168327 0x224204cc01f0e3a 0x564140811781aa 0xffe0ac8099100a) (w 0x129e4268c4310a5 0x4ae336812b0c31 0x18ca268c0dd0ea9 0x211c2fe87a11442))) (q (q (w 0x1e8230cc2c705a2 0x23440e646338516 0xf0c1e48013001a 0xd7c6ec848309e2) (w 0x7c3d0866d08d6 0x61c04c86190bfa 0x318c21c41cd97de 0x1e8414587f31c7a)) (q (w 0x734336846b0bfa 0xffc04c801f0256 0x736061893c8257 0x4c430cc28109f5) (w 0x4ac1ff80990032 0x2b0c2c888e68263 0x201c40986610cd2 0x4c61ff846b0262))))))))) (q (q (q (q (q (q (q (q (w 0x30c0338c430e99 0x129c0c38b570202 0x1e84510828b0c82 0x30c61b428b8bfa) (w 0x211c0c38b570202 0xa2c48980ef0942 0x2db40d187f88517 0xb2c16784390dda)) (q (w 0x10e64048005058e 0x8f417a8d8516b5 0x13cc0ab81890f9e 0x256c4ff86090906) (w 0x1fcc0c983ad0872 0x2dec5fd8daf066a 0x25943c9885908b2 0x1ea438589431442))) (q (q (w 0x17f43d687a30f42 0x13fc404846b000a 0xa2c403880d0b26 0x26400f812b0262) (w 0x3132095c53b07fe 0x32246f9413180ba 0xa140954193865a 0x8a435940998132)) (q (w 0x115c45b412b88d6 0x56470385ad0453 0xcd611d85b88517 0x34c00889910675) (w 0x19841d582c30186 0x16242c3846b13ba 0xa0414542c39aae 0x3814095433b803e)))) (q (q (q (w 0xcb468e88b08757 0xeac2fe87a11442 0xb1c0ac801f0132 0x34e21ffc5ad0676) (w 0x22c42c986450bbe 0x17f43d08a2112ca 0x56400f80990756 0xcee19d85ad07fe)) (q (w 0x2d6a095c66d0255 0x1b2411d86d70ae2 0x14ac01f81bd0dda 0x288419688dd15a2) (w 0xb2c4b285931b5e 0xa0419d41bd859e 0xcec08b88048677 0x8a208bc1590a76))) (q (q (w 0x221a0acc1591c0e 0x120c5e481870532 0x56432088b101de 0x45c095853b0676) (w 0x6f20acc01f0132 0x34e42ac85fd0f4a 0x2bfa0dec5931442 0x1e346af8dfd05da)) (q (w 0x12842418593037a 0x25945b041bd81de 0x34a4114c5931442 0xb0c27d89f3037a) (w 0xcec002801902b2 0x45c095846b0a76 0x1fca0acc01f0132 0x204c07784a11b12))))) (q (q (q (q (w 0x1fe443682bd0f3e 0x45c0958159101a 0x26400f853b0676 0x56614285ac822f) (w 0x20ea0dec28b003d 0x128406482bd04e2 0x221c07780dd10da 0xa0c0ac812b1162)) (q (w 0x7c04c8117037a 0x14ca04cc117050a 0x3bc458411783ce 0x28840c9412b891a) (w 0x1743ab81599292 0x2924270819380b2 0x5ec3e841bd865a 0x16c01141e782e6))) (q (q (w 0x8e0d2831300ea 0x89c03ac3a30b55 0x19642f78c010832 0xc3c63b42278cae) (w 0xeec3a742718a7e 0x9fc456428b9236 0xb0e6b8827a8533 0x20aa19dc2831129)) (q (w 0x110c22588e501b6 0x2f843cb875f14fe 0x14bc331891b0776 0x354c30286031246) (w 0xeae5d6884902c6 0x110c29c83bb12d9 0x197433189231236 0xffe2ab855b0aaa)))) (q (q (q (w 0x144c10385bf0b19 0x255c39b8c6907b2 0xeac44a43d98c02 0x247c66589030532) (w 0x1c8a1d5c9270fb6 0x309c2378011001a 0x2ed430a8db51ac2 0x2ed41d182df0966)) (q (w 0x2dbc2598c1b0cc2 0xeae1d588088873 0x115e30a8e5104f5 0x205c29b8e03121d) (w 0x155c22b81bb0a4a 0x5a445644578ab2 0x13ee1408894894f 0x28843af8c6d08ad))) (q (q (w 0x247c27787a10f56 0x212425384830c06 0x6ec61c4457898e 0x247c48d827b0a6e) (w 0x115c32e865f0c9e 0x342222bc5590aae 0x14dc2918921064e 0x28842ac85571236)) (q (w 0x30f427d44a78f42 0x383444a44a7894e 0x129c2fe82810a6e 0x247c49388ad08ae) (w 0x240a22bc9271aa6 0x10e649384570872 0x34422bc4fb1159 0x36d42b180510e46)))))) (q (q (q (q (q (w 0x12cc6658b6f123e 0x14b44ef835480a3 0x239419381bb0886 0x155c57084170ac6) (w 0x13ea1aac9230ab2 0x254c22188e501aa 0x22b42ad855502d2 0xd5424184c71092)) (q (w 0x129e02889031246 0x112c47280cf1055 0x5a44a944fb8886 0x155424184c71092) (w 0x180a289c4fb0ab6 0x144c57088e507fe 0x248c253891f115a 0xeac21c80511206))) (q (q (w 0xd52028c8f5124e 0x1ecc4b28c150906 0x225415488ac86ab 0x2fac22188e501aa) (w 0xd5649183551c02 0xeae44a8cb71159 0x40405f83370e45 0xac44158e6716ae)) (q (w 0xffe2ad8555196e 0x1dd44368817121d 0x6ec32287c7003e 0x97449c8279058e) (w 0x2fac14d83ff112a 0x240c49185570ab6 0x335c209435586aa 0x191424182c70873)))) (q (q (q (w 0xd543d98965182a 0x35ba1aac5570ab6 0x243a253c2770bee 0x283c0f48817017a) (w 0x1dd42fe801f0a5e 0x129c2ea87c71436 0x9ec1dc825f0376 0xd54320855704ee)) (q (w 0x155c29d8524817b 0x97422b43558ab2 0x1dd41aa81bb04f2 0x2f416386450f8e) (w 0xa2a05ec5570ab6 0x24845c143558a5e 0x115e297855b12b6 0x158c16384830c91))) (q (q (w 0x259422b44a784f6 0x246c1aa878d1442 0x331468289030c0a 0x15642978ad688af) (w 0xb1c0dd86050aae 0x346429345139af6 0x105c19386050a5e 0x155c2ad85130906)) (q (w 0x35ec16381bb0ab2 0xffc27d89028a27 0x1f144a68beb0c4e 0x9e412e8895094e) (w 0x155422b89230a26 0x247a1ffc5570ab6 0x7a05ec3ff017a 0x1f6c48f43ff8a8e))))) (q (q (q (q (w 0x2f44048457998a 0x30ca253c8f500a2 0x2c445f544fb861e 0x243c472829b09f6) (w 0x1c8c2a480dd162a 0x13ee12e89f70c0a 0x14e46da887b173a 0x1202289c7db123e)) (q (w 0xb44424818315c2 0x189c3d989650c8a 0x19bc27c84f10866 0x1554289891b0786) (w 0xd641a785570ab6 0x1f6c48f88ad1246 0x14405e8809094e 0x35c42b144a791ea))) (q (q (w 0x129e25388f5082e 0xce42978b1909f5 0x225412e89f70c0a 0x202422b801f0532) (w 0x21b4667890e89f7 0x18a414d833b003e 0x1f143e3894d1436 0x248c27d891f0846)) (q (w 0x155c2ad855508ae 0x129c24184b11012 0xcee47a8051017a 0x250c6788b2110f5) (w 0x24e416386450f8a 0x247c2ab855b0e6e 0xd5430244578fb6 0x25343c98beb1576)))) (q (q (q (w 0x2e8c14d87c50f92 0x155c2ad845710f6 0x240c3ed891f04ba 0xf6c20c43559012) (w 0xa6614c889488af 0x129e6dd85491711 0x202419d83550531 0x14647a8051017a)) (q (w 0x2f622582b11501 0xa66485866f1259 0x15da19dc37300f9 0xe244d3435586da) (w 0x33546d244fb993a 0x28bc47645138386 0x23a46b38abb11c2 0x1c043d982f5047a))) (q (q (w 0x364a293c2a702de 0x28bc22587bd0ebe 0x14b64708abb11da 0x18142978b670b75) (w 0xbd4383879311d2 0x14b4474823d0782 0x14b615388e102e6 0x104c20a84c50671)) (q (w 0x155e13b85f70a67 0x22943ef8a211311 0x2d9c471818516f6 0x152c2a48b5711d2) (w 0x984302872b0a5e 0x9ec13b89fb0376 0x1564163852c8ab3 0x6143ef88a512f2))))))) (q (q (q (q (q (q (w 0x144c030888d1046 0x238a296c10102fe 0x32542a488e9193e 0x354c476844b0c0a) (w 0xa9c0ab897911c2 0x18444688a51046 0x23bc080817f0a26 0x73c30245138a5a)) (q (w 0x19c395826104f2 0x144e289852d80da 0x5cc2acc44b193d 0x2174163897e8ae3) (w 0x6dc3ef89fb047a 0x2cda2bbc8e30dbe 0x1ddc0398b850346 0x103439e87411286))) (q (q (w 0x18a43be85e10c1a 0x1d9464c832d0ace 0x172c59f45878f66 0x16fe3308c868b5b) (w 0xd4c1ac835f07a9 0x23ea2e5c8eb06bf 0x13c42e580191ac2 0x172e22f84f50312)) (q (w 0xd641ea85c70c0d 0x185c22f863706a6 0x13d40c484f10b96 0xa1445245cb88be) (w 0x26432bc8010bab 0xa14401471d8032 0x1c746b0877d914e 0x117c27a81870b96)))) (q (q (q (w 0x75c4a1850e8b97 0x17f400f87a3037e 0x18dc2b285cd0b8e 0xa044478d9508e6) (w 0x229c4798541061e 0x6441ea86b31ac2 0x13c430b835306b2 0x11ce00c845f09ea)) (q (w 0x11cc6b080190ef9 0x358430188fa88e7 0x3162239c4730032 0xa0444681170446) (w 0x6441af83d5114a 0x13d430b835306b2 0x45e239845f09e2 0x229a1afc35f0cad))) (q (q (w 0x4621eac8a50132 0xfa44478431056e 0xade22f86170132 0xadc287c2851001) (w 0x45c1ea86170c76 0x358422f84f50b96 0xa0c40042b788e6 0x1f5405c84308b9b)) (q (w 0xadc13285cd07d2 0x185c08b835f031e 0x11cc22f84f509e2 0x10c414a81188173) (w 0x45e22f861707d2 0x171c555854910e5 0x23ac31b84f10bfe 0x185c05c863b022e))))) (q (q (q (q (w 0x11cc2e5845f09ea 0x1bac02688928173 0xa560078bc4822f 0xade4468019111d) (w 0x30421afc9431821 0x6401943e9861e 0x4419c4431988e 0x12ac05c445f8732)) (q (w 0x171e0ea801e88e7 0x11222e5cbb90c6d 0x14e46e7444988ca 0xaac14f8db08b9b) (w 0x175e2eb88a88557 0x330c140828d1131 0x110c50946178bae 0x242449888eb1326))) (q (q (w 0x15341c183090c2e 0x4cc06583030022 0xf5c30189d9019e 0x12cc32784bd032e) (w 0x51c1d0848305ca 0x404684856302ae 0x2b340e9826104ba 0x8040ff81fd1cae)) (q (w 0x97c13d822103d2 0x97c5008da304f2 0x4ce686827b04f2 0x18fc31e86150ced) (w 0x2644234840083a7 0xc0c182841083ff 0xe0e02b88a68443 0x1e0c2bd43d587aa)))) (q (q (q (w 0x19bc30143d78db6 0x9e40e188728af7 0x3ba30bc25d00c2 0xa9c044463f891a) (w 0x210428988728caf 0x229415480888e3b 0x23b455d88728efb 0x1e6e1de8a488f2f)) (q (w 0x144c477877d1081 0x15ec4708873192a 0x144e30b888d0f2e 0x238c2bb85711045) (w 0x223415486050a92 0x55c28988e90c2e 0x1f7a2b8c52d0202 0x2894411823d0316))) (q (q (w 0x2d9c24a82d10cae 0x354c30288ef0a5e 0x185c446857111da 0x14b4080851311d2) (w 0x25942934571914a 0x182c5b382d10c8a 0x144e2898617111a 0x1f7c2898ccb11dd)) (q (w 0x6340c888ed1046 0x15c447088a5198a 0x2b12289c52d0202 0x21ca293c60f0c1a) (w 0x2b52289c71d0a26 0x2cdc2db452d865a 0x14d427f85868ae3 0x161e13f88008aef)))))) (q (q (q (q (q (w 0xa6c39b46178a26 0x16440dd81cb164a 0x2c7c32c82750c12 0x1c7612e82e10976) (w 0x7ac45180210d89 0x187464c85090a0e 0x320c56884830eca 0x86196853509fe)) (q (w 0x326402e805907f5 0x2524510876901fa 0x1efc3d987b90d62 0x182439b829b16a2) (w 0x13fc30e86530356 0x31ea30ec25d0a6a 0x164430e848316aa 0x1c7442081610042))) (q (q (w 0xf642a788ed0ace 0x185c446825d0c02 0x200447188e51172 0x22942d786650a26) (w 0x153e6b288728043 0x25245688bbb081d 0x185e30b88a48c3b 0x1994010854f11d1)) (q (w 0x3b428888408043 0x199428988010042 0x178414d8cc68043 0x2e6451a87370ee6) (w 0x9d430281bb0396 0x247413f888d04ba 0x1214420834d05c2 0xc4c186848f0916)))) (q (q (q (w 0xeec55b8873037a 0x23b447481790ace 0x22e432e8663114a 0x13fc289880111ca) (w 0x2384301832d0a6a 0x21ca010c8e30042 0x23bc31f88e91ac6 0x185c446454f8042)) (q (w 0x29542c788ec8c2f 0x1cdc14d81bb037e 0x9746c482790356 0x1ac625080ee8cc7) (w 0x359c47486631082 0x238c439854f11c2 0x2292010c02111de 0x8430b454f84fe))) (q (q (w 0xd3c1ba8a768043 0x130c25e8e268c2f 0x223c04c82b68cc7 0x1b1632e82e2856f) (w 0xd9238ec60d166d 0x261c252436586d6 0x12962598c1a86d7 0x1df6305860d12dd)) (q (w 0x1e5e1f38d9f15c1 0x32743cfc32b0681 0x185432f8b648f4b 0xe361c689f48fa3) (w 0x105c66083a50299 0x205e15880148fb7 0x379a424c3990671 0x28b41fb487392ca))))) (q (q (q (q (w 0x110c138881890f7 0x31fc26d48198776 0x228e3c988669103 0x2376185856d127d) (w 0x2b82473c43718f9 0x3842dc49058966 0x159c29885930c16 0x248621d862a81c3)) (q (w 0x237219ec33d0a0d 0xc0c20a493d889a 0x9742fc493f860a 0x25be22184da92a7) (w 0x2f5a4bfc46d0801 0x9fc39649878502 0x112c63c498b8eaa 0x2e4c528862e9327))) (q (q (w 0xfea4d3c94d0ace 0x294a1fdc9491442 0x16b461149d98a92 0x291c3ac8055134e) (w 0x2f5a2d6c3bb14fe 0x1d1c4c985ad02f2 0xc1c31f87491a86 0x1cac06a8755065a)) (q (w 0x14e413287230012 0xd5c49f8c47060a 0x16b612e835b06a2 0x9d439481bb0b1d) (w 0x1d2463c8549055a 0x332c302872d0c42 0x340466286030e8e 0x1cac12e85f90b5a)))) (q (q (q (w 0xc1439183070012 0xd441ab893f188e 0x1c9c29c826506b6 0x311c391809e8b5b) (w 0xd6c1a88357127e 0x27222fcc7270a72 0x9c4573462189fe 0x7ec5b842718776)) (q (w 0x1cc134862883f7 0x1dcc4a1894d0bd6 0x13fc2b3860b1886 0x17ae6f7857684d3) (w 0x196c5cc84831cdd 0x36ec2f881bb0b56 0x20fc17089b5135a 0x11fa4c9c32d01da))) (q (q (w 0x29f46658401036e 0xc1417b85eb1326 0xd6c1ab893f188e 0x1cac31189d90e52) (w 0xc1c18083510bf2 0x1dfc39682a90b5e 0x9a43a445eb8b5a 0x188c4ec87290bd6)) (q (w 0x311c18083070b5e 0xd6c1a88357127e 0x1742134c5ad0efe 0x2cfc24187ff0866) (w 0x1d2430a865d190a 0x16bc6628d0101d2 0xd5c49f8c470a72 0x9a43a3835b06a2)))))))) (q (q (q (q (q (q (w 0x9a66958d0081d3 0x10142bb897f102d 0x37dc0778a211a02 0xc0417b85931886) (w 0xd5c49f8c47060a 0x16b43bf835b06a2 0x15de29f85f90e56 0x290c4d4805907f5)) (q (w 0x1ee42ca84050eaa 0x25b44a880cf0f66 0x1004219847f0c4e 0xc1418082f70e46) (w 0xf942f085f90e56 0x2adc189830d07c6 0x311c1968d010776 0xd6c1a88357127e))) (q (q (w 0x179429f87470ace 0x1ca42bb87491996 0x1d1c2d7830713b2 0x3a61a8830101d2) (w 0x3a431f8d530e91 0xd441ab893f188e 0xd6c074826906b6 0xc141a883570602)) (q (w 0x3a639385f90e56 0x27d2134c5931a71 0x10fc15182b303be 0x368446a42f788a6) (w 0x261a1fdc75501d2 0x10161ad835106ae 0x1dfa2bbc0e911aa 0x15c395857701aa)))) (q (q (q (w 0x3a446a83fb0a86 0xd441ab893f188e 0x178420640e986b6 0x103653185cc87f7) (w 0x7522a1c3dd07ea 0x198405c41d58386 0x17842ef8b1c8aef 0x36e417b8b508b5b)) (q (w 0x25342b3860b0e7e 0x1e4c3d089650f46 0x16b431342f78f52 0x3044fb87508bd7) (w 0x3443a845f984ba 0xa1440187238182 0x9744fb8281111e 0x1c9e00f8281111e))) (q (q (w 0x17e644780d10bf1 0x1cae033806d0ea1 0x9b42f185e9164d 0x26cc1fa45e98d22) (w 0x9e2348c9b71286 0x9be13786050396 0x56602e805902b1 0x9be499826f113d)) (q (w 0x1ffe1da844709c5 0x29a137c26f1109 0x35821cfc0b1073e 0x7340804817897e) (w 0x254633a8602839b 0x72c13d80d30b61 0x221413286050a92 0xb1c4d845b19266))))) (q (q (q (q (w 0xa9c13c827b04aa 0x55c3f788b7047a 0x1d240e688351a0e 0x24bc06180d3019e) (w 0x684302854b0396 0x72e44289330b62 0x11c20e6c5e316a1 0x72e477826f0396)) (q (w 0x9be1d183a7082d 0x18ba194c4690651 0x22da1d3c2b30ade 0x72a2d8c1cb050a) (w 0x72e45b85b10c32 0x112c2d8c15f09b9 0x18662558d608bc7 0x22161e1866f09e1))) (q (q (w 0x9b24b6c4bf1321 0x1dac34b87bb039a 0x7362b380730ede 0x132c217821f00a5) (w 0x332c48540538122 0x331449a421f9aa6 0x220a217c21f121a 0x1dd462189170a92)) (q (w 0x181414c89ff0f8e 0x10bc25082d10c06 0xcdc5c54299998a 0x19c441442f95c2) (w 0x34c06187470202 0xa6442844cb998a 0x10bc47e84cb030e 0x1d1c269860312ee)))) (q (q (q (w 0xa6666280d30186 0x10be1a7835908fd 0x183421281210c55 0x36fc39284dd07c6) (w 0x215420741218896 0xab4443432f865e 0x18bc0fc807c884b 0x1a840868425024a)) (q (w 0x123c26c834d0d6a 0x554340832f090a 0x28844a487ad0d76 0x4842258bf30f42) (w 0x25343d5875f075e 0x22742fe8a1b0f46 0x222444a8403056e 0x1ad40868126824b))) (q (q (w 0x3504285834d003a 0x122c3be410d8626 0x112c2d7888909b6 0x22240868124865f) (w 0x2d4093410d912a 0xcec09484d91116 0x35cc08640b58006 0x4841a686a1016a)) (q (w 0x159c44c832f075e 0x177c30685730aea 0x1d7c5f9862b0c5e 0x25344a48a21150e) (w 0x1eac50d86bb1286 0x17f43d687a30f42 0x2254444896102aa 0x389a05ac44b1126)))))) (q (q (q (q (q (w 0x436213839b06ee 0xfcc090c44b13c5 0x49e6b3886a824b 0x21aa0aac00910d5) (w 0xf14713432f8a92 0xcbc302439b8796 0xf1601781dc865f 0x22621e5c06d0462)) (q (w 0x6845494425824e 0x21ac03683cb03b2 0x14c41748b7b0376 0x19bc44c88bb0ace) (w 0x224c4ca889f0c0e 0x22721e5c887065e 0x2c21e5c3cb1736 0x1da41f444278052))) (q (q (w 0x1b400f44cb8f72 0x154e2d6855289b3 0x310c1938417111d 0x224c44382e910b2) (w 0x332c44f8b7f065e 0x1f5c0c884268b5b 0x2bbc1d683bf0462 0x182c2d68483191e)) (q (w 0x21ac0368ccb113e 0x14bc19788930ace 0x1b62128b7f0796 0x22321e5cccb113d) (w 0x109e297889502aa 0x1dfc2d6c3391631 0x13ac3014607866e 0x12c403686070202)))) (q (q (q (w 0x1e4c42e87d68c0f 0x20e43dd877f1a0e 0x22643988a750186 0x180c443866f119a) (w 0x181c4478605084e 0xcbc44983cb00da 0xcdc4b1888e884f 0x40405f89e30efe)) (q (w 0x226456f87b91396 0x109c08f818d024e 0x182c197889300da 0x19c43543378796) (w 0x63408080bf0efe 0x2e0c49d442780da 0x1ecc3bf8965167a 0x13ac4668b510186))) (q (q (w 0x11444468603110e 0x120c03684271036 0xcbc44983370c16 0x1b65bf84250796) (w 0xc9c19bc2e910b1 0x22ec69e4425882e 0x109444782e90a62 0x227c443866b113a)) (q (w 0x180c33788990cca 0x1b6197889300da 0x7a212cd531139 0x285c13e44278a96) (w 0x149429181bb064e 0x2aec31f88988c0f 0x2274212889f003e 0x1dd45d388588d43))))) (w 0x224c67a89ff0f8e 0x227c1f386050a92 0x223c55d8899084a 0x35ac89d0d42)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(3,1148557009375469775),(4,6235476935654773530676),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16979255381),(15,168),(16,1121521665768611924),(17,15385039450175134900229),(19,116561924366473),(21,125355601207437),(22,108313439338637),(25,981901280825409620),(27,115461271021070224993009716),(29,161631296610313),(32,1612345847780139015),(34,124824173590529663033212935),(38,107606942218118060183298116),(40,876630),(41,42207532655818064186526380050441371783),(43,66527433515093),(48,99516071067732),(54,1121520014354227252),(57,1603343596999450660),(58,131957435981998),(68,4685909879624235917343),(76,139102516093015),(77,11678351519),(78,113260906135695),(79,761166618121920597),(80,14430150854),(82,2515281262251981731506388558430236),(84,62870046294216368882516103),(89,1148557009912299708),(90,4624835085830120005478933036695581),(91,15827698255900247826451),(92,1153060607929073883),(93,4169401057653117149206),(94,37783433305411991298637853),(112,4686036006804832878640),(113,9150598490336890331256),(116,80273342496881),(119,69826572435543),(122,14757530380152145592326),(125,3837314627233110327321),(133,8191340761509778415773),(134,1004424226965717044),(138,9224371956933029240979),(139,881516075078384004133116616756),(140,102265387204763),(141,4868370107317572902643869789921426),(144,5645266689841099866164),(146,7859002094869243732020),(147,1121528813467369524),(149,1080933736067555392),(152,12101532542244747419653),(153,67405547439780915565609113),(157,2576170584952838601561957374214188),(158,37782916796576829731733536),(167,702645111263600673),(170,6641305305276383666228),(172,124825428239378390542655497),(201,106691540945158952922062857),(204,1612349146718060607),(205,4685981957011764920358),(206,9445872508950931800237),(207,9445818456959444263057),(211,1315079681447600132),(212,1315106069726666756),(218,186923755470933),(219,86321931534420),(222,2109613264347393164022161720213529),(224,596741507091464576815783280772),(229,139649050722388),(230,4612194980714644938788),(233,76473708756679523212951740),(234,792726454156722311),(239,945897415875457571913424764975),(240,1585320401322909713),(243,702640713217089569),(244,12483674284),(248,13134550210374361653293),(253,1031448572636569773),(255,69219305189672520399831245),(260,1080947481573662744),(271,140204443664480),(272,999917324575228036),(273,1482927),(274,122057536045215),(275,9445881515600565166270),(276,15237582624166152691774),(278,16108085391),(291,72845455265533977341075596),(296,4612194978516762591264),(297,9372026958370261155984),(301,37783101282028116039114769),(307,97868280283295),(308,13208440776058102104151),(311,16040779983),(312,4612194980717128228934),(325,1657456611449176161),(326,544997683829129248),(327,38388006850641155940950047),(328,130870721258093759498174490),(330,999917328870785171),(331,9408852910117267865652),(332,1121520016568819836),(341,21104029996757999467943174895263260718),(346,103915996954781),(347,1139528365549494324),(348,139100905914525),(349,125906229502109),(351,15089945617330784911409),(353,13826056382),(354,1135011021691650204),(356,279807698323500492044639010848),(358,14020088496555383365692),(361,14093884489946221633567),(365,140200551743647),(369,9445881522748598501550),(372,13245334270803194978369),(373,38388006895679902000398401),(379,7646782895129759540974500065067037),(380,32039855016569794759639046),(381,210023566270558),(382,32039670540121858879045636),(383,92919404109969),(384,108311694327940),(385,109411205955716),(386,116008275722372),(387,124804368744580),(395,1139547610224033888),(396,11953940565911115702276),(400,116561924366468),(401,125358017388676),(402,15053034108739421585474),(404,9445818456958840709280),(407,136904567062580),(410,111225344864161882050142253),(411,4686036006804832960577),(412,13826056326),(413,9887945740058032709636),(414,107598382910851810973065287),(415,9371954918371362455710),(422,15053020595190753755202),(424,112709740839044),(426,13429734148748914237484),(427,113809252466820),(429,120406322233476),(430,279807395833728110513388732462),(431,1878060425221546052),(433,12101532531250101272584),(434,1477237858623922246),(437,2150173131189928875084353894891550),(440,1116979029519417464),(448,9445881522749269713084),(449,963836847690784832),(454,2150170653798176453410861072367660),(456,68629144009654251201440942259461283910),(458,9482747919471479267353),(459,124825649582289029129879566),(461,8302016732799110881332),(463,7637744768020833730696),(467,14020088508101261893661),(468,8191129075834550460561),(469,14020336212679850819691),(476,1859774),(482,1044931881915711621),(485,1121520014354006068),(490,1139528361589932096),(491,307042076882518952194490089516),(492,1153061709319970997),(500,1603340847951945813),(504,22885113960),(509,1540298698364862486),(511,16175145189),(514,657599221734514741),(515,1026904286045216792),(517,12618144951404268347417),(518,1535789601179435076),(527,186923352809557),(529,1720444885033402462),(530,1148554806257745972),(531,16712081641),(535,1135030266232430748),(536,9335034403677772824780),(540,14899929278),(548,1148538315798208669),(555,122060220710995),(556,13208377720715315175503),(559,119860794851527),(568,139648178307125),(569,1153060607929049303),(580,12986944727088862855199),(588,314470925601171357020625043473),(591,1139532215585316928),(594,1148557009174143191),(595,76473745600619274946470045),(596,2555846082063747991168796903096350),(613,1715930838636208213),(614,1932097572160815133),(616,7859128210505505751064),(620,10268778629),(627,1135032458544029763),(631,3080313),(637,108211478896877923908313158),(640,188022797295638),(642,6567612909522462163006),(646,1044931881915850887),(647,954846692007116865),(648,140754602959007),(649,136903425990740),(656,8191138089630942093469),(659,37783470270965980770877486),(662,4169401061505098842134),(665,118211594150022),(673,4169378539658537467972),(679,116553870123033),(681,37782916828106975731163218),(683,118210251972742),(684,37783101282034712773394461),(686,31435650370187810604105759),(687,38387896287276902206029894),(688,1868003),(689,14899929254),(696,61146779985817826670059413572824809516),(699,1148557008301703387),(700,13429788193594314162220),(701,16712081633),(707,954846689523933237),(710,1080994217999302828),(711,4686036006804832878630),(717,21103786620225480697445307646606786604),(721,13503584177088541343790),(724,8892375571561427640456),(725,131957436039342),(726,118211325616262),(728,12986944728738600050717),(735,9408979020254092705998),(736,279807698175895012607363776544),(738,38386973832971928358608918),(739,96768164659336),(741,9445872506202152952006),(742,1477242806023618628),(744,4169401061505434837074),(746,116556353404953),(747,8855446028223878004768),(749,3969679664935341329451999059053977205614166060),(753,12987070831177568083997),(756,4612100396326377136164),(757,114852565035854140124397653),(764,963863239258193972),(771,13208837135156911079522),(779,628946386445513111674153205934),(780,15101288663),(782,1022615853111144878013015441430),(784,37783101295547712021250116),(790,7707625167042290613445145177653308),(792,38387896215219308503482400),(793,1697926884346044447),(794,6383334645262242160775),(799,69826572460119),(805,1585329197751713884),(811,4685909879623765975069),(817,9408843898519966613556),(820,1153061709319733421),(829,1751936540138848260),(830,12986944728738130296861),(831,1769950938648330244),(832,1787965337157812228),(833,85765463965721),(834,277331515939669825596911108140),(835,1823994134176776196),(836,1842008532686258180),(837,9924825742699498405954),(838,1769972931565568044),(839,15385147560759206117436),(840,126034354072506568653963300),(841,1616862093402579038),(842,10884056434532395089986),(843,3547445),(844,14093884496544566591535),(845,50583374045206),(846,14094924830807268589662),(848,9187289264816514588724),(849,262463237744553761983627837444),(850,124826092160020613624643610),(851,1585320401456857105),(852,3350807),(853,65893467737977604552229006),(855,31435023104301719850500104),(856,69826572378143),(857,9335178533710396661980),(858,616558521505602898952012152884),(859,3416349),(860,37782141979261094703915037),(861,3547421),(862,3547423),(863,3350817),(865,3252517),(866,9408979025202901401774),(867,3350821),(869,3252519),(871,3350823),(872,126035017979635242799374362),(873,14352044320389790793794),(874,1783483730447679532),(875,14499618272979467206722),(876,14905541226988472623148),(877,1842030525603495980),(878,123706400776337),(879,92919269892241),(881,14794766178158820032578),(882,14942340130748496445506),(884,3416373),(885,1026919676791791668),(886,3910970977696532979718),(887,1134986279256858705),(888,307042983687519092713074475045),(889,3252537),(890,126035018123768025208995866),(891,1144031413609152540),(892,860291444757594268),(894,1116971880478351369),(895,3925104038989091344091778979019548262719127584),(901,3547457),(902,572023680713687134),(904,3219781),(905,3318109),(908,38388006967746840880463910),(909,3481929),(910,309522188459762320574771576876),(911,487301963811341294162298470793951178145815),(912,118208238657671),(913,963869836328353878),(914,14610298737421724516418),(915,117655865049153),(916,1026900988382969956),(917,7895967656007152246870),(918,80273342496832),(920,38388006873161902521286687),(921,17114325164),(923,12617949348),(925,9335169515514951745656),(927,1711437685778645084),(929,3514711),(930,13208440781556264271942),(931,1134987379439861884),(932,1143994578694602878),(933,105015844151468),(934,1080944183911415920),(935,1657456611449176144),(936,963850593599782998),(937,188022327492630),(938,684627416702812184),(943,3514721),(944,1008886589873487968),(947,126034501659974905484714052),(948,3449189),(949,3481957),(952,1616862092798443582),(954,3449191),(955,3481959),(959,810728206269186100),(964,657604719426961424),(969,3481969),(970,34156213156237184156049425),(971,14430150790),(973,31435650401707508222795784),(974,66526762426390),(975,1477237857751523396),(978,13209345994634998440004),(979,123151745196057),(983,1134992872366907445),(984,1117012568181407864),(986,16106987584),(987,4549872033103966266778950729452905511210565698),(992,14130714927699797540944),(993,186931137445973),(1000,1148557009375502524),(1001,725163654659670032),(1002,120960574963845),(1005,67103315809226976193020038),(1006,116556353404981),(1011,13826056335),(1018,1148550411231920335),(1019,12986944727638283100185),(1022,1612355193830686758),(1023,1585335794821341216),(1029,1612356293946572838),(1035,14698602655),(1036,4612194980717128302677),(1040,17114169513),(1046,186923755413586),(1051,4685981949312096215057),(1054,563016481458921557),(1055,711649014467035166),(1060,14027382918),(1061,15237582624166152749094),(1067,140202162692303),(1068,1612358493171130438),(1069,386578382959305066761281567925472439017489),(1070,13577366650332836798481),(1071,1878069770868924493),(1072,7708197100478707265419444872773700),(1073,1761427),(1074,15385147564608570695757),(1075,500916249433740747871160036878566971506754),(1076,3579051200253008257049),(1078,125906699329705),(1079,614061785501068231806011580424),(1080,515036254945552998896938057792),(1081,1860077914092970097),(1083,53199193144132843315757192),(1084,131951059804241),(1085,102763306898254642929115196),(1086,563016480653582421),(1087,196820165476431),(1088,3579091739247865626692),(1090,9187564039927511089359),(1099,1860056472072470615),(1105,578500629091714717540809447373010123718722),(1111,572025880273756247),(1117,1080962875139153972),(1119,1144039658134085701),(1121,1144039658134380649),(1123,1026937271394050132),(1124,881501563393400308432514744324),(1125,8855464092651978825812),(1126,810733703222796349),(1128,116009819324548),(1130,1116972980930379896),(1132,9445818456959444811983),(1134,114860497212371976095178829),(1139,1711436585126076507),(1147,188025011920983),(1154,140202833797333),(1160,1720444884026400827),(1166,15089828501747556081668),(1168,14020088513048997437500),(1170,1711436585125765173),(1172,1720444885033427038),(1179,188022797295698),(1180,1556661),(1181,1720444885033271358),(1182,14021056788619625930829),(1183,118207298977924),(1184,1720444882952806462),(1185,3416421),(1186,279807698323500494243930701892),(1187,1148536116574019782),(1188,3383639),(1189,508960090515759171),(1190,3416445),(1191,3121505),(1192,1144052860529279200),(1193,137454121795765),(1194,16040476847),(1195,1153061709319479477),(1196,30225580658762184805892100),(1197,1720444884832100414),(1198,5192923331761425261497770068058322),(1199,1153061708313116883),(1201,186923151450197),(1202,3383679),(1203,3137917),(1204,14020088513048594579485),(1205,3121521),(1206,69219231389185426411004063),(1207,12987070831177568526416),(1208,1148557009912430812),(1209,1715941285406056510),(1210,8744567407048492089396),(1211,1157562001754161216),(1212,123705729687688),(1213,1612349146718314566),(1214,3137913),(1216,1157565308677881920),(1217,1080962874736451636),(1218,7859123709653852127284),(1220,15200626083974682779665),(1221,684627416702812213),(1222,38387896273767753061204000),(1223,38387896287278551943217184),(1224,1031444175731146949),(1226,140204444549345),(1227,16643432473),(1228,5940558740996733272117),(1229,1855536379099480096),(1230,140202162692255),(1231,6641395367373124829214),(1232,314470926191642827008533602352),(1233,240188780329896536974230421536),(1234,689125516221349918),(1237,4058752126108994035794),(1238,17114120351),(1239,17114800369),(1242,17114218655),(1243,3416405),(1244,4685909891720541642781),(1245,128101158518848),(1246,1873550777474744352),(1247,3579060210201847398429),(1248,1855536378965262368),(1249,29319919527919614859722784),(1250,1589840494832894014),(1251,14130642861308592652320),(1253,3449173),(1254,136355548954729),(1255,131949516365888),(1256,123709488251039),(1257,1458239),(1258,389300641935232441916208542080267184160785),(1259,1720444885033402430),(1261,8120885333),(1264,7010478906672380321934),(1265,84118277095452),(1266,500954135271504611083693451522241779335200),(1267,711652310518341665),(1268,4686036006804832895024),(1269,3023207),(1270,125352446599232),(1272,13171484234767120597040),(1274,262470492037476332793191841836),(1275,11946762375),(1276,812186592599971418776158175302),(1277,12752068743),(1278,1556627),(1279,1720444884227964990),(1280,105015844151461),(1281,9445872508950931939516),(1282,9445872508949925167261),(1283,9445872508950931685533),(1284,2924885),(1285,76473782494107422701117597),(1286,8855464059666629992472),(1287,12752117929),(1288,139105066721452),(1289,3579082728199984545824),(1290,3514709),(1292,725165861937872960),(1293,3449209),(1294,544992736161005653),(1295,123709488152735),(1296,3383655),(1297,1607842248153153574),(1298,314470926191642827008533577776),(1299,1728678),(1300,9445872500154973159629),(1301,1148557009375174813),(1302,4612231011163079073852),(1303,14020097521897922011165),(1304,963817603351355421),(1305,1711489362825265212),(1307,9371954918370355814558),(1308,9335115471767049961629),(1309,1477288986652835910),(1310,8264843959344669401113),(1311,3137879),(1312,13577312605488242360365),(1313,3449161),(1314,31435650401713008196976648),(1315,31435650392705809076453384),(1316,31435650401713008331194376),(1317,1153061709319880926),(1318,1896072623096905736),(1319,111225344855152482161532945),(1322,139100905971886),(1323,1148549861475606681),(1324,1878069772278267964),(1325,1589839396126556220),(1326,37783433305410893599178784),(1327,11990861078954968186946),(1328,12618144956902162448454),(1330,1139531116677685405),(1331,11806767423241975103520),(1332,16711983273),(1333,5608413749481610649624),(1334,1148555359906676908),(1335,104463805612056),(1336,1139534965237235890),(1337,1531277205324840989),(1338,1711437685778513980),(1340,9335178527112722612397),(1341,125350030385216),(1343,1585329197751697440),(1345,1153061709319880894),(1346,14020088513050473668653),(1347,3514697),(1348,1860091657988292702),(1349,1531279404817883218),(1350,3121493),(1351,309519165813126866775497556036),(1352,14021056788618216644668),(1353,4169459615997775708196),(1354,31435650392705808942235656),(1355,12101573076292473503812),(1356,9445872513899338244253),(1357,1044961022799675556),(1358,851279847052804124),(1359,1711436584052219964),(1360,279807093712985204193264795680),(1361,1589827848435712068),(1362,31435650392705809076748320),(1363,34155881083315910609518624),(1364,12101573074642400837702),(1366,1157565308677881968),(1367,1157562001888608368),(1369,3579051200253008281629),(1370,4169401060405453291552),(1372,1932101420115869764),(1373,139104932995241),(1374,6641530481409864146996),(1375,3579082729299630088217),(1376,85768416796697),(1377,1153061709319880876),(1378,309519165997544756919495245870),(1379,12544222866021097775172),(1380,1148555359906676895),(1381,62870636653085369849487502),(1383,38386973864499874327928857),(1384,15237506058023544078358),(1389,87421443252360),(1390,37783396443450693290024989),(1391,14020088513050473963612),(1392,14899929301),(1393,14020088513050473570349),(1394,314474552120375782775898505247),(1396,96718234826099057001496593),(1397,702630265642000437),(1398,1116991673835462708),(1399,38388006967749042185682992),(1400,8302025743298712887456),(1401,2535563671855448907461402672087084),(1402,1126024166086426771),(1403,14093884496542821785631),(1404,4612235505416387600413),(1406,1612349146718167110),(1408,1531292598621872157),(1410,1720444884832100446),(1411,1531292598487629853),(1412,2150128559605231334346751075393563),(1413,13577312605488242499632),(1414,3137895),(1415,139650795937950),(1416,3121509),(1417,1607853794636169276),(1418,12617949317),(1419,123709756727494),(1420,14430027923),(1421,13135613061535890055204),(1425,1531349223336460352),(1428,9335169517714511872120),(1429,4686035991410395021341),(1430,77380587498742194661343389),(1431,13356122247),(1432,38387490355314592152240172),(1433,1612345847780466735),(1434,140202833797330),(1435,34156249986663390040768556),(1436,14161346694),(1437,10883889788148015767558),(1438,91819959591047),(1440,9408965509455008759967),(1441,1121528257067221088),(1442,13826056329),(1443,9335065932723052249140),(1444,85837127803408787548921885),(1445,55531176370198),(1446,9445818456958974943392),(1447,544997684566949905),(1448,14020088513050473963580),(1449,9372081014208897974367),(1450,1458215),(1451,10738671749),(1452,4686036011203080978492),(1453,13577375661930943709232),(1454,12986944723789992796192),(1455,4686036011203080994878),(1457,75564874335441879278280861),(1458,9445872513900143747260),(1459,1080980467325198420),(1460,38388007003775639040278559),(1461,131955757547591),(1463,140202833797318),(1465,1612349146718199846),(1466,9445881522748665733277),(1467,1144039661825753246),(1468,123709488251017),(1469,1612349146718314534),(1470,4612231011162609123357),(1471,1121520014353989684),(1472,544992736093716518),(1473,1359935),(1474,196819964174423),(1475,6493974569610130817105),(1478,9335047913926496256052),(1479,14130498728526183006240),(1480,96718751334932020552007711),(1482,17114243244),(1483,17614238568165740544017971682778382365),(1484,196819360079910),(1487,4686035992510107975709),(1488,6494006103054195196039),(1490,761170466546835541),(1491,14430126151),(1492,14093884498192089227295),(1493,1153061708514443436),(1494,17114243231),(1495,1135032458745126981),(1496,12101573076292473487368),(1497,945894393560868001294305509438),(1498,1153061709319749822),(1499,55531176370201),(1502,15385052987366054699085),(1503,4685909893919564873760),(1504,1531277205727518788),(1505,12987079838376621506589),(1506,999917328870785158),(1507,1080994217999442092),(1509,77078171589914098054824056),(1510,1008923424788103264),(1511,1026918033095172228),(1512,131951596740632),(1513,9150589481488032718968),(1514,1008889885857685557),(1515,119860593524800),(1516,62870636594536924620849285),(1517,12080586777),(1518,1116976278525190197),(1519,186923755429973),(1521,118210788925572),(1522,109413353537668),(1523,13134644792564009181252),(1524,119688268305299409180672066),(1526,14020097521898996146236),(1528,1711436584052031547),(1529,1711436584052023325),(1530,1720444884831576111),(1531,209463743799381),(1532,307042983687519092713074475052),(1533,14093884491595019460639),(1534,1148557009375576286),(1537,123314344747336099095494722),(1538,1711436584052072507),(1539,1004420922859847710),(1540,1612345847981678639),(1541,1711436585125814331),(1542,1153061709319692447),(1543,9298163434072474353694),(1544,1603340847951945796),(1545,1117009815844880412),(1548,115465624213973144286314558),(1550,1148556456263385118),(1551,940942028867007175288410374204),(1553,1026940575633997924),(1554,9298118379385845235836),(1556,104465282957446),(1557,14430027871),(1558,14899929267),(1559,137454256013490),(1560,14429184071),(1562,1720444884026376251),(1565,9445881522748665594029),(1566,1148557009375445173),(1568,2271899778577775274351287710793772),(1569,1612358493171130455),(1571,981902380337037398),(1572,1531274456948449348),(1573,140202431144134),(1575,9445881505704490705103),(1576,77380587593335930254500013),(1577,14056905430107817787460),(1578,14899929159),(1579,9445881522748665749693),(1581,122060220711059),(1582,11275386932),(1583,122408425186410819356295234),(1584,119688342092277903713206338),(1586,1585320401456848913),(1587,1004420928095117376),(1589,111225787599528250737033264),(1591,1080987069898653895),(1592,12987070831177568526368),(1593,12987070831177568362525),(1594,122060220809287),(1600,3579091739247865643040),(1602,9445881521099331322062),(1604,188022327025683),(1605,9445881522748665798861),(1606,62870636662092569238446220),(1608,4464580493531446640672),(1609,53198639737299335484866695),(1610,140204444623017),(1611,106397573658627413702639648),(1612,13134644787616005505101),(1613,1080947480969355317),(1615,37783101282034714921107488),(1616,1477290086164463684),(1618,37783433305411992103944221),(1619,12986944721041146249247),(1620,92919471218823),(1622,4686022500404802945118),(1623,1612393127586103366),(1624,120960709206212),(1626,4464580493531580956704),(1627,14020088513050138124341),(1628,12986944728738130567197),(1630,55531042127908),(1631,38388006967749042185666640),(1634,16980582625),(1636,4686036006804832895036),(1637,17114800353),(1638,1121495274603970612),(1639,25233924197),(1642,1482918),(1643,1728702),(1644,37782510954692559136620573),(1646,563016479579537437),(1649,14430126214),(1650,8892375604549394137252),(1651,11946500231),(1652,97867273543815),(1654,1148557009375502556),(1655,29319919527919614859411478),(1656,2039913),(1657,14056855885013754445856),(1659,2535581006341135292622127065735221),(1660,3579091739247999860768),(1661,38388006895683748747452445),(1662,25233924209),(1663,9445872506202488479932),(1666,16980582641),(1667,87421443252359),(1668,14430027942),(1669,14093884491595489222687),(1671,34155991763780351859884040),(1673,279807698175895011507852148768),(1674,36573843403010710727557149),(1675,36573843403009611350540319),(1677,14315015698960621871108),(1681,12986944724889504325663),(1682,11946811551),(1683,16040575151),(1685,1139534415078768836),(1686,140754200436965),(1687,140204444623077),(1688,37782510954693660795961382),(1689,87421711753352),(1691,3837377678728411791385),(1692,1612349146718290007),(1693,1026904284635602997),(1695,14430126287),(1698,12986944727638753157151),(1699,1013432526134894726),(1700,122060220784775),(1701,136905372795105),(1702,13134550210374361849892),(1703,22079807592),(1704,16846143703),(1705,17114833145),(1706,77380144857966262831538351),(1707,1148557009039925461),(1708,9408852908469007302810),(1709,1153061706366836926),(1711,13577312605488242237457),(1712,14899962071),(1713,16712081577),(1714,140754200436905),(1715,136905372737705),(1716,69826572320835),(1717,38387453493361538668937248),(1718,72845344589573134576918664),(1720,13826056359),(1722,1360019),(1723,14966907047),(1724,123709487734921),(1727,13826056370),(1728,14430126258),(1729,1004407730935636104),(1731,12101555061892823228486),(1732,11544109215),(1733,1720497661725851761),(1734,14093884498193632993367),(1735,1531292599292977237),(1736,19948973299750293232230404),(1740,12752216230),(1744,657599221734514713),(1746,116560313417863),(1747,1144031963700273247),(1748,13577312602188096593959),(1749,14020088513049064382509),(1752,2576128491667288936085707345477676),(1754,14899929235),(1755,1153060608667254963),(1758,103915929854108),(1759,119687567288493311217205314),(1760,1143997876692066357),(1762,106390084249006641368277023),(1763,13577312602189103489072),(1764,1720444885033427006),(1765,63473212974271281556346314211920805919),(1768,15385134050510213890067),(1769,15089914069593136472110),(1770,17614238568164229386743457245607403566),(1771,14020088513048594620445),(1772,1860056471401324606),(1773,1148557009375428781),(1774,1711436585126027349),(1775,1153061709118447775),(1776,122060220711078),(1777,118211594215559),(1778,1860043827017605158),(1784,194070111248466),(1788,38387896287278551003291673),(1789,12987079838376689066064),(1791,13577312604388730724423),(1796,104465551401095),(1799,9482765963555997745204),(1801,1153061708313116795),(1803,138546787590169),(1804,98966248038452),(1805,138550613057660),(1809,1878056576125411410),(1810,1603338648727093284),(1811,981897982156111924),(1812,1085493419445690537),(1813,8892375604548789969060),(1814,1085493417432424617),(1816,140754602934431),(1818,13209192872247667769367),(1819,14020088505352482988085),(1821,1612386531254509638),(1823,98966248038465),(1824,4686035991410395062301),(1828,123153423269941),(1829,725166961448943632),(1830,139646433435701),(1833,9445881522749269852380),(1834,1148557008301703388),(1836,83571004317720),(1837,10201538613),(1838,12819202207),(1839,725165861937610782),(1840,77078245453455433774923935),(1842,1013398437381013534),(1843,1013398437112578076),(1844,815235104430587928),(1845,12148088967),(1846,9297920213305659523196),(1848,9371648620262064889941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720984 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4441c89fb0a65 0xf9c44386b5058e 0x1a844478425113e 0x20e44fd85568a67) (w 0x1a8444782c705a2 0xea2abc425113e 0x1e3c5bd83491b52 0x1db44a18a21150e)) (q (w 0x1aba35ac5390eca 0x18f407b85ef18ea 0x1594001800100ba 0x1ad46a68c11034e) (w 0x1bac0f582c109fe 0x22742538d891126 0x227c2c98539111e 0x120c3508839084a))) (q (q (w 0x1b3c3638433092a 0x222444a8c030d52 0x164c2ab8d6b0922 0x2234212889f0776) (w 0x32a411040018a66 0x1fe40bf80cb017e 0x120c350888f0002 0x155c6b584951072)) (q (w 0x109444f83bb0b26 0x27d418583f48003 0x25944ad8c350bc2 0x8d43ac8757136e) (w 0x14e468984e30476 0x164c6b58491177e 0x440d40038776 0x22544448003088a)))) (q (q (q (w 0x14cc4468425113e 0x1b7c3eb40018aae 0x5e40bd881b0ff2 0xf1c713400382e6) (w 0x455d889881ef 0x6443889d0006 0x21aa001c00b01bd 0xf2471340018002)) (q (w 0x2dfc44840df8786 0x8f441b40018002 0x88654681b4834f 0x15ac5ad81ed00e5) (w 0x1da419e897a83db 0x13fc3d987b91442 0x10961938456867b 0x129e2b385311821))) (q (q (w 0x14ce22183dd1901 0x21aa2abca5b09b5 0x132c2f546a1992a 0x2b7c2f28c528997) (w 0x1bac2b3853f1516 0x2e3c49d45eb9126 0x7fe0ff8e268d53 0x143235ac10d082d)) (q (w 0x2f8c3cb8de30266 0xc7c43583e715c2 0x17402c86808267 0x14361f38410863f) (w 0x1ad61cc86b5056d 0x104a363c1731921 0x389c21482b7021a 0x221a35ac6b506ee))))) (q (q (q (q (w 0x2440a646cf919a 0x5a441c84191092 0x389c2168429110e 0x55c1bb810d078e) (w 0x10cc1d6853b1922 0x10b6286847a829b 0xf4c1ccc3590732 0xddc08684d3029a)) (q (w 0x10a4209414d8d6a 0x534448810d01be 0xc9c50e8522829b 0x227c3678b588853) (w 0xe9c59b84291896 0x223440d88dd17e6 0x222420d845d08c2 0x25344db853b0866))) (q (q (w 0x33f43d08a210f46 0x1ad444e814d1132 0x11864af89468853 0x227c45d8d5f110d) (w 0x117c1ce87d708c2 0x13b42148e270736 0x1e4c29d8377021a 0x53444c8cfd0f52)) (q (w 0x31bc1ac842c8853 0xddc086842907a2 0x2d020a6c6b5029a 0x11fc0ab88390856) (w 0x10cc2698c911a2e 0x356c71344298b5e 0x18ac1ce8e128857 0x11b422e88cd1c4e)))) (q (q (q (w 0xddc086843309da 0x5344478057111a 0x14ec2fe87a3129a 0x10b644386b5113a) (w 0x20e423282e10855 0x224433c8d170852 0x10cc1d685af085a 0x1ad42fd8377021a)) (q (w 0x5344478057111a 0x112407b44298a76 0x5cc41c87d71036 0xeb46488d1702f6) (w 0x15c44683770866 0x226429d814d111e 0x117406f40f78852 0x224407b88868857))) (q (q (w 0x223421488990856 0x14ec0a6888f00ae 0x16ec11b8db081ef 0x2fcc3eb8b050ada) (w 0x206c1cd88991176 0x2244236845d0856 0x1e4c39f81f71bf6 0x1ea44a689650ebe)) (q (w 0x17f43d187a10f56 0x3dc44f860b16b2 0x5344478057111a 0x222435a889d0a76) (w 0x3de21983ad112a 0x53607b86031135 0x389a0fbc89109da 0x15b41aa42379ac2)))))) (q (q (q (q (q (w 0x1c3c6d586270632 0x19ec2ef84ff0f02 0x16402e81590d0e 0x1d644a68a470682) (w 0x2524644875b1486 0xc660bc84e30eae 0xd5607b8d631135 0x1814297832d0631)) (q (w 0xf441ac847b07e6 0xeb4444886b06aa 0x134c31183770866 0x221c44d800103ee) (w 0x33c217435581ee 0x7dc269835908f6 0x226c000862306ee 0xd561aa87f901ee))) (q (q (w 0x7dc269837707a1 0x10a42e786048853 0x53407b889b06aa 0x8dc1bb8398829b) (w 0x7dc269814d111e 0x3dc44d80010c46 0x226a086c377021a 0x1b7471f414d97b6)) (q (w 0x8de44d81f7803e 0x164c51089651765 0x15c5b7888e86ab 0x10a61f8887a8733) (w 0x177c3068b370a45 0x28841d38c050c56 0x17f43d187a1129a 0x227c4448399064e)))) (q (q (q (w 0xfc41fa830b16b2 0xe6622882ad145a 0xe6444883bb0d8d 0xeec648439988a2) (w 0x10ae0b9844b07e3 0x1acc07b83ff0ba5 0x191c32486090b22 0x444d888705a2)) (q (w 0x389a07bc89d0afa 0x1062216c4bf098a 0xc9c291442f8bee 0x117e1ed85e50822) (w 0x190c16385df0c0d 0x30b413e44618c92 0xd5429582c70376 0x105c510832708cb))) (q (q (w 0x28844b284610906 0x10e02186ec88c3 0x532236c4b30b7d 0x299c4f2447b8002) (w 0x28da23fc3c1047a 0x119c50344ed869e 0x143615c8a051c4e 0x16fe2d284c317f9)) (q (w 0x1b6a2e7c30b158d 0x184c4438607859e 0xd041c786490c86 0x15e424883af0f06) (w 0x16bc44a888917f2 0x11041fe438f8c46 0x353428381f5071e 0x2a1c3d089651286))))) (q (q (q (q (w 0x1e8c4db8bc10f56 0x444d85410bfa 0x224c37584ff0c46 0x141e03180a8871f) (w 0x57c0b888390fae 0x7d45fc8bc302ae 0x13fc60887a50a16 0x1dfc1b0837506fe)) (q (w 0x30c4f183090646 0xf9c5c684010faa 0x2a1c3af838f111a 0x1e843d589431442) (w 0x150444485fd0f46 0x226c2d782b71126 0x172a0fac6230002 0xdd66db82791ae2))) (q (q (w 0x2d1c2398e270b06 0xadc0fa88911c1e 0x16bc31180011136 0x15dc06f84f083eb) (w 0x226c15b8b470966 0xdfe32f86230002 0x444d8375056d 0x227c32f85830c46)) (q (w 0x198c6b0437583ea 0x226c15b83751c4e 0x7d444f86230002 0xe3e2a08cb486eb) (w 0x20e423c881b02be 0xadc24184c70cc6 0x444d8433113e 0x2f04378450b8c46)))) (q (q (q (w 0xed44db87670d22 0x17f464883890f46 0x206c4438173071e 0x142c5fe85a70a1a) (w 0x10cc5c6888d0dd6 0x197c1bf889106ea 0x150444481f5113e 0x188c000889b1126)) (q (w 0xebc26d41f58b5e 0x1ac5ec43758922 0x13e408684f486ff 0xe3e0c58e18821b) (w 0x28227ac06f003d 0x14363cb850b8096 0x1e3a2bbc3e713a1 0x21742b3835f86be))) (q (q (w 0x57c14645798a6a 0x100c320899f13c6 0x120c59a889107e6 0x278a2e5c3e70826) (w 0x22640fa889d0bc6 0x100c320899f0b96 0x2cd44488d3f07e6 0x1d7c1f384130906)) (q (w 0x16c22e5c5030f56 0x264420089e30866 0x1eac3af85cb1126 0xfcc2018641133e) (w 0x120c59a88911a7e 0x13bc1f38413097a 0x21ac2a381328b63 0xf9c5c681f50802))))))) (q (q (q (q (q (q (w 0x1d7c63989e28267 0x14ec1f985fd0f56 0x4cc44e88870906 0x172e57083e71a7e) (w 0x176412f822b05c9 0xc0c2b28b2f13f6 0x253406984eb0c52 0x1f1411880c30202)) (q (w 0x57449d86a9003e 0x37c40d88cd05a2 0x274425580cf1072 0x182c44385cb1122) (w 0x34fc2418133113a 0x14341f38ae1082a 0x28ea099c5b1113e 0x1eac1938401150e))) (q (q (w 0x32442fe8c2b0866 0xf9c0b983bb051a 0x206c09988990a76 0x1f5a115c887019e) (w 0x7de3c68d5f03ee 0x25941aa8c311a15 0x20e445d82d103ee 0x221c11588910aee)) (q (w 0x16c444f81331132 0x26bc44f41338a76 0x224a0fbc1331136 0x25343178567065e) (w 0x22641dd84df0eb2 0x5a44f182ad03ee 0x120c1f98403133e 0x1b4448812515c2)))) (q (q (q (w 0x4cc443889b0002 0x8ae1f989e283ef 0x29d43d98a8904f5 0xab4000860b1ae2) (w 0x224409281f70456 0x221c20a8d3f0906 0x226c0008ae100da 0x25ea092c3e70266)) (q (w 0xc9c66682e90a62 0x221c1f3841110d6 0x4ce45d80011132 0x224c184894317cd) (w 0x7fc20087c50a72 0x12ac25884e51252 0x226433a81330906 0x4311864107ce))) (q (q (w 0x358c43541338c06 0x2612099c13303ef 0x11a4713422b81b2 0x226c0928e188607) (w 0x3c00141338266 0x3e30d8c848007 0x180c208c64f04f5 0x8ac26fcde308d3)) (q (w 0x2244225881b07ce 0x534099889f0966 0x322a272c1250ff2 0x139423d450d8cbe) (w 0x394a23dc1250ff2 0x11ec57044e58c2a 0x16c61d78ca688f7 0xc0a2e5c65f09c9))))) (q (q (q (q (w 0x182c05e430388ba 0x14c41af85b8817b 0x159c08b435f8b26 0x45e4a189b71126) (w 0x26dc18785670099 0x2c3442c404d9286 0xe1c27d445d9a16 0x13ee66788e2870f)) (q (w 0x7f614981fd0e95 0x178e69f8b450829 0x16a2313c1731949 0x179471a45a980de) (w 0x28844a4840f0812 0x39c0758680881f 0x116c1a5845481cf 0x229415688228697))) (q (q (w 0x3a6074874c88ab 0x205222dc3ed14e1 0x35c074464382c2 0x644014647818a) (w 0x1ccc6cc46499002 0x226c02b888e8cc7 0x6447d4687911a 0x97c500469191d6)) (q (w 0x134606484d08d67 0x20e22d6c9f70b59 0x1ad624184b51a16 0xd9439f83671b0d) (w 0x1eac54387a3129a 0x4440a843678bfa 0x7e60fc833a82a3 0x1342115c0db0455)))) (q (q (q (w 0x197c61d433b81aa 0x1b1e2618c4e89a3 0x2cb22d4c54b0b51 0x197c62b447988f2) (w 0xf6632e83d88d9f 0x9a21ebc55507ad 0x6041d442698a72 0x8a629c82288753)) (q (w 0xcf21bec37d0c2d 0x14f417b433d8a6a 0x56e0ad885a85ef 0xeaa30bc53f0f6d) (w 0x3407443ab8aaa 0xb160f182c48e97 0x2d723a6c4b31ca9 0x276c4534767876a))) (q (q (w 0x2b7a3b6c8b3114a 0x6ec684476f8c16 0x19b467f477d864e 0x15162a28d4a8f03) (w 0x1e0e1c583890845 0xee45078e2903d1 0x14aa3dbc27704be 0x42a10bc217043a)) (q (w 0x27a085c4c102fe 0x185a10ec8831246 0x4c4077891d093a 0x1ddc543878d0f92) (w 0x310c2c987791442 0xa6410f8811126a 0x235c491821d11da 0x24b4196891709a6)))))) (q (q (q (q (q (w 0x181429785490a96 0x191214cc8fd1106 0xfec30b89110c0e 0x1de43bb87430f92) (w 0x7ac2a48917170a 0x2d4c24e8d890c0a 0x1e34301897701de 0x248c196853915a2)) (q (w 0x24d42c988fd11ae 0x134c6b3892d043e 0x117214cc2991106 0x21445708483174e) (w 0x332c49a83e70aee 0x180c4bb8d67125a 0x18142a4891709a6 0x20b21fdc8830532))) (q (q (w 0xec402c84c185fa 0x4c455483450ad2 0x26dc4a18a8707d2 0x14ae4bd87730ef2) (w 0x28845bd81bb144d 0x2e9c1ed882d0e5e 0xfec4768baf0a56 0x245c66589350b26)) (q (w 0x24b4302852f0a92 0x220c14c89231ace 0x2dec3be885887f7 0x164c6af878d1442) (w 0x14ac36e87ec8a57 0x152448b83fb1022 0x24d449689770a5e 0x332c6b386030c0a)))) (q (q (q (w 0xa6644184d30532 0xfee4db89431635 0xa64295c9db1261 0x185e12588208c0f) (w 0x87236ec9b91065 0x2fc36e477d8a72 0x1b7640886071216 0x2044037824d0789)) (q (w 0x14ac441892d0a96 0x220c2d486dd1cda 0x2abc49688b51022 0x13821e2c52b0efa) (w 0x242c1ee86ef1be2 0x2abc24683c50c0e 0x1df429586071216 0x220c6b2892c878b))) (q (q (w 0xf163be83c50a56 0x220c4918ba51259 0x245c0d78d888a97 0x248c441809f0a6a) (w 0x242c1e2816910a2 0x1bc12681dd0c0e 0x220c408817b0fda 0xf142a586071216)) (q (w 0x14bc10e409f916a 0x27e45a827f013e 0x27c4918cf10011 0x14a04fc52b1106) (w 0x123444b40538992 0xf7c1f082f8843b 0x2cd217cc3fd07ee 0xdbc17e43c587de))))) (q (q (q (q (w 0xf8618783fd105a 0x13261e0816709c5 0x136a295c9830bf9 0x4863d5875f0242) (w 0x1b943c588af0b45 0x4841c383bb076a 0x17941f18d390436 0x222444a89371bca)) (q (w 0x13bc3d08a211292 0x1e84365840e8243 0xd9c2ce84ef0e4a 0xadc44e8889112a) (w 0xcb429183e30806 0xd1a1c3c53b0bca 0x1e1c36b831f06c6 0x36421b1c5a30f0a))) (q (q (w 0xe2c3d283470036 0x222444a838706c6 0x148c10d83e507c6 0x14ec2f2832d0a52) (w 0x2bdc37180f486c7 0xcb429d83670b3a 0x3d61f283e30bc2 0xe1e0c384bb0219)) (q (w 0x199c19482970219 0x174c30b8550852f 0x148c2b285910bb2 0xf6c2f2862903fe) (w 0x199c19689370bc2 0x1b444d89db111a 0x1e844a689491442 0x13a424185fd0f46)))) (q (q (q (w 0x233444784b7095a 0x12cc15b889d031a 0x221c448806d1136 0x2244036889b0a76) (w 0x1b429d889a83ff 0x227446684288653 0x389a1c5c43308de 0x2c5a256c6191a92)) (q (w 0x1fd219cce270672 0xce41ac80070902 0x4340c68125095a 0x182431543398cce) (w 0x10cc329894d119a 0x16943d1818d110e 0x199c2fe82970fea 0x2244036889b113a))) (q (q (w 0x15b459b8d38895b 0x2dbc35a889e896f 0x444d82b7082e 0x371441c44e9913a) (w 0x110c23d888c8a97 0xedc4f88c9888f7 0xcdc44945518ace 0x43028549065a)) (q (w 0xf2e1e5886b110e 0x21ac1e58d671131 0x168e30c839a8797 0x182c2f58a8d0edd) (w 0x168c27945a99126 0x2bca0c4c4b50312 0x302c34c893b0946 0x1c544a68965150a)))))))) (q (q (q (q (q (q (q (w 0x2c5c1938aa90e2e 0x222444a83ad0736 0x20e416885670c16 0x1f5c2d484330312) (w 0x1fe4197889304b6 0x2264099888d00da 0x41e5888f024e 0x180c332889f110e)) (q (w 0x224c29f81168737 0x45c3e28036822f 0xb441cd84f30906 0x206c0c4818f1072) (w 0x1f5c2d4843308a2 0x221c197889304b6 0x49c44c806d0ff2 0x227c099888d0002))) (q (q (w 0xf2c44786030cca 0x5a424a8630806f 0x1fe4065881a80db 0x2244443817902e6) (w 0x11ec0004117806e 0x1b2093c0371122 0xbc4550406d85a2 0x22641dd8567193e)) (q (w 0x224c3028d630a5e 0x401b889114d2 0x45e08b8127110e 0x2c646da83a10b59) (w 0x104a093c9f70efe 0x3a433a8de30822 0x17dc1308d630c06 0xdc0008623024e)))) (q (q (q (w 0x382208bc86b022e 0x20e42fb822b05c2 0x112c24784011036 0xeec18c81bd0866) (w 0x14bc44c84ff111a 0xcb433a88930dd6 0x180c53486051ac6 0x188c444830910d6)) (q (w 0x5e408b888f0002 0x49e44380371122 0x224c196852f0c41 0x223c0008a690c0a) (w 0x22441dd8127022e 0x358c44c886b006e 0x34cc40d412790d6 0x123403686271072))) (q (q (w 0x49c3fc88870c16 0x110c08b888f00aa 0x62601b88910002 0x24534853f1125) (w 0x21ac08b888f112a 0x62444f86a11132 0x5cc15685588313 0x152444989e3031f)) (q (w 0x221c000886b0c0a 0x22640c481270ff2 0x62601b889103ee 0x49e09389e30ff1) (w 0x49c302852f02a9 0x49e08b888f112a 0x5cc0c48cf1148d 0x4093844b110e))))) (q (q (q (q (w 0x2962000c0371122 0x2093c7590bc2 0x7dc44c83bb065a 0x45c44780371122) (w 0x217c3ac87668003 0xebc1958aa4806f 0x12141f189c2822f 0x6262cb8d1282ab)) (q (w 0x32820a6c0010299 0xb4441c41bd8776 0x7de24184b51276 0x227444782ad0169) (w 0x2d6000889b056e 0x20e2115c44b0fed 0x120c26384e102d2 0x131c2a5889084b7))) (q (q (w 0x2bb218cc4830966 0xe2c278432f8002 0x43406f818d0672 0x199c19783290c32) (w 0x10e219cc0011136 0xe2e19c8139161e 0x63440d88cd1655 0x227c43588d116ae)) (q (w 0x104c1ed8db50672 0x36f40e8824e8673 0x2d942ec85170a3a 0x2a2c18486eb12ea) (w 0x1e8c13789b707ea 0x13bc0c68433168e 0x383c086819f09e2 0xf6c2f98339113a)))) (q (q (q (w 0x186420980df0bde 0x134c2d780011136 0x444d8e3f0716 0x383c07b81f4833f) (w 0x134c2d781f7113a 0x12cc44f84b10906 0x1f1c50d84ee81ef 0x226c0cf832f01ee)) (q (w 0x70c0e040f78002 0x2c405f80810efe 0xe3c126806f06fe 0x1f5c1d68e3f003e) (w 0x19f463284e11036 0x13bc3d5875f02d2 0x444d80f71122 0x224c1848e2c833f))) (q (q (w 0x26dc26a81b507fa 0x376c44e41c19042 0x70427184330886 0x1d7c3d1801f1042) (w 0x444d84ef0f56 0x5a40cf8495113e 0x1a1a07bc0f71122 0x444d80f70a76)) (q (w 0x110c1f840f787e6 0x260c44c8169033f 0x70607b80011136 0x17dc5f2818d16ad) (w 0x38fc1e28b6f0826 0x1d7c18c81c11122 0xfcc343852b0f56 0x260c44c83991036)))))) (q (q (q (q (q (w 0x706000889b01ee 0x129427483a308d9 0x74a0e8c89d1132 0x164453682c10b12) (w 0xd0455486eb10ce 0x1e4c54386151112 0x22641dd825b0f52 0xfcc4c186871122)) (q (w 0x227427787ab0ebe 0x4da0fac0011136 0x74c3eb820b0316 0xb64160847f023a) (w 0x260c32d8a6d058e 0x10cc30a80011136 0x224444c83bb09c6 0x4743268276823b))) (q (q (w 0x10642fb83ef09ca 0x4e40fa83271896 0x1d9c24487a90f26 0x138c219825b0b62) (w 0x1eac3af88990776 0x25940e8889102d2 0x13bc3d6870b0f42 0x3dc1f989830d0e)) (q (w 0x444d81c1113a 0x5a41dd84e3157a 0x1a1c44c81d11122 0x25941f980f71306) (w 0x13bc3d5875f0f42 0x38fc000889b0382 0x27fa08ec0011136 0x7064b283551862)))) (q (q (q (w 0x1e8429541d185a2 0x1a1c08e889f03a2 0xfcc07b88991306 0x14aa07bc0011136) (w 0x476000889b0b5e 0x2d0444f88bb08c9 0x61c50f85ef064e 0x14dc2d789d1096a)) (q (w 0x74651080011136 0x444d8537195d 0x10620fac5af1176 0x120c34e41f799ae) (w 0x4743d089651442 0x82e000889b0a6e 0xfcc29b84170d0d 0x82e10580011136))) (q (q (w 0xc9c1aa82c703e9 0x4743d08a210416 0x7d6000889b0a6e 0x6142c88d5f0fad) (w 0x19e430a8b411592 0x227c17084c7044e 0x1ea43c981d103ea 0x14dc343811d0f42)) (q (w 0xfcc000889b0b5e 0x224a08ec0f71072 0x6ec72e87fd1c52 0xc9c435856304ee) (w 0x104c20b85f70be6 0x47444c80f71072 0x1e8451083f30d0e 0x746000889b0bfa))))) (q (q (q (q (w 0x7a0fac17b0d4d 0x1bc614420b849a 0x82c05680b10292 0xf3404182470a0e) (w 0x206c0bf81f50fae 0x17f43d5875f1972 0x120c25a842d1122 0x226c1f9868703a2)) (q (w 0x226407b88390002 0x444d853b023a 0x3de000889b1c7e 0x226c08681871c7d) (w 0x120c656410d8002 0x226444e860b021a 0x4cc15b86711306 0x1904000889b111a))) (q (q (w 0x36344be852a821b 0x47645d80011136 0x43441c82d116d1 0x223c4c1811d1122) (w 0x223409982b7113a 0x226a086c0011136 0x32ba08ec00109de 0x1914163853b065a)) (q (w 0xadc44e860b111e 0x444d888d0266 0x4743d089651442 0x1edc00f414981ee) (w 0xd8c02080f483a3 0x22543ce89370bca 0x106000889b1112 0x27e41a3803b1731)))) (q (q (q (w 0x1fe40c384f3075a 0x1b343878433029a 0xaac37286d314ea 0xd9c0208483092e) (w 0x222444a853b065a 0x22745d488390b5e 0x223c000889b056e 0x167c07b888d0266)) (q (w 0x259454381490b3a 0x1eac4a689491442 0x43408e87a30f42 0xfc07a404181ee) (w 0x1e844a48de514c2 0x14ec19684ef0f3a 0x123444a8889050a 0x4cc15b889d111e))) (q (q (w 0x444d80f7111a 0x4743d089650846 0xadc44e888f091a 0x226c07b888d0266) (w 0x104448403f8002 0x260c215403f807e 0x106000889b1132 0x227402081d10169)) (q (w 0x3dc4468125056e 0x10617080011136 0x227444784d50241 0x226c4468125056e) (w 0x1044f140b58002 0x3dc01f889f1072 0x2d469140418ff2 0x13bc3d5875f1a8a))))))) (q (q (q (q (q (q (w 0x223c000889b0a76 0x1fe4020888d024a 0x226c4488bdb01ee 0x11ac72a40418002) (w 0x3d60008236816b 0x33c20088cd1465 0x371c2cb83090a4e 0x8f46af83410b7a)) (q (w 0x25345438793077e 0x14ac3d187ab0f52 0xcb444488991306 0x226c71f8ae1111e) (w 0x120c05a889d0002 0x3d43eb803f113e 0x43607b888d0082 0x13c406f81191ab1))) (q (q (w 0x2eac1c3830303ca 0x199c19484ad052e 0x2d42698e3f021a 0xfc44f80410906) (w 0x444d80f7111a 0x134c0ff8296816b 0x19fc02d834681bf 0x103c27886c9075a)) (q (w 0x1e8407980f10606 0x13bc3ce84ad1a9e 0x37c1c383291072 0xfc44f88890cce) (w 0x223c19680b509a6 0x226c1978125056e 0x10407a87d70002 0x27e201fc0f7111a)))) (q (q (q (w 0x159c2b686c90e22 0x1eac5a7840f150e 0x14ac11e83bf0f42 0x1f5c01f88991306) (w 0xadc44e80f5065a 0x2d41978125111e 0x2234000889b0082 0x34c468403f81ee)) (q (w 0x223401f83eb10d6 0x444d8e3f01ee 0x7bc1eb4001910e 0x1094416403f8426) (w 0x2a1c3d189b71552 0x1741a440418f56 0x3e1ac800e816b 0x2a2a06fc3a50fcd))) (q (q (w 0x32461240f585fa 0x43622288ec81ef 0x1ca208cc66d1451 0x43c0f48c2300a6) (w 0x27840a981110226 0x14e04180810302 0x44625784b91845 0x44e26284bf1845)) (q (w 0x24409681810295 0x397403f80c70e52 0x5e4299411d8102 0x6448b84831156) (w 0x444480811311e6 0x47608e88e30106 0x14c08780630e51 0x44c08881810296))))) (q (q (q (q (w 0x1fc08e88070106 0x24405f872880a7 0x44603f811d100e 0x2040888e5d00a5) (w 0x98c09a8b6280a7 0x7a4394861f022a 0x25c04a80911846 0x14c03f80830102)) (q (w 0x3974029818102a6 0x9fc45540538102 0x31400080bf100e 0x27d411a8c408223) (w 0x4562618bca8227 0x297208ec7451609 0x26dc1588a730bc2 0x48622184e30eb2))) (q (q (w 0x49647e809f11d9 0xfda007c4bd001d 0x31c074412d8886 0x1234299413381b2) (w 0x33bc2f08630826b 0x12f46b04149891a 0x7467358000829b 0x37420ffc9390001)) (q (w 0x12cc5d5423784b2 0x20944ed8822848f 0x311c4ed8032849b 0x93e024827a8067) (w 0x7a12cc2b10851 0x24944fa425b93f6 0x9be3e1841284c7 0x208a14bce1b1021)))) (q (q (q (w 0xb52155c4430896 0x200215bc68d0df6 0x29a400f42d58a26 0x6ce0d9801e8607) (w 0x3218cc39d07a1 0xa64485431d863a 0xcbe13f88028653 0xce62b3853f0aa5)) (q (w 0xce4193848308ad 0x9c622182711032 0x307a18cc37b0631 0x1cd450a876b0f7a) (w 0x1144265433997be 0xb446b543498ace 0x8601088de86c7 0xdee00c8d8f013d))) (q (q (w 0x159c4a1894d10c1 0x10dc306855686ff 0x98e5718262870f 0x16c01e89b701e9) (w 0x2a543ac85690b32 0x7845538aa11a26 0x5ec187853f0776 0xf417e40f5847a)) (q (w 0x14fc026403d9762 0x7c60f885da809b 0x139217ec60b00d9 0x334000438b8cba) (w 0xe3e0b98ab2819b 0x1d2a1ccc2ad173d 0xd021cdc0130022 0x1e3c38b83b11bfe)))))) (q (q (q (q (q (w 0xe862cc8d6a873b 0x13721a4c53f0691 0x9fc45343a5938a 0x118c23a839a8797) (w 0x24a44b38bec87c7 0x13e40c6848087d7 0xfd61ac834f09e2 0x33da208c23d1721)) (q (w 0x2a4a212c4ff0a62 0x10a611d856b0346 0x10ae00c8b01013d 0x10b63e6877b1831) (w 0x1002151c2a31661 0x15b44fc44399322 0x17844c644578ace 0x251c1d18a4a88cb))) (q (q (w 0x2c5400043a38986 0x29c025884888f7 0x12e06f80811596 0x1b24207c32d081d) (w 0x8de307823688ff 0x1a9206dc0db0001 0xf2408c4481820e 0x169c6aa86548233)) (q (w 0x195462886f88913 0x10dc0aa44a58c2a 0x10de1dd8aa282ab 0x2a42256c9b70b9d) (w 0x4a2257c7390f7e 0x12e622884af0d76 0x20d5c1ab0001 0x35c000427384e6)))) (q (q (q (w 0x35606a800081af 0x2072c26501c9 0x30400040c5818a 0x32606480008183) (w 0x2068c0d10001 0x97400040dd81ba 0x6c60d8800084bb 0x20dcc2650371)) (q (w 0x1cdc00042bd857a 0x13a654e8000897f 0x215ac2b50001 0x295400044f9975a) (w 0x145e4ab80008a0f 0x2295cb950001 0x30f400042238446 0x152e5bb80008a67))) (q (q (w 0x215dc2bb0001 0x9946d2406180c2 0x155e1328dbc8aa7 0x22acca110001) (w 0x39a400045a399aa 0x16b643680008b53 0x22e9c2650df1 0x254c00043d987b2)) (q (w 0xeae13283aa8bb3 0x219dc33b0001 0x99400145db8c8e 0xa5e14b80008007) (w 0x22f5c7230001 0x994252400181ee 0x966228825881ef 0x1492132c41f06d5))))) (q (q (q (q (w 0x73c0e3441f8bca 0x12960808279167a 0x179604c80191081 0xdfa303ccc50531) (w 0x377457989f5062a 0x16aa18ac567129a 0x8f4354437f92aa 0xf9c21c45ab85a2)) (q (w 0x18ac219845111d6 0x24543058353069e 0x24ec3e2894d17da 0x112c6798a2e86a7) (w 0x3044588862c8873 0x187e2f086268c2f 0x372a310c997101d 0x12f432946298c16))) (q (q (w 0x6404f461b8c36 0x18b61588968813f 0x4da126c24d1061 0x30d409d46478206) (w 0xec41db896512b6 0x25143b282350476 0x13fc18783e906be 0x32da09dc5930a6a)) (q (w 0x9ec12e82c712e6 0xba45bd81bb04f2 0x19362b385930c16 0x23f43268ccb11fd) (w 0x359c47c8535198a 0x229c47988fb003e 0x194c53488748ca7 0x159c265465391f6)))) (q (q (q (w 0x358c47d44cb8a72 0x1a1e22184ca8ce3 0x210c0b98b090245 0x165406782ff104a) (w 0x16dc0d187e10b2e 0x1da43c9850910ba 0x1efc3dc87bb0d76 0x23d467b862f061a)) (q (w 0xaa429a84ff117a 0x1a1c46f83bb0ace 0x23cc453867111f2 0x23ec32988f114d2) (w 0x112c0678824861b 0x23e434388df061a 0x23cc32988f10ce2 0x2092186c8fb14d2))) (q (q (w 0x2ccc17a80cf1462 0x2dec48883310dda 0x1c2c510896510b2 0x5ec6af87990f1a) (w 0x13fc47888f5047a 0x23fc2c984290a6a 0x354c53488f311f2 0x23ec18688fd1576)) (q (w 0x210a338c8a70ca6 0x33c17f88250cae 0x194c47886710fc2 0x23f46a988ff114e) (w 0x40217fc8fb061a 0x369c05f817f0e56 0x209436f87e10f2a 0xe3c4124671888a))))))))) (q (q (q (q (q (q (q (q (w 0x19c407a87e10dbe 0x164c17f88df061e 0x354c47c88ff0776 0x14d418688fd1576) (w 0x23c447a8a6911e6 0x3d645388fb0ca6 0x17e217fc5931ad5 0x1dac71240f581ea)) (q (w 0x3d607a8874861b 0x26922fcc281114d 0x6c400f46538502 0x1a362d6801e8ce3) (w 0x9da32ac7330ca9 0x2bf420446998526 0x165419989491442 0x271c68544098916))) (q (q (w 0x1a961dd896e8d43 0x202a353c3b10b6d 0xed41a046b59b52 0xec1a346cd8616) (w 0x2fd4108880a868f 0x1b5e01a82f88423 0x164c2f08d8b08bd 0xa7e14f831488bf)) (q (w 0xc563e282350476 0x1b7622281731569 0x280a299c4b30a65 0x140447d446f88de) (w 0x1b7e25587b08a03 0x1172371c45f07ed 0x208400f46eb8942 0xb8c2ab863a8ddf)))) (q (q (q (w 0x1a4c42c45578c2a 0x14d418687348d27 0x18ea186c1b5061e 0xcea31dc639178e) (w 0x2bd237cc25d13ee 0x15840d587550ab2 0x141c2d684bf08f6 0x1bee111825d13ee)) (q (w 0x16a440082ad19b9 0x204412e89f70676 0x1fec00f82810df6 0x1c461568b7c8e1f) (w 0x70c0eb81fd04f5 0x151c4ed88010676 0x6c614085ad0362 0x101c02b86f91001))) (q (q (w 0x200c140801f0362 0x20420d8c7fb0e1e 0x15c3938b7d0df6 0x7c2d6829b0412) (w 0xa042d488010362 0x1c4440842098ff6 0x283402b87270df6 0xa0400f85a90412)) (q (w 0x27dc40081b10ff6 0x1fec140825d003e 0x1fec00f82810df2 0x167424e83908413) (w 0xe464b289490f06 0x256a0e2c1c504cd 0x164c51089651016 0x6be0d7801e84cf))))) (q (q (q (q (w 0xfa2203c60d1241 0x43441943e98a6a 0x6447f410d8556 0x326c45842ab91de) (w 0xf040b884e28a8f 0x3418e8ce48783 0x23ec0778932863b 0xd3c1ac847c8df3)) (q (w 0x11962328c80869f 0x17ec197c0f5065d 0x141a1ecc3d9114e 0x1f04322447d8446) (w 0x1c3e16381fe8df7 0x7fc72e8da70a09 0x97425f88f30356 0x23fc38788f90b5a))) (q (q (w 0x7c1ec866b11e2 0xf2c23e86031a0a 0xf2e2fd80f51006 0x50a1ecc3bf149d) (w 0x7a046c4a3011a 0x6ac00f414383ba 0x19e033801e83bb 0x2c2a251c549003d)) (q (w 0x141647788e916ce 0x152618783bd1425 0x23aa2d6c48f19f1 0x257431b466b85aa) (w 0x36a434a803a8e1f 0x7660ec801e8077 0x11d623a84630021 0xa6c15481ab097d)))) (q (q (q (w 0xa261448c348e23 0x1c8e225816d14b9 0x1ccc12481ab03a9 0x16a40e1806504ea) (w 0x5740b287cf003e 0x6ae12e84f90fe6 0x1bc0eac1570201 0x59441f406f8356)) (q (w 0x13e406880c10f12 0x7c0d5806f03a2 0x58427c881480df 0x20fa0d5c06f02d6) (w 0x9e40e180d7018a 0x9740d5801f136a 0x1fca037c06f02c2 0x1fc20d5c16b02ba))) (q (q (w 0x20120d5c1ab0c86 0x7464f3884502c2 0x190e3b081730029 0x1cae0b981691029) (w 0x53e0a78a3d1009 0x30400a815d107d 0x55c12e8ce901a2 0x25e412e8ce6802b)) (q (w 0x276c3d84015802a 0x24fc1ad857b0bd6 0x1841a880e906ae 0x5600a80d10182) (w 0x522f5ce5d03fd 0x27dc00f4015819a 0x33406086430e6f 0x56068801504ba)))))) (q (q (q (q (q (w 0x7a321c25d0e6d 0x18d400f4745941e 0x124054474b9cba 0x2a614282088093) (w 0x5e43f14767802a 0x5ec402477b8f9e 0x28045d0477d82ea 0xad40408761097e)) (q (w 0x397416b80d7018a 0x9740ff82790446 0x2e845e784be8ec3 0xad415d80810c6a) (w 0x88c72e80d70b52 0x1d840bc81ff04f2 0x74408f815704ba 0x18d600a877d0ef6))) (q (q (w 0x1e240e1c1c3003d 0x5d413c80d7018a 0x70c2d4417584ba 0x9740ba876184f2) (w 0x1d820bac11f002a 0x1d8608f801504ba 0x31406b81c301d1 0x152c01580488ef7)) (q (w 0x19bc6b38d2d038e 0xad425f877b079e 0x55c12e82790446 0xae0ba863500de) (w 0x12606b80c511a9 0x213c024874b03fd 0x5d43b081610056 0x5ac407402b8ece)))) (q (q (q (w 0x77425f40499062 0x20320bac50702c3 0x6ec53588070b1e 0xa6459c8a691ace) (w 0x152e66289d10b46 0xb540048d6717a1 0x9e4111833b038e 0x152c401880904ba)) (q (w 0x53c0d5806f1026 0xac3b380490c86 0x163c4174009802a 0x359c0dd87111052) (w 0x31746c4829914d2 0x5ac41a8cc50b46 0x190c3b380490012 0x1bc01581ab029e))) (q (q (w 0x19b42374009802a 0xae30a8380802b 0x12625e84c30735 0x3a2037cd63003d) (w 0xf841f4414f87fe 0x26468287b082d7 0xd5c074893f0ea2 0x6ae3a3835106b6)) (q (w 0x11620e3c2eb013d 0x156c1d542eb8a62 0x4d609a809e8677 0xa521c0caf9013d) (w 0x199c123429587de 0xe661cc809e848f 0x27a1d5c5550d09 0x14d44d543e18d72))))) (q (q (q (q (w 0x11be2aa8c4088b3 0x8422a5c53f0aa1 0x5942084211842a 0x1046698809e842b) (w 0x16aa2a8c53f151d 0xccc1c8455582ca 0x14de29b870c8723 0x3da089c1ef0225)) (q (w 0x14c432640f78cbe 0x1ef41ee84cc83df 0x133604f860b0c5a 0x7a124c249003d) (w 0x6b400f424b8496 0x7260e4801e835b 0x7a122c245003d 0x1ac00f42438486))) (q (q (w 0x196032801e80d7 0x7a0e7c1cf003d 0x75c00f41bf837e 0x7e0ed801e83af) (w 0xd5c1ad893f0861 0x6ae3a381ab06a2 0x38aa0edc6710a35 0x181446a4431835e)) (q (w 0x10140ed458f829e 0x163c0a78301060e 0x76e6d08754829f 0x50a180c1c30e59) (w 0x101406a430781fe 0x101449f8032880b 0xce1ab835b06a2 0xd4622189b70369)))) (q (q (q (w 0x6ac0a7887d0e51 0xcc03788d4829f 0x6ae4c5803381d2 0xd5e46a806f01d1) (w 0x76e1ab803303b5 0x76a088c1111051 0x101626c835b9aea 0x20c22c7c2811169)) (q (w 0x9140f445ab9692 0x1de408e42458496 0x37c20c411d8f96 0x131c73081530bde) (w 0x110c71b40df82fe 0x19c0e7835a82a7 0xc3c30b41cf89b2 0x12c436f435b88a2))) (q (q (w 0x18d632f8b748c5b 0x1a9a326c56507b1 0x90c646466f8b2a 0x1a9e0e182748d0b) (w 0x374064873706ad 0x2c402380ac8d73 0x40403381da808f 0x204404c8800815b)) (q (w 0x1c8405f81da8dbf 0x34fc161470d96ae 0x402161c3e70142 0x35c4234471189ea) (w 0x34fc234c413082a 0x1ca614080d48e43 0x9ec2e382490e65 0x65c0e681c30342))))))) (q (q (q (q (q (q (w 0x73c0808bcd01aa 0x109c48381390e8f 0x240410f8827055a 0x1d2e48486050946) (w 0x1182055c3cd0155 0x97c12243cd8b26 0x1d4613c801f08c3 0x1baa3aacd071799)) (q (w 0x1dc442c46eb865a 0x28457083270906 0x31c06c83568ec3 0x1dc60e786048ecf) (w 0x6ec483842703b1 0x28843b58b99094e 0x20b40d0872f0e6a 0x27c1ee830f197a))) (q (q (w 0x1de618189010ee2 0x240410f82e10e8d 0x181421389070606 0x1d5457487e2843f) (w 0x1bac21688450e16 0xa9c163821f121a 0x55c0e1882704f6 0x4045e680d5019e)) (q (w 0x1dc429a832d1152 0x109c48383031202 0x87e3bc88e10c0a 0x27f2216c74b1089) (w 0x5741f046eb858e 0x9e4359801e8e8f 0x92c0a146b384f6 0x9840e183568e97)))) (q (q (q (w 0x15e21abc9b5135a 0x14e438c4579861e 0x1d560df809a8e33 0x164c510819906a9) (w 0x30432181da8333 0xa04484435581a2 0x1dc612e88a9043e 0x1dc413c81c31799)) (q (w 0x87c484805711c2 0x87e10f89090a76 0x1ae23b8c1dd0a55 0x2edc47046b984ba) (w 0x9fc10f88050d72 0x1ae610f8805050a 0x24022f5c1dd0bd5 0xa1448486b90606))) (q (q (w 0x324a35cc21f100a 0x924040877980ca 0x1ace35981d88ef7 0x1df613a81fd03ad) (w 0x1dfe167859f13ad 0x25ec2118b330719 0x182c27f8b310c8a 0x15d40d18508871b)) (q (w 0xabc2ba8b130847 0x141c1bb84888a13 0x18542c1802b0c6e 0x2f5c2d3861a8057) (w 0xae2df802b0a0e 0x1cbc5108b550a49 0x17d427e830907fa 0x12261ff85190a3e))))) (q (q (q (q (w 0x164445285d30406 0x12f430d8463176a 0x33b424f84330afa 0x80e3e8802b0b7e) (w 0x6bc0e486630489 0x16441ff84890bba 0x14341bb88a501ee 0x10cc2be820317ae)) (q (w 0xac2df8ced093e 0x1bc2015c53b0fa2 0x13fc1f48e250f4a 0x7260d085c681ef) (w 0x80e58c8d771b69 0x19c26c840503b6 0x4400981da880b 0x10f4624400d801a))) (q (q (w 0x250c5108a8701ee 0x1e8c3d087ab136e 0x4e25888d88023 0x17720cec19d1755) (w 0x118e1ff85810496 0x12260f184e9097d 0x42400e868b03f1 0xfd20fcc1230252)) (q (w 0x19c428f43c38786 0x29ec1fe43f587fe 0x15fc1fa449f936e 0x9403844e99322) (w 0x18f415c881c804b 0x2d02038c433088a 0x9241064575898e 0x10622bfc1af0102)))) (q (q (q (w 0xf6c124881d0096 0xfdc3ec815f0906 0xeec2648c9109b6 0x2294458883b00e2) (w 0x1bbc0f186150502 0x1eac3af87a3136e 0x1624724853b0bfa 0x153430a86ef0aea)) (q (w 0x1a32264c5fb0cf2 0x19e42a684c908fa 0xc9c5c0447d8bf6 0x9e432781bb0832) (w 0x17d42f984fd0772 0x16240d785188833 0x19c26c81aa8993 0x804103814289fb))) (q (q (w 0xcc40d2816a840f 0x2aa40b38e25192e 0x20ec45587d914f6 0x21e414088a51162) (w 0x1bbc26486150aea 0x2a1c3d18943136e 0x14ec2fe87ab0ebe 0xe7c04e80a682d7)) (q (w 0x9240a1801f040a 0x5ac724409d89ea 0x1bbc30a8575013a 0x19e429d841908fa) (w 0x27620180510bf6 0x2294458807107e1 0x78c30a853b0502 0x1bbc2c4815702d7)))))) (q (q (q (q (q (w 0x153472485fb0cf2 0x5ac33c42058bf6 0x392437782070bf6 0x2742028157040a) (w 0x5ae0e78100813b 0x274102c28107a9 0x2762fd86790a76 0x5d611181750a55)) (q (w 0xd52056c0d10159 0x1942e3409d813a 0x58c64842078386 0x27604e8e5a87ab) (w 0x5d20b0c2bd02c1 0x2762fd8679013a 0x3244241843309c9 0x22c41dd853b0bae))) (q (q (w 0x2041cf8bd6857b 0x1f6423c84f50492 0x55c0af8167103a 0x78c007883b057a) (w 0xb8c170828103ca 0x392404e86ef03c6 0x38c2007c53b040a 0x81c39641e5898e)) (q (w 0x924065804b18b6 0x1a9440e87d90906 0x1d7c0ab815f02ce 0x22ac3d58c91035e) (w 0x110c34384ef0776 0x22d445288b11076 0x14ec37781e50502 0x3e724800f013a)))) (q (q (q (w 0xa04025c3831149 0x87c47841e58a76 0x3e00781e4840b 0x145c0b0868d0c75) (w 0x3c1aa42bd8c2a 0x131c1708226801f 0xb8e0078e5a844f 0xf5215fc2bf0699)) (q (w 0x1fec41d84430776 0x2a445a88a51162 0xe0e27c82bd0a76 0xa6c2ed8b7d104d) (w 0x242c41e89010d1a 0x190c1c188e1120e 0x3c17182bd0a76 0xa041aa400f813a))) (q (q (w 0x26dc18483fc813b 0x27405442e38886 0x2f5c1938c4a8707 0x2f0407b83610d9a) (w 0x16fc0158a7b1156 0x3c2d786230cbe 0x26dc29d804b1142 0x1e8451087a31286)) (q (w 0x229427787ab150e 0xb8c28f402b8706 0x1bbc1ff8581035e 0x1e8c00783511156) (w 0x229401588b509de 0x39241aa400f8706 0x3e00788a90152 0x13941d184330f85))))) (q (q (q (q (w 0x22d4259866108da 0x1e8c4db82810eda 0xae00785fb09de 0x4041ed8b071ccd) (w 0x13f43d189b70826 0x1db425983c509de 0x3c2fd802b0502 0xd54054402b9cb6)) (q (w 0x24c1cd404b8056 0x24e02380af0106 0x176a15ec6610579 0x22d45be881d0c86) (w 0x22aa171c53b057a 0xaf445a883d0d1a 0x12c45882e30536 0x2292015c02b001e))) (q (q (w 0x2294054802b013a 0x6ec5b9402b8056 0x27608c800c8097 0x35fa15ec5830019) (w 0x105c1e182e38bee 0xd5633383518826 0xb8a1cdc0970019 0xd4420984170b7e)) (q (w 0x1db401584b30cce 0xb8e1c1800f0bf6 0x17ec3b682830a65 0xa6c346849e86a3) (w 0x7742448b7d08a2 0x13bc3d1853b0506 0x1fec1a888b5048e 0xe0c452876d05c6)))) (q (q (q (w 0x3e2fd800f0056 0x672015c0cb0355 0x28ac00684bd08ce 0x67632f85bf0c6a) (w 0x1d2a171c5890afd 0x15b431741dd83ba 0xd465f484070e4a 0x26dc4a68a9f0259)) (q (w 0x7f42e3412d8886 0x8341bc83d08747 0xde604080b1073e 0x321cfc2051009) (w 0x9c440343c38792 0x9c445543c5901a 0x6de3bc81b68793 0x2e1a1e8c4b30ac5))) (q (q (w 0xf562dc85b70462 0x78c16f8d2714d9 0x196c03a842e87e3 0x17c403ac3f104ee) (w 0x301c0b187fa8833 0xdb61b683aa885f 0x199c00380b90139 0x30141b640078966)) (q (w 0x253422181530d1e 0xa845f8409d8552 0x19403580e88173 0x2a4394800e80cb) (w 0x3a6570800e80d7 0x142c08081570bad 0xdb600787fb0f2e 0x301c1b681630bad)))))))) (q (q (q (q (q (q (w 0x1ac45480e90906 0x1ae00789050c82 0x171a1d5c41904ed 0xa0440e44198372) (w 0x6321800088cf 0xdb2019c0d30065 0xa0c14084b30906 0x130c25e800d0a1a)) (q (w 0xa0445a800f01d2 0xdb40ba800086db 0x33c72d4001801e 0x14ec56e4175801e) (w 0x3a42418281103a 0x301a000c1750002 0x3a432080010502 0x607484b31c92))) (q (q (w 0x15842ec865103fd 0x341f3806b09d2 0x407484c3097a 0x5e42174001801e) (w 0x3a61548aea80d7 0x1cac40e815f1075 0x1254532883a82bf 0x42eb88b7116a)) (q (w 0x22c20bac28109a6 0x5d414088a5033e 0x106020886682eb 0x2e5a0cfc44508cd) (w 0x208c108823b1222 0x67c28288a516ce 0x25945108e4d0922 0x1ea43c9828b0f42)))) (q (q (q (w 0xeec648828d0bfa 0x10be73888ee86db 0xbe424180351789 0x20bc222867d06ea) (w 0xfb41ac88e9125e 0x1eac3af87a3136e 0x17f43d487930516 0x106c000836d0002)) (q (w 0x1d220bac00502ea 0x39321acc0bf0196 0x164c020436d8002 0x1063d487930776) (w 0x120c1c284430882 0x32442fe836d083a 0x143ee828d0776 0x106e14088b087db))) (q (q (w 0x5d60ba800d07da 0xfb60658d49029d 0x1020bac28302e9 0x110c24185fd06c2) (w 0x124424383bb1922 0x5d41b68005051a 0xa0c20d8281114a 0x2fc1f6800c8083)) (q (w 0x120c41d88b514ca 0x22aa0bac4950886 0x8340d081af07f6 0xae4290824b010e) (w 0x22d40ba8583044a 0x120c2fe87a31076 0xa0424a84431cbe 0x2fc43840879922))))) (q (q (q (q (w 0x20ec3ec84f50416 0x21c1de83ad0502 0xdb40208e59092a 0x5d61ff81b8810f) (w 0x53c18082070ea2 0x6e610584f5017e 0x82c058807f0102 0xeb43ec84f50316)) (q (w 0x17f43d5875f09c2 0x13841de82810ff6 0x1eac3af8041010e 0xe6c057407f8bfa) (w 0x1fe03f87dc810f 0x21e0c08d6d010d 0x207203fc28300fd 0x67c271420d888a))) (q (q (w 0x67e2fe87ab0ebe 0x2bc1ed80971789 0x29cc27a820b030a 0x26dc40e87d91076) (w 0x1fec24a84830f46 0x135417c80350502 0x26dc0cf83ad077a 0xdb424885fd0f46)) (q (w 0x100c028804100fe 0x10433e84668083 0x1fc2fe87ab0ebe 0x32020c7dd0506) (w 0x82c6b68087078e 0x9dc130802a80ff 0xd40a7402b84b6 0x21e05f80cb05f2)))) (q (q (q (w 0x2594510869d1161 0x17f402084d70f42 0x6e204bc36d0502 0xac3ec8b0f0196) (w 0x53e000883b02ce 0xb7450589411645 0x22d401582fb058e 0x25943d189b7029e)) (q (w 0xa041b685fd0f42 0x110c02084d70866 0x1440434097812e 0xdd43d189b70806) (w 0xdb42fe87ab0ebe 0xa0c14087fb012e 0x20412481b6810f 0x5ec42087df1cba))) (q (q (w 0xac452815702d2 0xa0c04380411002 0x20d40b988b6810f 0x26dc13740978002) (w 0x135c24185fd0f46 0x1bac4a0414f8082 0x2c401483f701ca 0x1f64458820b09ea)) (q (w 0x1e844b287a3136e 0x136c1dd83bd075a 0x1eac3af8157041a 0x25c140814f0bfa) (w 0xa043fd8041010e 0xa604380411582 0xa441181731149 0xa629d8041010e)))))) (q (q (q (q (q (w 0x10659882d313e9 0x74c03a858b0229 0x1bbc0f186150d8a 0x6840c5837880eb) (w 0x8c411e83fb0fd6 0x29144d1875900aa 0xeec26984930b62 0x1c42043c169061e)) (q (w 0x25e11e87eb0316 0x20b40d2803d1551 0x1c144db83fb1486 0xeec04382f50e06) (w 0x279201ec169061e 0x21e1dd87590f1e 0x203c01e826b07f5 0x5a404b808704fe))) (q (q (w 0xb1c170880f109e 0x29e403a80b3122a 0x134c30a86ef0582 0xf613f84410866) (w 0x70c1298b0f0831 0x5fc065835904b6 0x181427e816b0316 0x24cc409830310c6)) (q (w 0x24ac16080b280eb 0x10cc03a803d0dde 0xf613f840300a2 0x6ac0e18a270e41) (w 0x24d440888630196 0x110c13f803d1262 0x307460783aa807b 0x16641644087926a)))) (q (q (q (w 0x159436c89f518be 0xae40f4863d03d6 0x9ec2f8825f037e 0xb3c16582c704ee) (w 0x2c624883a0812f 0x2f4c3d88d4906e1 0xac16e82d708f2 0x13f408040cb94ca)) (q (w 0x59e431817f029f 0xc9c0cfc1bb1bc1 0x2c2c3c6819904ce 0x191c14841998b26) (w 0xea43e682c10102 0x184c12b89110302 0x8f417882bf0f9e 0x164c6b584830332))) (q (q (w 0x14201805102ce 0x6661dd80b104fe 0x5ac3c68d5f0fa5 0x1fcc30285930382) (w 0xbcc2c98a24834b 0x10cc0d2819909ae 0x9fc2208435023e 0x696058859a8333)) (q (w 0x5a46b582a5053a 0x10d40cc84950112 0x1420180510882 0x25a0ccc3bb04fe) (w 0x10d4219819905de 0x1420180510882 0x35aa04bc3bb04fe 0xa9414e82d1034a))))) (q (q (q (w 0x213c24a808902d2 0x25c40786770196 0x110421a84d30776 0xf4320840300a2) (w 0x35aa04bc27f000a 0xa9414e88791662 0xb4404481690316 0x1814426816b092a)) (q (w 0x25c495880d02ce 0x10d401e827f000a 0x13d469940978882 0x6960c0807e8333) (w 0x213c27a8a6500fd 0x55c0bd81690fd6 0x6de163802a80ff 0x12441d7859d1ad5))) (q (q (w 0x74e2f8863c8373 0x74c13c81c306e1 0xb7472e82b90b0a 0xb8c51c402b8056) (w 0x1fac1fd89150afa 0x83c6b587c5077a 0xa746e98b310082 0x22414d826b054a)) (q (w 0x300c015884f092a 0x9fc40781b70372 0x67449988d3123e 0x10d422080971a0a) (w 0x418866 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114521721),(1,85772108619829),(2,548888),(3,1148557009375469783),(4,4362502177),(6,14631420108),(7,17114497145),(8,62642384597485017915584789754478608413),(9,9445818456959310553295),(10,1139543211977056444),(12,16979255381),(15,127555161342088),(16,1121521665903853652),(17,15385039450175134900229),(18,83572548509830),(19,116561924366473),(20,968390476238168117),(21,5132063720829256081207507203063861),(22,108313439338637),(25,117108257210502),(27,4612140935321771155488),(29,500914421603254816873823384153383686692873),(30,326706798431137949473748033444739226804277),(31,37480722248663321505382449),(32,344401481511011889457410537573545853493280),(33,3911029531088892821543),(34,124824173590529663033212935),(35,7674638256168252833927),(36,1148549861341847756),(37,1612380483202383959),(38,1878069771674361941),(40,876630),(41,8412431456273702166628),(43,66527433515093),(48,84121632800820),(50,131951194415241),(51,10268778631),(53,67405547228083690699759641),(54,4686022487209253806111),(55,2040049),(56,626473226449775215881002590272),(57,1603343596999450660),(58,628946083438957143513127886872),(63,42041866001031754586172371884197814305),(67,9298239995266139652126),(68,4685909879624235917343),(70,708140088780875086135868735505),(73,4868318109604165922084120947654791),(75,344405636524970086730178915594238870167605),(76,139102516093015),(77,11678351519),(78,69288544858817991858380675735959748652),(79,8322211925),(80,14430150854),(82,2515281262251981731506388558430236),(84,10201538625),(85,72845344589564887233036424),(86,87971199074356),(88,38387564173818284277743648),(89,1148557009912299708),(90,12101532530699741110277),(91,15827698255900247826451),(92,1711436584052023349),(93,4169401057653117149206),(94,38388006895683748143300637),(96,10268860468),(98,10537295924),(100,14295392308),(101,5192923331156039663166961908383797),(102,10537345076),(104,10268745780),(106,14295441460),(107,10537181236),(109,14295474228),(110,14295277620),(111,77077876405966374633185433),(112,4686036006804832878640),(113,9150598490336890331256),(114,954848892708487221),(115,14647012049144898576388),(116,85770296074293),(119,69826572435543),(122,117658012811350),(123,3992318007128340082009273610316534004241170498),(125,3837314627233110327321),(133,9408825870374541697177),(134,1135023664799686749),(136,125354191388700),(137,18112881625602677411431079099828224049),(138,9408956492909435781240),(139,3837359667078278709280),(140,1139543211977195725),(141,4868370107317572902643869789921426),(142,15790984946377439297606),(144,37782510914157413711216669),(146,138552828133500),(147,1589839394113216572),(149,1080933736067555392),(150,1878069770600489020),(152,12101532542244747419653),(153,131955690807430),(154,572010484829167648),(157,2576145826757548934032338295726142),(158,37782916796576829731733536),(161,127555161325704),(164,38386973855493774584840214),(166,17114554583),(167,87971199074357),(168,67102393593621030745907342),(169,114852565035850290759737397),(170,4612122917624860950560),(172,124825428239378390542655497),(173,47189744013587044282383003897085272081),(175,86871888371745),(176,16979959860),(179,968361341596409909),(181,15637676185),(186,8892380076810255237173),(196,279805884528888647934802255904),(199,4612194980717128065053),(201,106691540945158952922062857),(204,87421711753361),(205,4685981957011764920358),(206,1148557009375387805),(207,122060220710951),(210,8892312515668482334856),(211,4685981949313237065745),(212,1315106069726666756),(213,80273342496821),(214,11611185285),(215,15369347237),(216,132501352685592),(217,15369281669),(218,186923755470933),(219,86321930952757),(220,572010484292108320),(222,12101960390808699674692),(223,1433767),(224,15237978948630546808894),(225,1368199),(226,97868280225927),(227,4685909891720541683777),(228,96768164429861),(229,139649050722388),(230,4612194980714644938788),(231,15637618825),(232,1008893188150665249),(233,1139540462862303411),(234,10268770337),(235,127555161342116),(236,127554490237064),(237,9798992004),(238,1085495065156059188),(239,945897415875457571913424764975),(240,1585320401322909713),(242,117661972242485),(243,702640713217089569),(244,12483674284),(246,111234310058350045987381293),(247,572025879736918081),(248,3969679664935341329451999059053977205815590958),(250,1585320401457127441),(251,122060220711102),(252,25942869597531857995722190438660580717535099592720),(253,1031448572636569773),(254,12819341489),(255,1556532),(257,14429773971),(258,123159664861280),(259,96768030285959),(260,10201538584),(261,16174686353),(264,14094924830806664159279),(266,96718751551107552250159121),(267,1612345845901418543),(270,1860056472072495191),(271,123155570753623),(272,209463743840341),(273,1433652),(275,1153061708447277215),(276,1860056472676393022),(277,12987070831176628543513),(278,16108085391),(283,126035128822244115048996883),(289,11879702673),(290,16174760113),(291,1148550411231879340),(292,11879686289),(293,16174686381),(294,1117010369560412188),(295,12751806599),(296,4612194978516762591264),(297,9372026958370261155984),(300,4612231011162609066013),(301,1556615),(302,1466420),(305,4237311749177297981555786200275051154778791982),(306,56494339993990114379708428226505752606),(307,15237582624166152486950),(308,1612358493171105879),(312,7932662963777714266197),(313,103366039732276),(324,1720444884026368059),(325,1657456611449176161),(327,38388006850641155940950047),(330,122060220776595),(331,138546787024920),(332,138555177050236),(335,38091780373336809698458905916082491790810849591340),(337,2576175538224595739459112669642781),(341,1144053407936053374),(346,103915527053364),(347,32038895686787773401235486),(348,139100905914525),(349,125905692500020),(350,1139543212782469326),(351,2292174755704676234238833057022001),(353,14430150846),(354,138551150108828),(356,279807698323500492044639010848),(358,14020088496555383365692),(362,136903425425432),(365,140200551743647),(372,13245334270803194978369),(373,1612350795784314959),(379,7646782895130054720405976321114141),(382,4686035998008135917599),(383,38387564173825980926246944),(384,91819019894848),(385,2040037),(386,116008275722372),(387,1044931881580372121),(390,55531511914532),(394,4270762865479570434237802202949266403081297969),(395,1139547610224033888),(396,1080995317242536077),(398,72846340952475784269037701),(399,1787965337627672585),(400,116561924366468),(401,125358017388676),(402,15053034108739421585474),(404,138555176222816),(407,963836296726847541),(410,111225344864161882050142253),(411,4686036006804832960577),(412,309517654655852342440909897788),(413,208915598762037),(414,1715931938416271441),(415,9371954918371362455710),(419,99142764362333279951896615),(420,563012082606972957),(421,12839492374438441811996),(422,15053020595190753755202),(423,1008927826794635420),(424,8032775075259019681438149892390972),(425,337595835146166118671682414379361093779485),(426,631425591254523737340942909593),(427,140198403932280),(429,37782916828106975261196317),(430,279807395833728110513388732462),(431,4685981960860525428784),(433,314470019017617724776135262239),(434,1477237858623922246),(435,4686036011203080855622),(437,2150173131189928875084353894891550),(440,1116979029519417464),(444,39881383598817348051967330852317307016),(445,186923486994517),(446,76775681921120307311411374),(447,131957436039346),(448,549486988999696413),(449,991297),(451,4612122919274396909628),(453,1148557009912316124),(454,4259929638372809800673721810122877106903269420),(455,3579051200253008551965),(456,1860056473481699407),(458,9482747919471479267353),(459,124825649582289029129879566),(460,572004987136647197),(462,15348200035464847679556),(463,123159664394264),(465,860291443818004616),(466,38387453493361539474243616),(467,14020088508101261893661),(469,1148549861274738878),(476,1859774),(480,12987016787981905403921),(481,1085491219885859022),(482,594280135561485133378992381976),(484,68916704380997640403984448),(485,139104932773974),(486,1860104852127752296),(488,140202833797286),(490,7464322918785112699623181562773608),(491,37480722248663321169739820),(492,13577312604388730609681),(496,3210116303932994347037),(497,1139542661952872654),(500,195720318328917),(501,4686036006804833157180),(504,140204511576239),(506,1085497267937902644),(509,1878058225996832804),(511,16175145189),(514,14429659273),(515,1711436583985127484),(516,15237519568823097417807),(517,12618144951404268347417),(518,1535789601179435076),(519,1860148281293389911),(520,3579091736499086393382),(524,68915265746658213221138485),(527,1612349146718167078),(529,107599010100150317097590829),(530,37783101282031964531466293),(531,16712081641),(532,4169459612147069132845),(533,186922815889437),(534,5172569110449905576721662220173377),(535,9371900838335818244189),(536,1085495068914647213),(539,13023910279977951084612),(540,314474552489441279634735104029),(548,1148538315798208669),(554,954848891298807869),(555,6653432572926306143540192748372038),(556,495451490656903250),(557,1139534965237276850),(558,38387564191840378764664863),(559,115465624610297608680570963),(560,16174702769),(561,1153054011127627949),(562,38387453493361539474432032),(564,1148554808607260878),(567,277331515718263861816842534956),(568,139648178307125),(569,1153060607929049303),(570,1139532216055480455),(573,12617556020),(575,1860202157363150935),(576,1022575346974888866813080494109),(588,314470925601171357020625043473),(593,16712016101),(594,1049436581390450841),(595,1603350194404761668),(596,2555846082063747991168796903096350),(598,1878054376632369229),(599,1945623764675502140),(603,487305120910400206566956807824181626880044),(604,4612068857383210950668),(607,12617809972),(608,841831266974903526348243910660),(612,1139538264443338925),(613,563012082607030357),(614,4685909891720541544477),(616,1148557009375166637),(620,10268778629),(623,9408960996509063200903),(627,1135032458544029763),(630,1144037465621373086),(631,3080313),(634,10268844169),(636,17114062900),(637,1693478818444943444),(638,84122438541365),(640,12618689956780719194134),(643,139100905914420),(644,37783433336941040000999469),(645,118211795296391),(646,1148557009375371469),(647,954846692007116865),(648,140754602959007),(649,136903425990740),(659,37783470270965980770877486),(662,4169401061505098842134),(667,69827109462110),(673,4169378539658537467972),(674,136905372770529),(675,131951596798005),(676,3726679202636423757841),(677,4612194980717195272240),(679,116553870123033),(680,37783101282035265012547652),(681,116558702633013),(682,314474553079737081747573301265),(683,633902378470248619524872175669),(684,139105066647604),(686,31435650370187810604105759),(687,38387896287276902206029894),(688,1868003),(689,14899929254),(696,61146779985817826670059413572824809516),(699,123709488275615),(700,4612194980716322758673),(701,16712081633),(707,954846689523933237),(710,1080994217999302828),(711,138546787590197),(721,1359924),(724,684620814129266712),(725,5760818392849094546946794960715807),(726,3579082729299630096415),(735,1148557009375387855),(736,279807698175895012607363776544),(738,38386973832971928358608918),(739,96768164659336),(741,1148557009375445212),(742,1477242806023618628),(743,1531277205324841037),(744,4169401061505434837074),(745,860291444220592181),(746,116556353404953),(749,131951932522548),(753,14430126217),(754,1139497575264215070),(756,4612100396326377136164),(757,11074265140),(764,117655865049141),(771,16711950460),(779,309517654655852345189688967228),(780,15101288663),(782,1022615853111144878013015441430),(783,4612122919273859915805),(784,136349643374645),(787,4612235510914549817373),(788,7748194943146652653865704089813023),(790,9150598493086072537208),(792,38387896215219308503482400),(793,1697926884346044447),(799,69826572460119),(801,1105972),(804,1139528367697231896),(805,1585329197751713884),(806,13577871053491303620625),(809,5645316242631341547550),(810,1153061709118554284),(811,4685909879623765975069),(820,1153061709319733421),(821,116556286296088),(823,1657386792527921231),(824,15369281588),(829,1751936540138848260),(831,1769950938648330244),(832,1787965337157812228),(833,85765463965721),(834,7674633752569565028492),(835,563012082607071317),(836,1842008532686258180),(838,15369470004),(839,15385147560759206117436),(840,1139547059529613432),(841,4686022496005951045702),(842,10884056434532395089986),(843,3547445),(844,12685107378),(845,50583374045206),(848,2576145823432560167699193543262239),(849,262463237744553761983627837444),(851,12752142471),(852,314474552378630200908149293088),(853,65893467737977604552229006),(855,31435023104301719850500104),(856,69826572378143),(857,15570616456),(858,911232072313303401007453700143),(859,3416349),(860,123151745474625),(861,3547421),(862,3547423),(863,3350817),(865,3252517),(867,1153061706769506511),(869,3252519),(871,1148557009375322301),(872,126035017979635242799374362),(873,14352044320389790793794),(874,1783483730447679532),(875,12544394014352481099854),(876,14905541226988472623148),(877,1842030525603495980),(878,4169401056556021719069),(879,5608368711287790272536),(881,7748766936429693773439134784520277),(882,14942340130748496445506),(884,3416373),(886,3910970977696532979718),(887,2089132),(889,3252537),(890,126035018123768025208995866),(891,1144031413609152540),(892,9372062999807838265438),(893,314473646385444452012183388222),(894,1116971880478351369),(895,3925104038989091344091778979019548262719127584),(901,3547457),(902,118208238690457),(903,633901773896658352168087757010),(904,10738671761),(905,3318109),(908,4686036006802752520230),(909,3481929),(910,309522188459762320574771576876),(911,487301963811341294162298470793951178145815),(913,37783433305404295186980889),(914,14610298737421724516418),(915,117655865049153),(917,711654509541597217),(920,38388006873161902521286687),(921,17114325164),(923,1458311),(925,9335169515514951745656),(927,1711437685778645084),(929,3514711),(930,1556655),(931,3210116310531473399837),(934,1148557008301686999),(935,1657456611449176144),(936,132506721763464),(937,188022327492630),(938,11544092831),(943,3514721),(944,7933059288242309603390),(947,117108525547640),(948,3449189),(949,3481957),(950,136353804877888),(951,14020097521898996146268),(952,17114112052),(954,3449191),(955,3481959),(956,6493974577307047788679),(957,6383294112865595826311),(958,1044939029345517732),(959,1720444885033033775),(960,9335137998564702724284),(969,3481969),(970,34156213156237184156049425),(971,14430150790),(973,31435650401707508222795784),(975,1477237857751523396),(979,123151745196057),(983,1134992872366907445),(986,16106987584),(1001,725163654659670032),(1002,120960574963845),(1005,67103315809226976193020038),(1023,1585335794821341216),(1029,1612356293946572838),(1035,14698602655),(1046,186923755413586),(1060,14027382918),(1061,15237582624166152749094),(1067,140202162692303),(1070,13577366650332836798481),(1073,1761427),(1074,15385147564608570695757),(1075,500916249433740747871160036878566971506754),(1076,3579051200253008257049),(1079,614061785501068231806011580424),(1081,1860077914092970097),(1083,53199193144132843315757192),(1087,196820165476431),(1088,3579091739247865626692),(1090,9187564039927511089359),(1099,1860056472072470615),(1105,578500629091714717540809447373010123718722),(1111,572025880273756247),(1119,1144039658134085701),(1121,1144039658134380649),(1123,1026937271394050132),(1124,881501563393400308432514744324),(1125,8855464092651978825812),(1139,1711436585126076507),(1147,188025011920983),(1154,140202833797333),(1160,1720444884026400827),(1166,15089828501747556081668),(1170,1711436585125765173),(1172,1720444885033427038),(1179,188022797295698),(1182,14021056788619625930829),(1185,3416421),(1186,279807698323500494243930701892),(1188,3383639),(1189,508960090515759171),(1190,3416445),(1191,3121505),(1192,1144052860529279200),(1196,30225580658762184805892100),(1197,1720444884832100414),(1201,186923151450197),(1202,3383679),(1205,3121521),(1206,69219231389185426411004063),(1208,1148557009912430812),(1209,1715941285406056510),(1212,123705729687688),(1213,1612349146718314566),(1216,1157565308677881920),(1220,15200626083974682779665),(1223,38387896287278551943217184),(1224,1031444175731146949),(1226,140204444549345),(1228,5940558740996733272117),(1229,1855536379099480096),(1230,140202162692255),(1232,314470926191642827008533602352),(1238,17114120351),(1239,17114800369),(1242,17114218655),(1243,3416405),(1245,128101158518848),(1246,1873550777474744352),(1247,3579060210201847398429),(1248,1855536378965262368),(1249,29319919527919614859722784),(1253,3449173),(1254,136355548954729),(1255,131949516365888),(1257,1458239),(1258,389300641935232441916208542080267184160785),(1261,8120885333),(1268,4686036006804832895024),(1269,3023207),(1270,125352446599232),(1274,262470492037476332793191841836),(1284,2924885),(1289,3579082728199984545824),(1290,3514709),(1292,725165861937872960),(1296,3383655),(1297,1607842248153153574),(1299,1728678),(1302,4612231011163079073852),(1303,14020097521897922011165),(1308,9335115471767049961629),(1311,3137879),(1312,13577312605488242360365),(1313,3449161),(1314,31435650401713008196976648),(1315,31435650392705809076453384),(1316,31435650401713008331194376),(1318,1896072623096905736),(1323,1148549861475606681),(1326,37783433305410893599178784),(1327,11990861078954968186946),(1335,104463805612056),(1338,1711437685778513980),(1341,125350030385216),(1343,1585329197751697440),(1345,1153061709319880894),(1346,14020088513050473668653),(1347,3514697),(1349,1531279404817883218),(1355,12101573076292473503812),(1356,9445872513899338244253),(1357,1044961022799675556),(1366,1157565308677881968),(1372,1932101420115869764),(1375,3579082729299630088217),(1376,85768416796697),(1377,1153061709319880876),(1378,309519165997544756919495245870),(1380,1148555359906676895),(1383,38386973864499874327928857),(1389,87421443252360),(1392,14899929301),(1393,14020088513050473570349),(1394,314474552120375782775898505247),(1396,96718234826099057001496593),(1399,38388006967749042185682992),(1400,8302025743298712887456),(1406,1612349146718167110),(1410,1720444884832100446),(1411,1531292598487629853),(1415,139650795937950),(1420,14430027923),(1428,9335169517714511872120),(1429,4686035991410395021341),(1431,13356122247),(1435,34156249986663390040768556),(1437,10883889788148015767558),(1440,9408965509455008759967),(1441,1121528257067221088),(1445,55531176370198),(1446,9445818456958974943392),(1448,14020088513050473963580),(1451,10738671749),(1452,4686036011203080978492),(1455,4686036011203080994878),(1458,9445872513900143747260),(1459,1080980467325198420),(1461,131955757547591),(1463,140202833797318),(1468,123709488251017),(1469,1612349146718314534),(1470,4612231011162609123357),(1473,1359935),(1484,196819360079910),(1492,14093884498192089227295),(1495,1135032458745126981),(1502,15385052987366054699085),(1503,4685909893919564873760),(1505,12987079838376621506589),(1514,1008889885857685557),(1518,1116976278525190197),(1522,109413353537668),(1524,119688268305299409180672066),(1526,14020097521898996146236),(1529,1711436584052023325),(1531,209463743799381),(1532,307042983687519092713074475052),(1533,14093884491595019460639),(1538,1711436584052072507),(1540,1612345847981678639),(1541,1711436585125814331),(1542,1153061709319692447),(1544,1603340847951945796),(1545,1117009815844880412),(1559,137454256013490),(1569,1612358493171130455),(1578,14899929159),(1583,122408425186410819356295234),(1584,119688342092277903713206338),(1587,1004420928095117376),(1589,111225787599528250737033264),(1592,12987070831177568526368),(1602,9445881521099331322062),(1604,188022327025683),(1608,4464580493531446640672),(1612,13134644787616005505101),(1613,1080947480969355317),(1615,37783101282034714921107488),(1624,120960709206212),(1627,14020088513050138124341),(1630,55531042127908),(1631,38388006967749042185666640),(1634,16980582625),(1636,4686036006804832895036),(1637,17114800353),(1639,25233924197),(1644,37782510954692559136620573),(1646,563016479579537437),(1649,14430126214),(1654,1148557009375502556),(1656,2039913),(1661,38388006895683748747452445),(1666,16980582641),(1667,87421443252359),(1668,14430027942),(1671,34155991763780351859884040),(1673,279807698175895011507852148768),(1674,36573843403010710727557149),(1677,14315015698960621871108),(1681,12986944724889504325663),(1682,11946811551),(1685,1139534415078768836),(1687,140204444623077),(1689,87421711753352),(1691,3837377678728411791385),(1692,1612349146718290007),(1693,1026904284635602997),(1695,14430126287),(1698,12986944727638753157151),(1699,1013432526134894726),(1700,122060220784775),(1704,16846143703),(1705,17114833145),(1707,1148557009039925461),(1709,1153061706366836926),(1711,13577312605488242237457),(1716,69826572320835),(1717,38387453493361538668937248),(1720,13826056359),(1722,1360019),(1724,123709487734921),(1728,14430126258),(1729,1004407730935636104),(1747,1144031963700273247),(1748,13577312602188096593959),(1754,14899929235),(1755,1153060608667254963),(1759,119687567288493311217205314),(1760,1143997876692066357),(1764,1720444885033427006),(1770,17614238568164229386743457245607403566),(1771,14020088513048594620445),(1772,1860056471401324606),(1775,1153061709118447775),(1777,118211594215559),(1778,1860043827017605158),(1788,38387896287278551003291673),(1803,138546787590169),(1809,1878056576125411410),(1816,140754602934431),(1819,14020088505352482988085),(1821,1612386531254509638),(1824,4686035991410395062301),(1828,123153423269941),(1829,725166961448943632),(1837,10201538613),(1838,12819202207),(1842,1013398437381013534),(1843,1013398437112578076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720984 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe0bc807f101d 0x10604b8d050082 0x213c0dc8dd50111 0x9fc407802b036e) (w 0x10cc03f88d3123e 0x1322015c19d1266 0x15f431e8a390bda 0x83c29a82b9122a)) (q (w 0x10429784330056 0x24ac29c80408057 0xae0208cf10056 0x1062e5850d0229) (w 0xac47580cf17b9 0x23ba04bcd0500ff 0xbb44d0420d9aa6 0xeec05284910162))) (q (q (w 0x121c308898e814b 0x7da052c3bb014a 0x67c13340b1858e 0x290c1b283270162) (w 0x16dc241878d0f22 0x2394052836f0592 0x2102052c3bb1172 0x5a43ef88010332)) (q (w 0x292058c17b02f2 0x2d9c474811f0c46 0x1fc0588097041a 0x33c64d402b8056) (w 0xc9c5218a96814b 0xeec27084150eb6 0x2b8465883090906 0x354c40940b187ce)))) (q (q (q (w 0x1d82058c0b102f2 0x378c18d88071706 0xc0c191419987ce 0x10dc27041998332) (w 0x9fc0cc419f8776 0x1d9c05280b1019e 0xf9c0678cb10faa 0x10cc03f80970056)) (q (w 0xb0a015c07f19e2 0x13f4209807f9b06 0x195c42783e70186 0x24cc058cbdd012f) (w 0xb0a0fbc8310082 0x2644387820d8c9e 0x18540a684131a7e 0x24cc0a6c3e70802))) (q (q (w 0x23ac41880b103ee 0xac2198831088a 0xe2c25e82bc8163 0x20520fbc5bf12e2) (w 0x402107c15f06c6 0x83e3ca820f1c96 0x70420b87150379 0x83c2418c5f0db2)) (q (w 0x10a41dd830f09fa 0x14c4217859310c6 0x110418188291aa6 0x1114417882b103e) (w 0x162c2e941bd9a0a 0x2cc32e80490aae 0x1fc20e0c9710716 0x19ac22281bd04fe))))) (q (q (q (q (w 0x6f613f802b0162 0x1e5a0e0c1f70381 0x1fc27640038006 0x1fe06184fd0646) (w 0x1f540e080030606 0x6f41f38ae11962 0x134c219802b0162 0x20c4067880e8057)) (q (w 0x110c225827f11d6 0x19d2058c02b1262 0x134c5708603041a 0x110c13f866a837b) (w 0x83617083aa83ef 0xac05881bd03ed 0x125416882fe83ef 0x23b40868169007a))) (q (q (w 0x24b429c83bb037a 0xf601580b103ee 0x214413f81671021 0x6f40fb810d007a) (w 0x2c4037802b0162 0xf637b88128057 0x122058c4c512d9 0x18541c5865d1532)) (q (w 0xf9c30a865d0e1e 0x10a436c87608093 0x243448189070b26 0x1241818cc5062e) (w 0x12466288e08093 0x188c1a587131a0a 0x12608f802b0866 0x326a0b3c6190785)))) (q (q (q (w 0x120c1548d3b07d6 0x6f413f803c837b 0x12c425584b31322 0x47c5708cb117aa) (w 0x354464241bd8652 0x199425984f10d8e 0x1bc0de858683ef 0x6f40678512837b)) (q (w 0x12601584330092 0x1940ed802f06f1 0x60409b8779021e 0x20604082490582) (w 0x62c1e689890fc5 0x218c27e85930202 0x24046a98531121a 0x34144838bd50606))) (q (q (w 0x2f52087ccc50056 0x15e448341378056 0x62c3f18605084e 0x4dc18189010e1a) (w 0x124015810f0652 0x105c5788d708093 0x4de0c184b50ac6 0x1fcc40382d11991)) (q (w 0xaa464d830304fe 0x370209bc57b026e 0x4de2bd813703ee 0x4dc0c68863029d) (w 0x10cc08783290092 0xc2c340498056 0x9ec2648754821f 0x22140b341378772)))))) (q (q (q (q (q (w 0x199425981f709e2 0x6f6662832882cf 0x7bc41441f797aa 0x20d42bd882f0606) (w 0x2f540b381f708a2 0x1240158433021e 0x1d8416382c2821f 0x109c48383031202)) (q (w 0x267421641ef8c0a 0x7be47081ef121a 0x180c06184eb029d 0x7bc289814f95c2) (w 0x20b41ed8ce283df 0x14bc1e6872f0aa6 0x34143028901120e 0xca40e0890d0606))) (q (q (w 0xfcc219882708a2 0x21fc168836a83ef 0x13fc1748cc907d6 0x20ac41a882f1052) (w 0x1ebc228843b089a 0x15ec1818cc50652 0x140f781f702ce 0x100c024810f01f2)) (q (w 0x2f74024c02b0866 0x7be0c6870c821f 0x124087802b1212 0x83e58785d283ef) (w 0x46423980130019 0x36dc13b400d8cda 0x18b400a820f0b06 0x1904006866d096a)))) (q (q (q (w 0x4e0c88710801b 0xa9c00984990fd5 0xb440ae84831256 0x23aa08cc4b5109e) (w 0x3408c822595c2 0x14bc13342579062 0xbc1298701060e 0x1fac163897915d2)) (q (w 0x9dc27e81bb16ae 0x17dc2b18be50026 0x190415384131b6a 0x38a129c4171256) (w 0x5bc27987eb0c32 0x3408c825302ae 0x43c0fb88310866 0x38e01580491212))) (q (q (w 0x1aa41ff82310831 0x2de46b88b0f0ea2 0xb441f386410586 0x57408cc0a1109e) (w 0x12c425a884f01a6 0xa9c01589090906 0x24c422888eb021e 0x1240fb883101c6)) (q (w 0x24c422888eb15c2 0x1240fb883101c6 0x213c1688352821f 0xa9c24184b50c5a) (w 0x23ac0878ae11256 0x20c4071893108a2 0xac024890903ee 0x24c4228822481c7))))) (q (q (q (q (w 0x38c49984b30e9a 0x12448481f71062 0x22d2015c4330056 0x12645288a90886) (w 0x35ac309836f007d 0x37e40b182c90b82 0x2c43da883b0776 0x22c42c984830a06)) (q (w 0xc9c55c811c807f 0xc2424183bb0142 0x2c645585311152 0x22a43fd88b1007e) (w 0xac2198cb115c2 0x130201fc62300de 0xcc402e8759136e 0x67c52284e10656))) (q (q (w 0x26a02ec5390776 0x20ec071ce5d0e8a 0x212458c8064821f 0x2543428779014e) (w 0x2040418a390486 0x5dc41d87d918ce 0x120c02e815702c6 0x20645888ad1152)) (q (w 0x78c20985ef00e1 0x17424a8071821e 0x25142b28441115a 0x164c29c83bb09fe) (w 0x1740b1807080bb 0x13fc4a285650102 0x14e41818a7b1156 0x11043fd84330776)))) (q (q (q (w 0x111440e88b10b26 0x21da02ec8a51152 0x164c37d40718486 0xac01f805c8103) (w 0x129c4dd403f80de 0xc2458287c51286 0x2b8465885ff0906 0x22c402486750c16)) (q (w 0x19040158433116a 0x24b422188e880bb 0x212c021811c8107 0x29e6048042812b) (w 0xfe037803f00b9 0x70405982c10ddd 0x1760158433116e 0xc06384df0355))) (q (q (w 0x1241f38ae10faa 0xac02e8433116e 0x84c04a403f807e 0x1d5c3af86130ad6) (w 0x263c16485c11ad6 0x176298859309c2 0xfc04ac02b1165 0x1fac37e879a807f)) (q (w 0x2d618880b4821f 0x47601f86070129 0x1dcc604833d04c5 0x1341af839d128a) (w 0x22ac53d84ff0ace 0x228445687b50606 0x22dc30588b10b26 0x2294226843b02ce))))))) (q (q (q (q (q (q (w 0x29a0cfc43315c2 0x1a4c5bd8aef124a 0xc0c45585310ace 0x1f1c4a6877515c6) (w 0x67c24189290f8a 0x22c42c9811d0c16 0x59c01588b7115a 0x15ec219803f012a)) (q (w 0x1fa01fc03f012a 0x2b8465887d51aa6 0x112c45288b507ce 0xc0c4548433088a) (w 0x1fe015803f012a 0x754053c49500b9 0x13f41dd8d331076 0x341445b88b110c6))) (q (q (w 0x207406780491aa6 0x22b418188ab00fe 0xfc04a802b1152 0x2074733870c8093) (w 0x3314452829908a2 0xfc04a8049029e 0x239c2b8402b8056 0x1b4c68d8128807f)) (q (w 0x124435d83b5077a 0x2f43df8a5d090e 0x1261588a2f0c16 0x1062df873b0081) (w 0x1e3203fc0c309f9 0xf344e04095879a 0x14e41dd81730056 0x53469f8474823b)))) (q (q (q (w 0x53647583e70f2e 0x14741ed85f51b01 0x26dc2c481af07ee 0xc241878759122a) (w 0x1bbc0a68a1309c6 0x24cc1dd81730056 0x5364958909023a 0x153412481af040d)) (q (w 0x70c08086b3032e 0x23aa0b3c79700ce 0x1bbc11381670242 0x24cc0a689310cf2) (w 0x20c40b98621023a 0x242449583bb1166 0x536263820c823b 0x2562c980950b75))) (q (q (w 0x1e4c0ad85971abd 0x2ba438187070d6e 0x213c6b882c7070a 0x295c5b783d10756) (w 0xac04a89330966 0x14e415388d3123e 0xefc459823d02de 0x24ac31080130fd6)) (q (w 0x24ca04ac831023a 0x254003846b04ae 0x24ca08ec3f30c42 0x22cc04a8041012e) (w 0x1aaa020c6211062 0xb1c3f5827d030a 0x213c67d83bd102e 0x20c40b986570872))))) (q (q (q (q (w 0x2840278de31166 0xf9c02089310906 0x106310879715c2 0x65c12580850155) (w 0x267408a81010dde 0x142c02780411266 0x2543cb8ae10142 0x3042020c9090c42)) (q (w 0x1dac3ac83b50dfe 0x1cd44db8a13022e 0x6d418785350346 0xdf4190404f861a) (w 0x6bc0a1851f09b2 0x4dc16e8e5d0496 0x2452042c57d07fe 0x234c3118085009e))) (q (q (w 0x21649988eb0b5e 0x17a40f9801d0091 0x213c04289310972 0x234c48f89330cae) (w 0x1264758173054e 0x50c1bb84f507a5 0xffc6768463035e 0x1e7a042c65f0496)) (q (w 0xdcc5fc8097875e 0x48c0948c110212 0x1cd435d871b0ed6 0x6d418785350e72) (w 0x30344278085122a 0x234c311865f0b7e 0x1bbc0f589090b5e 0x1a7c21086d2810b)))) (q (q (q (w 0x7435d807d0246 0x12bc1da83af077a 0x48425c85e919b2 0x1bbc0f580851262) (w 0x5cc15388d3123e 0x2424020804911d6 0x188441880951166 0x288c1f4401d8056)) (q (w 0x24542b284ff0a6a 0x9dc1078b650c72 0x17bc2fb83270376 0x34fc20b8563030e) (w 0x3459484b1169a 0x1c08e893311d6 0x7445980950cda 0x46449940078c42))) (q (q (w 0x24140698d3f0906 0x18841f38ae10aee 0xc40d9851a801b 0x34fc6da81db0be6) (w 0x18a2020c4b11a92 0x1f6a024c2d1020e 0x213c25a81870aa6 0x40c03b80790092)) (q (w 0x1aec4b281230252 0xac53a87bf0f66 0x5bc31082a711a6 0xd5203bc8310fd6) (w 0x3403b89330966 0x1fac0b780071262 0x22cc15380950026 0x1e310801d1062)))))) (q (q (q (q (q (w 0x29d2006c6210196 0x3449882a912e6 0x1c310802b036e 0x22cc33b89331256) (w 0x5a424a86a0801b 0x74006884e803b 0xeec01589331166 0xdc2006c9091256)) (q (w 0x13f200ec91f0dae 0x37a03bc101017e 0x1e6003862105c2 0xfdc2ca832b15f9) (w 0x23aa00ec539003a 0x1c310807d819e 0x26dc510801c810b 0x21427187590eae))) (q (q (w 0xac03c884f02d2 0x24ac1dd80070c42 0x3648488b3001a 0x1d642cf84ad13e9) (w 0xa9414e81b90bc2 0x1b45df84dd074a 0x5a424a808905a2 0x1c0678620803b)) (q (w 0x213c0bf870c80db 0xac03688eb003a 0x1c310891f11a6 0x24c200ec8b31266) (w 0x124c1cb406d833a 0x11bc04585a10656 0x26dc2e78a8b013a 0x1d643ab85e10c1a)))) (q (q (q (w 0xef40f08a5d027a 0x1da03cc2a902d2 0x1c310808982fe 0x7ac03c87ea8117) (w 0x1b438686ef0316 0xac045884f010a 0x16bc003862111a6 0x2424006801d1166)) (q (w 0x1e003862103de 0x253405c893d13e9 0x121c451400d936e 0xc3c185875d0922) (w 0x36a411f401d88ca 0x317c5bd85bb0dc2 0x1b62b48a210f26 0x2dec4888da90db5))) (q (q (w 0x28844b28793069a 0x1cbc39a8491090e 0x164c1dd81b51102 0xac43914079861e) (w 0x29040068866810b 0x25943c982110e9e 0x121c187830b1442 0x1d643ab875d0922)) (q (w 0x29fc2328a131a26 0x3629c85930776 0xeec271801d1425 0x22e13f88b0803b) (w 0x100204ac303000d 0x27623b8ae10162 0x14e453f83cd0ead 0x5e404e8ac08157))))) (q (q (q (q (w 0xe541f384d30156 0x2542a786230c06 0x1cd204ec0070056 0x25140d1872f00da) (w 0x13fc18681b51102 0x344558a7b02ee 0xeec2c98d6904fe 0x5e4509400d8a72)) (q (w 0xc0c00688bf116e 0x100c1dd8051013a 0x36045802b000e 0x1c00684d312a1) (w 0x3640cc8400801b 0x1c406876708ee 0x1e2001c00307ce 0x200418789450ad2))) (q (q (w 0x201c27f84290006 0x14e44048005012a 0x204c1dd87fb0b26 0x2544015800d101a) (w 0x1a001c4d3000e 0xfa006c0031aa6 0x250c4a687931932 0x1d643ae82a1055e)) (q (w 0x13fc1dd8a7f193e 0x1ac570403f8ace 0x22d43da88ab007e 0x1ae320827f1142) (w 0x1b645a83c91149 0xac04a806b04fe 0xe2a3800d0006 0x8c43e782070f2d)))) (q (q (q (w 0x1cc635885d0342 0x1ee43dd87690f26 0x159c40087fb1c6e 0x204404a8807078a) (w 0x203429c83bb001a 0x1e9a001c02b0006 0xc6628805198a 0xcf465f400d800e)) (q (w 0x1ae2c985670ede 0x1ce29c88ab116e 0x1e6194830304fe 0x25943f982d11b91) (w 0xaa453a87b30aee 0x1e440288130ff6 0x1e9a04ac5470652 0xc00680951996))) (q (q (w 0x201204ec0070056 0x25404e80ab9996 0x1c0158003001a 0x1ac1818806812b) (w 0xac03c88130a72 0x1c001800d0652 0x26543d340798a8e 0x132c480409d8946)) (q (w 0x132c45540b191c2 0x332c05840b9914a 0x241a04ec0ab013a 0x25403c809d1996) (w 0x1c015800d0652 0x16340e940038006 0xf8c58784ed041e 0x28469f8147165e)))))))) (q (q (q (q (q (q (q (w 0xb0c3cb8ae10202 0x13f418183e7019e 0x1c001800d90c6 0x28844b286e280f3) (w 0x138c3ac8757136e 0x13f4289810102ae 0x20d204ac3bb10c6 0x23bc1878075071e)) (q (w 0xeec04a88b71232 0x14bc18180f90056 0x1d600380030c0a 0x244c0808157009d) (w 0x1e403a892f11d2 0x3e4002802b0c46 0xc43184fd0606 0x13e0038951000e))) (q (q (w 0xc3c1e6872f07f9 0x1ac485800d11c2 0x241c480890d0a72 0xc181802b009e) (w 0x215c234400d800e 0x4b43ac404f87ce 0xaa4080815709c6 0x284a035c91711c6)) (q (w 0x9c4187808702d2 0xeec036806b0a26 0x190443184fd0606 0x1aec0fc406b9aa6) (w 0xc34257861700db 0x62c4268037105e 0x1fa4080814d02ae 0x1c5c3ac809703c2)))) (q (q (q (w 0xaa418785350d1e 0x24b447488b11226 0x14027806b1236 0x218c27e830301f2) (w 0x13c470406b9aa6 0x241c48083290996 0xac0068d5300d6 0x3600180070606)) (q (w 0x246447788bf0849 0x29d41e687b2809f 0x14e403982a9009e 0x20bc0248122809f) (w 0x25e40ab818d109a 0x25943b48c990202 0x1efc3d987b90d76 0x14d427f862b0a12))) (q (q (w 0x22c4489860b0552 0x3e4002804f125e 0xca443184fd0606 0x332c0a78cc509a6) (w 0xc003802b001a 0x147c1be80268007 0x92c2c081af0286 0x1bc001400d83c6)) (q (w 0x12c4394003800e 0x7c2003c5931442 0x1f245a8892503be 0x1ddc3d987650f1a) (w 0x13fc003841d093a 0x159c30580ef1886 0xccc24e855e804f 0xccc24e86928057))))) (q (q (q (q (w 0x28fc49440498c16 0x12e1ee84a10816 0xadc56283b70101 0x266a027c60b13ea) (w 0x192a035c4090766 0x1d62258a2f129e 0x16ec22b859514bd 0x49c2e840798b7a)) (q (w 0xc12040c3bb09b6 0x202031c06300d2 0xca034cb410906 0x2bc04880338186) (w 0x1fac1d6818509ea 0xbd40fa84e10462 0x12346ec87010eae 0x70c01940879266))) (q (q (w 0x21c04ac2c704f6 0x195c266884f11d6 0x24cc4598173054e 0x21e310800311f6) (w 0x22cc19681c700f9 0x188400188fb1266 0x50a03ec0871062 0x2b2408d824b0b86)) (q (w 0x97c2f886ef1c62 0x6fc170827704c2 0x34c4754087935a 0x6b404384830822) (w 0xd5c37781bb09b2 0x1f43108087935a 0x22cc153800311f6 0xf940798b3a812f)))) (q (q (q (w 0x14042e6840f1492 0x123c469832d126e 0x2764a483bb11f6 0x1d5c3ad8a43139a) (w 0x5cc49583bb1a46 0x23ec4598097109e 0x187c4e140ab8006 0x1bba057c1730896)) (q (w 0x2fe32f80b18cd2 0x1b3c2d284d11585 0x2fe32f80bf0e76 0xf8447580af1262) (w 0x5cc03e80ab065a 0x22cc04b884f091e 0x27204bc00311f6 0x348c3ab875b1486))) (q (q (w 0x1a4204ec84f02d2 0x188404b8831019e 0x21c04e40ab8006 0x273405589310552) (w 0x23ec459807d0c42 0x27649583bb0006 0x304a055c4f50349 0x213a065c621012e)) (q (w 0x1f431080870b5a 0x27c154844307ba 0xc47d80cb11d6 0x42c05540879166) (w 0x5a43f5884f05c2 0x20c404e808702f6 0x22cc03e8621012e 0x21e683803280fb)))))) (q (q (q (q (q (w 0x40204bc1a1040d 0x2ae0c3809d80fe 0x23ec49982d10451 0x19346ab40cb8006) (w 0x1c1c3c980cb139a 0x213c459892b0e02 0x188403e89090156 0x24cc33085568197)) (q (w 0x32c5748215058e 0x574153892b08d6 0x22cc055884f1062 0x1f4484862111d6) (w 0xd0c02d89588197 0x1ba452180b704da 0xc2438187050e12 0x17d4163851d15d2))) (q (q (w 0x9e413d820104aa 0x6bc01a81c30b8e 0xa9c377803303d6 0xcb428183bf02ba) (w 0x2b9449989cd11a6 0x1fac11e82a71262 0x23ec49581010322 0x22cc055884f02ba)) (q (w 0xc310807d1212 0x1c2c04a8ae880b7 0x16c48a885d0f32 0x6443f580cb1262) (w 0x574153892b0202 0x22cc055884f1062 0x1f4484862111d6 0x16e31088eb00fe)))) (q (q (q (w 0x242402d818d00ed 0x38da02dc62100fa 0x1ef44e683a7096e 0x183c3978a151442) (w 0xe0458385df0c1a 0xf7449588d308a2 0x23ec02d809f1166 0x8a44c440958006)) (q (w 0x14bc12487eb0b26 0x2de0d781d90b8e 0x2dc48a8bf717d9 0x70c13d82c71cba) (w 0x23ec04f82a906e2 0x21ba05bc6210006 0x23ec05b805509ea 0x1be205bc6210006))) (q (q (w 0x24cc05b884f0942 0xfe205bc00311f6 0x1fac18483bf081a 0x6bc2e3824903f6) (w 0xce2065c8fb07ba 0x32c48a830f0ace 0xdc40e182790bea 0x32e37788fb013e)) (q (w 0x2ba4382832d1499 0x9dc0b283bf058e 0x13f427a82610fd6 0x27c15480cb00aa) (w 0x2dc310800311f6 0x2dc4e68a57109e 0x16c45980951062 0x24ac310807d1212))))) (q (q (q (q (w 0xffc00a832280ab 0x9ec00f8d2b041e 0x34c01981c3144e 0x8c4080818d0156) (w 0x12846ec870105ea 0x23ec05f893305a2 0x2ac42780550006 0x63441882a702ae)) (q (w 0x188403e89090202 0x5d400f40159166 0x2c3c57282310b8e 0x15400188fb1266) (w 0x120200fc84f1166 0x14a410d86ed0c1e 0x9b43738a211a72 0x171c48a81a109fe))) (q (q (w 0x92c12a852f07fe 0x1bbc13c86b303d6 0xcb413d82c7003e 0x34c01980350386) (w 0x15400188fb123e 0xa9c0ab80ab109e 0x2424080818d1062 0x7e459862100fa)) (q (w 0x114c11c86bd13a9 0x12843988ae50f9a 0x24c202dc2d11752 0x27d200ac015003e) (w 0x8e435e808d0da2 0x1f1421f84530466 0x1cc43058ae50f9a 0xaa40b282d11752)))) (q (q (q (w 0x188403f8014803f 0x1fe65e8914802b 0x92c2e381a1035e 0xdc40e1827b1cba) (w 0xa3c1c0884f1062 0x27c1ee88b30c16 0x154196801511d6 0x23600188fb0c42)) (q (w 0x171c1ff81a100fd 0x20c41b881c30d66 0x1bbc427824b0e8e 0x23449986670a22) (w 0x154310807d1212 0x5447583dd1166 0x20c203fc00311f6 0x182c1c0808d86e2))) (q (q (w 0x19c00a88eb013e 0xc47d862100fe 0x213c3a3808c812b 0x25449986670a22) (w 0x54475807f00ce 0x242400188fb1166 0x5602a862100fa 0x156158844b14b9)) (q (w 0x1f6417863f1069 0x1fa43f7863f0fc5 0x18fc406407f8fc2 0x23fc03a8824811b) (w 0x9fc046407591f2 0xc1e584710256 0x1ae4454408d802a 0xc1e5808d012b))))))) (q (q (q (q (q (q (w 0x204497408d802a 0x1f4158844b017a 0x15205bc00300ea 0x182c47c88250776) (w 0x25447840bd891a 0x23f405e8074812b 0x18fc496407591fe 0xc03a848d016e)) (q (w 0xfc1818918817b 0x24bc49a85390896 0x1d403e80bd11b6 0x254201fc0150006) (w 0x87a05fc015011a 0x2fc00180f50c7e 0x14bc44b87568197 0x61403f860503ea))) (q (q (w 0x195c24680cb109a 0x3d410f807d0256 0x32e00a8003017e 0x1c24219875f0781) (w 0x7f4574820103a6 0x9ec2e382c71cba 0x73c01981c304f2 0x24bc0ab819700fe)) (q (w 0x72c30288b7054e 0x3d410f807d0032 0x2fc00180cb0556 0x19fc23f4019802a) (w 0x1d6c52185cd0036 0x292407880f30eae 0x369c429852d09c2 0xeec29c8019030a)))) (q (q (q (w 0x55c065892f065a 0x3d410f80f9000a 0x62200cc003017e 0x183c293856d0226) (w 0x55402a813d0916 0xa9c0c780b70896 0x24d419683bb0a72 0x2f4493892f116e)) (q (w 0x87c002801900fa 0x55c05f80f901ea 0x5b403a40198006 0x64a03ac8251006) (w 0xfa03fcd0f0bbe 0x18fc409403f811a 0x1f401f816d101a 0x254046800300ea))) (q (q (w 0x5ac302403f8006 0x4ac45b4075802a 0x6403a803e80fb 0x646a980148033) (w 0x5b40b987fa807f 0x23618188aa80eb 0x22d4158844b193e 0x8ac03f8084816f)) (q (w 0x14e419683bb02da 0x2cdc35a407f8896 0x28843c9887f158a 0x177c306860f0ade) (w 0x4f412887570eba 0xac422584e300aa 0x23f41dd853902da 0x23e407a88bd1006))))) (q (q (q (q (w 0x228403f40858006 0x149203fc27f116a 0x2cdc51087931b52 0x1d5c3ae848b158a) (w 0x177c307856f0ada 0x55409e84e30102 0x2044158844b00aa 0xcb429c807f000a)) (q (w 0x2142a380750776 0x34c1ab4075807e 0x9b4124809680ff 0x1a5c0cb803304aa) (w 0x1d8c377816b04f2 0x21442ae8d230376 0x181429c83bb00fe 0x6405b82a7002a))) (q (q (w 0x2141dd89bf0a26 0xce00a8075007e 0x44c521879300f1 0x122c3ad875d0ada) (w 0x138c09e855b0c1e 0x327c02a8155015e 0x26fc15380330896 0xeec07c8005016e)) (q (w 0x21403a8539065a 0x1a2019c015007e 0x26d4158844b0be2 0x55c0b9815f116a) (w 0xfc04280190066 0x196c1f8811a8067 0xb842f8825f04c2 0x123c4268055936a)))) (q (q (q (w 0x2dac45880af0906 0x21403a8033125a 0xce01f80190006 0x120c24780551029) (w 0x37943c9803a80ab 0x292427087570eba 0xcb41dd815500d6 0x21c395403b8a72)) (q (w 0x434223803b03ce 0x207407480550102 0x207c41586830fe2 0xcc412882f1066) (w 0x6601f80190006 0x6600c80030129 0x1fba019c003065d 0x23bc4098853010e))) (q (q (w 0xfe00188a68077 0x26ec0398027116d 0x228430283031996 0x22da02ac015115a) (w 0x1ed402a40699996 0x15600a803f0c0e 0x200a035c0191162 0x9fc035407381ea)) (q (w 0x1e6303801480eb 0x12842aa80130fc9 0xcdc40380ab108e 0x302c38e897a80ff) (w 0x2534510842316a2 0x152c3c7878d1286 0x4c3f7823d07b2 0x204c48c84ff0ace)))))) (q (q (q (q (q (w 0x141818ccb00fe 0x2b1203fc539065a 0x14a443f8e370436 0x183c51087bd1a72) (w 0x1cbc50a85df0c1a 0xb54228842b0702 0x54196853900fe 0xc0398005054e)) (q (w 0x1d4035801900f2 0x8c11986a2810b 0x1aa407880f3020e 0x16c00f85090f8a) (w 0x12845d482d102ba 0x2d0c42687e90c16 0xa9c26980ab0026 0x244c27f85351236))) (q (q (w 0x295c497401f8606 0xf743a38e41109a 0x203403c801f11d2 0x1d40028073010a) (w 0x6400a800300d6 0x8e03c8018803f 0x332c41483371069 0xc412832d0606)) (q (w 0x640118015103a 0x23f200cc01f105e 0x1f4454401f8796 0x11dc0584023803e) (w 0x640118981116a 0x27c4528003002a 0x8e0018015003e 0x1c40498319045d)))) (q (q (q (w 0xb6c0a881e90486 0x6043bd80910302 0x1ae13f802280b7 0x11dc08f838b0079) (w 0x18fc296803d8906 0x16dc2c8865480e3 0x187433485650f1a 0xec30a865d12e2)) (q (w 0xeec038816902f6 0x11dc19685390c7e 0x8b4097814a80e3 0x2cc0ab82db1506) (w 0x1d632e84770cd2 0x1d603a80cf03a1 0x17341f2801b0cfd 0x103c52189370d92))) (q (q (w 0xe43ab875b1292 0x14e41968a4909c2 0x1d401d401b8776 0xf400d816902f6) (w 0x27c002863f00e2 0xe7c00a8019003e 0xe6011800300d6 0x5a4247801b0175)) (q (w 0xe4408808910a2 0x640358005073e 0x8c0018015003e 0xe618180208047) (w 0x27c47685130c91 0x1ac00a8003003e 0x33c40640238046 0x8c474806b0077))))) (q (q (q (q (w 0x5400f809f0032 0x8e00a86070006 0xcb402f81770d5d 0x247400b8356807b) (w 0x291c223834d007a 0xcb4011817700be 0x17e0e18132807b 0x112402f805b0265)) (q (w 0xf43ec80c700ca 0x22b403e87b51076 0x121424180191142 0xeec01f848f0916) (w 0x6e00d852c807b 0x58c41d80d906ad 0xf44a5807d0036 0xf64548019007e))) (q (q (w 0x16e19d896b0515 0x14e417589eb0cdd 0x22c13f803c80bf 0x204c0448852807b) (w 0x201c044884680d7 0x3641ab87f280e3 0x123c246806b019e 0xf40018073073e)) (q (w 0x5a400d406b8032 0x33c3fd401b800a 0x1c6181807080eb 0x1a0439e8237166d) (w 0xd449b84590346 0x100409983db039a 0x17c18483130e4a 0x1c427f85670aa2)))) (q (q (q (w 0x14e4219844700b6 0xe1c00d8081065a 0x1d415480050776 0x8c0398019002a) (w 0x1ac001803d073e 0x6c01d80188037 0xee02a801b807a 0x1fc039403d84fe)) (q (w 0xc01d82a9007a 0x6e00d8023002a 0x6400d80a51161 0x1a1c18188f28037) (w 0x8c00a88f111be 0x5201dc01b0006 0x2824416403d811a 0xc01c83dd07d2))) (q (q (w 0x6c01d803d0ace 0x9fc01cc0150046 0x1ef42b781528077 0xdec2f48a150352) (w 0x36fc36184430552 0x150c2e8830b0622 0x16c16a83dd0886 0x5400285390776)) (q (w 0xe7c01180390036 0xe6001803b00e6 0x5400186870041 0xe401185030036) (w 0xe6001803b073e 0xee00d82d50029 0x2d0201ec0391161 0x120c42687d30c12))))))))) (q (q (q (q (q (q (q (q (w 0x24dc6a281e10c56 0x285439e87590f7a 0xaa41ee837b025a 0x47c5b581c7125e) (w 0x23e447480830032 0x241c01e8c9b0006 0xe400d80230c46 0xe600d88a48007)) (q (w 0x19642f88d5b06fd 0x12ec6ef82e109ee 0xa84027403d8cca 0x37242f3821704da) (w 0x1d0c3bb87cb04d2 0x6a448e87530e82 0x3ec3618ae30622 0x2fa41a687b30dce))) (q (q (w 0x182c013802b000e 0x399441d803d116e 0x2284196853907ba 0x9e21d844d0866) (w 0x22da01ec04b00d1 0x128c3978995000e 0x13e29c80b912c6 0xf402788ad004d)) (q (w 0xc01c803f0036 0x6e00a80190046 0x47c3fd8e6700ed 0x6e00d80190006) (w 0x9fc00d40278066 0xd1a01cc03b0067 0x1c6417a82350b6a 0xd4436586e50db2)))) (q (q (q (w 0x5f419d803b8a72 0xd946af83250d7e 0x1e3453a8cb715c6 0x1c38087b30e2a) (w 0x3bc147802b092e 0x134c08f8539065a 0x182c1ee80050552 0x9c01980390b26)) (q (w 0x6401180030036 0x63466588128037 0x332c03b88128047 0x6400180330046) (w 0x22c00dc01b002a 0x9e0ac83448047 0x20340c680771019 0x64001801b0046))) (q (q (w 0x1292001c01500de 0xa00ac1871a4a 0x10c29240198502 0x6fc13a401b8a46) (w 0xce1d882be8047 0xe645b8001114d 0xed422382cd0681 0xfe72d8002807b)) (q (w 0x1b7a027c00f11dd 0x17e40014055813e 0x17e03b803e80b7 0x1a601f80ab1075) (w 0xfa035c09d007d 0x177c38f4071819e 0x28b431589370ea6 0x2074074844b007a))))) (q (q (q (q (w 0x3e4456800500e2 0x1e8c4a6832d007e 0x2a1c3d08a211292 0xf600185fd0f56) (w 0x1c601f8d7509f9 0x153412281c904d9 0x17ec13d86b305b2 0x1c413c82550006)) (q (w 0x1a5c2818b990376 0x17f43d08a210f5a 0x3fc01f40718006 0xc241df85cc80e7) (w 0x17d41ff81fb1162 0xc0413c86b30b8e 0x1bbc06981af0186 0x3a403888ab00e6))) (q (q (w 0x4c3ec806b1432 0x1eac543803d040a 0xfc29d88b70bfa 0x2642c780190006) (w 0xa009c05b0006 0x1a54207403d915e 0x2d643d0843f0722 0xcb42fe84a106ce)) (q (w 0xc45680691cce 0x63407480f9000a 0xc140803f00d6 0xc01e82050a76) (w 0x2642c7803f0026 0xa009c05b0006 0x872009c01303ca 0xf343d0403d8a76)))) (q (q (q (w 0x90c28a820680b7 0x33c1728323032e 0x1acc12f84ed0802 0x70c5978147067e) (w 0x2840698d3f080a 0x1ac3cb82c315c2 0x4269802907ce 0xa6009803f0006)) (q (w 0x171c3598b0f02e9 0xc4cc805e80d3 0x96a02fc029007e 0x400581c300d2) (w 0xa034c0130006 0x17243c0406b9c92 0x1a42a986b3041e 0xc00081c304b6))) (q (q (w 0x351c68440718026 0x10418e40738ac6 0x113c008404187fe 0x29ec455801187fa) (w 0x80c072802f0082 0x1c43cb88a500e6 0x186407c8005116a 0xfc00985af103a)) (q (w 0x9e2017c7a3136e 0x1060e1806908c2 0x22942778259005d 0x207400980410f2e) (w 0x35e427e402f8006 0xba020c013007e 0x1ac02081390032 0x17f2017c02900be)))))) (q (q (q (q (q (w 0xbc00c88b100b6 0x1aa00cc0130006 0x104329402f8052 0xa401f8003005e) (w 0xa0401c40198032 0x4c00184030032 0x4c29d80028027 0x37406481da8007)) (q (w 0x1cfa009c0030c86 0xc06a401988a6 0x7640fe824e8053 0x13e2017c1c303ae) (w 0x1b8412040398006 0x1060bc8134807f 0x1f6408080630bc5 0x3340ab881d02e2))) (q (q (w 0x7a02dc00310c6 0xc139405f813e 0x1a600180d680c7 0x36a035c00303fd) (w 0xc06040718006 0x1d600180c880e7 0x37203bc00301a1 0xc14340798006)) (q (w 0x1fe001825c80fb 0x29ba040c003097d 0xc15a40858006 0x226001847a810f) (w 0x88a045c0030a0d 0xc062408d8006 0x24e00182ba8123 0x168a04ac0030ab1)))) (q (q (q (w 0xc2d440978006 0x28600180cc813b 0xa5a052c0031191 0xc03040ab8006) (w 0x2be00185da80c3 0x22058c0030ce1 0xc34640098006 0x2b600180ac8167)) (q (w 0x77205bc00302c1 0xc3b840b98006 0x2f600185ea8177 0x190a05fc00307e9) (w 0x107c58340038006 0x1e8c3d089b71442 0x30e19489308183 0x10f41ef81090de9))) (q (q (w 0x1a42062c6110936 0x23aa063c12500be 0x3c47f404f809e 0x6fc13c40c991f6) (w 0x2cc03f80ab0116 0x22c0df877c8197 0x24ac49880cd87fe 0x33e05980b100fe)) (q (w 0x340f4829300d5 0x6fc045892d001b 0x128c300877d155a 0x1fc0098285019e) (w 0x32e06580b30162 0x33e03b807303b5 0xc0678209101d 0x36697800c81a3))))) (q (q (q (q (w 0xffc08f82c501a2 0xc067880d013a 0x32c31180b30026 0x34e18188ea813b) (w 0x1aa06ac013050a 0x35404e40d7858e 0x366142809c81ab 0x19cc42784630135)) (q (w 0x6fc311864105fa 0x2cc05883ff0efa 0x3f204dc90900fe 0x4fc08280db863e) (w 0x1084392809b0952 0x48c1d6838906d2 0x1d6435d822b18e2 0x4b425c84af0d5a))) (q (q (w 0x234c48488310886 0x35404e80090536 0x100c02880d90196 0xffc3be81bf010e) (w 0x34059807f0162 0x4c1ff877d037e 0x3605980b100fe 0x4fc08280db0e49)) (q (w 0xebc091884d0842 0x8ac63889b50ffe 0x1ab43ac86750d76 0x128c300882f095e) (w 0x24ac0578083025a 0x4c0068907119e 0x24059829b00fe 0x32c06a809d0c46)))) (q (q (q (w 0x100c028800301b2 0x10c434c81e8801b 0x1ee44e583fd0612 0x20c4228829b14ea) (w 0xffc3be81bf010e 0x20e059807f0162 0x118c05c83cf0049 0x20c4998667048e)) (q (w 0x34181892b07fe 0x27407c80cb0006 0x2fa006c0d901aa 0xd5c31780310aca) (w 0x24cc50a884f0f7a 0x4d4221837b157e 0xa6c47d890907ba 0x3418180090166))) (q (q (w 0x32c04e80d501b2 0x94181892a804b 0x2440ed402581b2 0x377c427403180d2) (w 0x1a6c49b85ed027e 0x252433381231536 0x1ce439789330d76 0x934228842b1c82)) (q (w 0xf741ff802f0062 0x2c400988fb1256 0x32c00480b30536 0x35406c800d004a) (w 0xf74720882e80d3 0xbc47c892f015e 0x1a42518545132a 0x32c06a800d004a))))))) (q (q (q (q (q (q (w 0x2292006c0b30162 0xbe00680258026 0x1fc45880cd1169 0x1a600680b30162) (w 0x20741818cdd1165 0x2cc14d80030062 0x36034802f001a 0x4c00180cf0a1d)) (q (w 0x22a017c01301a6 0xe0c4988069811a 0x17846eb40838166 0x2464db894d160e) (w 0x1ecc4b289d31b91 0xca04dc07f14ea 0x3f407380b500f6 0xbd411a86d5063e))) (q (q (w 0x9dc37782c703d6 0x41429c800900fe 0x1aec09185ab020e 0x12bc38186ad0e2e) (w 0x26d442784b90122 0x20c4228809b1266 0x20c068828511a6 0x1440188303005e)) (q (w 0xa6c03f84030006 0xce004800d0166 0x4c04f8727018d 0x1a9a03dc02f0066) (w 0x33c03381c30746 0x19e05980b100fe 0x213c04381c5015d 0x4c1cc804b049a)))) (q (q (q (w 0x342d780b300fe 0xcc47d807b005e 0x19e1c18067101e 0x24c05787330d4d) (w 0x24cc00685af00fe 0x202a033c38300ce 0xb1c0dd82f50b66 0x15b459b827704f2)) (q (w 0x3014315862f074e 0x1c0c3b987bd080e 0x10ac2288091142a 0x234c47d8067049a) (w 0xa6c03f80130706 0x3401980090166 0xbe181802f00f6 0x22d445989cf16f9))) (q (q (w 0x2074046808b0606 0x4c0018031114a 0x342d780b30536 0x3c459400d805e) (w 0xce7208830805f 0x2240ed40678142 0x1dc0ed407b80ea 0x76a03bc0730006)) (q (w 0x23aa041c07500f2 0x1ea046c3830026 0x9ec0df81c30116 0x23ea03dc0b71cba) (w 0x23401240938e4e 0x24e04988a6811b 0x13743ac85e11c45 0x11142a4409b8c62))))) (q (q (q (q (w 0xc018409d82e6 0x2be03b87fa8143 0x2c600689ed1a29 0x2ef45be82a30181) (w 0x17f464888b50f46 0x39744f681eb016e 0x20ec04b82770376 0x11140588495090e)) (q (w 0x2bc0508ac1103a 0xe0c45588a11152 0x2be006807f011a 0xfa058c077101d) (w 0xbd43bf8c5f0146 0x297438187c506d2 0x182c156812d0972 0x7ac05b89310d0e))) (q (q (w 0x125442782771cba 0x20c422280d7159e 0x242400480b10142 0x2bc45988d3122a) (w 0x34046807f00a2 0x28e29a80f6807f 0x28a057c0bd0101 0x1c6c3b587591786)) (q (w 0x1cd44db83b51442 0x1bcc03e40a38e5e 0x88453a407d98c2 0x2d6037803e8167) (w 0x24b205cc1c30105 0x23b45d788330dba 0x2d44a840bd801a 0x2ca05ac03f0c82)))) (q (q (q (w 0xff2059c2ad08a2 0x24442db83d70616 0x1d744db89650f26 0x8d411d87590eae) (w 0x5cc2228d1309c6 0x14e41dd80a11052 0x22ac47189130b26 0x2fe0068d050c46)) (q (w 0x256c0d083fb0f89 0x18f40e9860900c6 0xb4404d40638a7e 0x1fa456d884d092a) (w 0x5cc04e8445039e 0x2034474882f0c0a 0x1742b4807c8137 0x75416a830f128a))) (q (q (w 0x142fd8605039e 0xeec2c9853109fe 0x1b72002cd050136 0x20043f8805d861e) (w 0x341404d8051000a 0xfc05a8013017e 0x28c43440058142 0x20bc1878445036a)) (q (w 0x38a03ec8cf11d2 0x28e420809b816e 0xc3c434809b1029 0xeec02880a70146) (w 0x341405f817900fa 0x2d400980050c46 0x72002c0a1007e 0x111443487fb00b6)))))) (q (q (q (q (q (w 0x207445885930776 0x228445287b514f6 0x188c00980a1000a 0xfc05a83cb1a0a) (w 0x133c14a4005801a 0x2bc03181db069e 0x4ec2b280690112 0x238403f845b0006)) (q (w 0x241c32080a10026 0x22a446089031a0a 0x2d41e580051202 0x35c006803f0ac2) (w 0x13ec01e87a0800b 0x2ac0068099013e 0x203c01488ea803b 0x76002809f003a))) (q (q (w 0x203c014813511d5 0x7445788b30012 0x26470b401d800a 0x11a01ec09f0baa) (w 0x76c016810f0416 0x1d4200832d0a6a 0x1e40388915144e 0x3405b84030d22)) (q (w 0x17140a483ad0866 0x213c0ca82c701da 0x3e4246807b04f6 0x2e403888b302f2) (w 0x24c400284030d22 0x1400e803d1256 0xb44578004805b 0x1c402088ea807b)))) (q (q (q (w 0xf445986271062 0x123400e802d0c16 0x3414474401d800a 0x100c02f8013024a) (w 0x2542016c01d000a 0x74016862300de 0x26445a401d8c82 0x154407402d9166)) (q (w 0x1431f801c807b 0x7435c8004803b 0x2452002c01d1152 0x1dc403401d8af6) (w 0x344558285001a 0x344898005003a 0x61c03980ac803b 0xfbc04a8c2e807f))) (q (q (w 0xc05b808903b6 0x203a020c00d00fe 0x15603b80478362 0x26dc4508a7b0021) (w 0x7401285fd0f46 0xacc1c64011801a 0x11445be886517e6 0x31451089650022)) (q (w 0x17f43d187a1129a 0x20ec40e80251142 0x1460288285003a 0x30c02dc0690081) (w 0x1144110862a80bf 0x22cc00988eb055a 0x134c02f860b1062 0x28402a8051000a))))) (q (q (q (q (w 0x21941324051803a 0x1e8c0608393136e 0xb1c00885fd16be 0x9e4035881d0376) (w 0x228403f80a1004a 0x7426980a9115a 0x46002803f0272 0x13fc5108c550a51)) (q (w 0xab40dd8a750f66 0x23ac13c883108a2 0x1fc2bb80a100be 0x14425a80111166) (w 0x24c002801d09a6 0x72008c0050af6 0x22c2008c0110a6a 0x4403b880d050a))) (q (q (w 0x20bc05988e8807f 0xa6445880a10026 0x4401f892b198a 0x182008c01d000a) (w 0x49405b8e5d04b6 0x100c014876c807f 0x276c01688a480a3 0xab4038883080ab)) (q (w 0x18e39b803080c3 0x333a00cc5730031 0xfc47588410c66 0x44201801d013e) (w 0x1fc1968e3a80d3 0x742fe87a11442 0x444ed88c70022 0xf740334073801a)))) (q (q (q (w 0x11c034807311d6 0xca033c0130022 0x23ac04f83dd00c6 0x440098067050a) (w 0xce002857b00fe 0x440198051008d 0x1a2401a8082808f 0x23dc6448131069a)) (q (w 0x25242a0832d0722 0x643d58a870f42 0x4466787a3129a 0x22b4038881d003a) (w 0x11c45980331142 0x1db40198011005a 0x15ec01980110806 0xa44744019800a))) (q (q (w 0x64008892b13b6 0x22c400c892b0152 0x54302402d8032 0x2dac147884d00fe) (w 0xf740168403000a 0x6400988e9013e 0x14d469b40158022 0x100c00a880d16d6)) (q (w 0x6400988e90022 0x4600c88b1003a 0x444f482f11991 0x541638084802b) (w 0x331414c8077100e 0x66006800501a2 0xa1400284d300bd 0x7400f88fa803b)))))))) (q (q (q (q (w 0x245200ec019050a 0x3414280d7002a 0xb617680e0803f 0x2cac3b987c508bd) (w 0x238c41482ad0122 0x27a2019c00d0022 0xd600882f105ce 0xd4008802d0029)) (q (w 0x4c0508033002b 0x7e00f86050a5e 0x7400f801511e5 0x22aa00ec00d0032) (w 0xd2440e401f801a 0x7c00880250142 0x16c45a401f803a 0x74453801f003a))) (q (q (w 0x17942508536803b 0x2ac01e8099007e 0x100c2fd801113b6 0x7402a8285003a) (w 0x1c440e401f8bf6 0x276c01488e2804b 0x5400680a9003a 0x34455802d803e)) (q (w 0x22b417b80248067 0xcc29e84e70bfa 0xb400f86230022 0xa2400d4025801a) (w 0x23942c984ff03da 0x25345f68a211286 0x1ea43c981df0f46 0x259447185670c16)))) (q (q (q (w 0x232c00f85fd0f42 0x276c00885af004a 0x10a00dc00d003a 0x41c10c835d066a) (w 0x1e4c0a081450212 0x1f343e483330d7a 0x164c5fd845d0336 0x234c48f80110a72)) (q (w 0x1c44188009122a 0x3b445982d10942 0x1ec4278029007a 0x134c061809f11d6) (w 0x3400e801b000a 0x96c1638cc8803f 0x245400880610106 0x22cc006801f0036))) (q (q (w 0xc5445940258036 0x12841f58b0515de 0x159c30588d3123e 0x14c400f801d0092) (w 0x34008801b122a 0x1f1411a829e805b 0x33244f488b303d6 0x1ac1638e5d1b92)) (w 0x124298802d109e 0x4400f88d3123e 0x6c01288eb122a 0xfc00d003a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114521721),(1,135),(2,1835135),(3,15237582630763826577495),(4,532513),(6,229),(7,17114497145),(8,1040496),(9,213),(10,69827377799233),(12,8523358232),(13,1040505),(14,1040470),(15,2031743),(16,1121521665903853652),(17,12752142511),(19,8377447286409598358221009273241625),(20,1745049),(21,4686022496005011423311),(23,140204377276480),(24,1286278),(27,4612140935321771155488),(28,2089119),(29,1280732414133514773013230411092413389368823805109520190705404261793824),(32,16980304060),(34,124824173590529663033212935),(37,38388006967737496038006809),(38,1878069771674361941),(39,136353669955668),(41,8412431456273702166628),(43,66527433515093),(46,4169419077552741818397),(50,131951194415241),(54,39553103595175891421494005443330966338080971399184),(55,2040049),(59,153),(63,179),(64,1540260),(67,12685000861),(69,16980091054),(70,2031700),(72,1878069769795018781),(75,166),(78,3726679198786790858769),(80,157),(82,107605171312670936087953412),(88,16643981336),(93,2089125),(94,76171182027725909823070273),(97,138546787582048),(100,1117010369560166486),(119,69826572435543),(134,1135023664799686749),(136,125354191388700),(139,3837359667078278709280),(211,4685981949313237065745),(218,186923755470933),(222,136904298168416),(237,9798992004),(260,10201538584),(390,55531511914532),(420,563012082606972957),(427,140198403932280),(429,37782916828106975261196317),(460,572004987136647197),(490,7464322918785112699623181562773608),(533,186922815889437),(554,954848891298807869),(599,1945623764675502140),(701,16712081633),(725,5760818392849094546946794960715807),(821,116556286296088),(829,1751936540138848260),(835,563012082607071317),(856,69826572378143),(861,3547421),(865,3252517),(873,14352044320389790793794),(874,1783483730447679532),(887,2089132),(909,3481929),(949,3481957),(1073,1761427),(1121,1144039658134380649),(1182,14021056788619625930829),(1201,186923151450197),(1239,17114800369),(1246,1873550777474744352),(1346,14020088513050473668653),(1441,1121528257067221088),(1445,55531176370198),(1569,1612358493171130455),(1615,37783101282034714921107488),(1634,16980582625),(1637,17114800353),(1705,17114833145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720984 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x142698cc50185 0x211a012c01f0036 0x34008801d0d62 0x1343b98c42805b) (w 0x74335802d0067 0x4c00880250036 0x238c02588468037 0x34012801d0022)) (q (w 0x5600a8024805b 0x6e009801b005a 0x7400886b11075 0x18944b1401b8036) (w 0x24f454283d50076 0x1cbc3c6805300ca 0x1f9438087b30e2a 0x1c0c184970222))) (q (q (w 0x14e407781a7065a 0xac462890f1052 0x16bc0028593002a 0xf74012801b0c16) (w 0x100c01083990012 0x74008801f0026 0x22aa002c00d0032 0x4c01080050066)) (q (w 0x9400f801d0806 0x204a002c00d0022 0x1dc00288030002 0x1e01482088003) (w 0x13c00788c300ad 0x140068001000e 0x1fc16f80228003 0x61428000800f)))) (q (q (q (w 0x2c2007c08b0081 0x218c0ed40118002 0x1400980c90006 0x3ac02c8044802b) (w 0x1b4c33d808f0656 0x41c36086c30daa 0x16ac09180a5020a 0x1cd42b986bb0ed6)) (q (w 0x6d41ad87390e5e 0x6ec0f58535061e 0x247c00480970dde 0x213c48a84ff11a6) (w 0x114415680110072 0x24c400180311062 0x13c00380c9001e 0x5c00089330026))) (q (q (w 0xe0068005002a 0xd5c42780ed1695 0x4c0278011122a 0x1400180011266) (w 0xc3c013400f801a 0x1cd438d8535065a 0xc4418842b0e5e 0xc008800f0016)) (q (w 0x245427f8013009e 0x34002800111a6 0x110c04889bc8003 0x244c48088290776) (w 0x26bc4894003801a 0x2e002800d1232 0x1c04380bb0101 0x1400988ee800f))))) (q (q (q (q (w 0x11540868c9e801f 0x1c47688e911c6 0x3c6a989af0026 0x4600680090002) (w 0x14000806f125d 0x5e0508834802b 0x4448c801500ba 0x12ba00ac00d000a)) (q (w 0x2134186835b00da 0xab404e81170072 0x20bc18780370a6a 0x24005891b119e) (w 0xfcc00380bd021a 0x546a989af0022 0x134001400b8002 0x2c1dd84e30eb2))) (q (q (w 0x26bc003810d017a 0x441f980151aa6 0xe000800909a6 0x3c0098ccb11c1) (w 0x2004c0030002 0x6f4000400b8af6 0xd2400b400f8006 0x2434005892f001e)) (q (w 0x1400480031232 0x26bc5a1400b801a 0x1400180010016 0x24041a48826801f) (w 0x30c0078ccb001a 0x240058d53000e 0x600085fb0006 0xba001c005116e)))) (q (w 0x4001808d07e6 0x22d434388a48007 0x22ac4548d530026 0xc45b89af1162) (w 0x332c00680050002 0x140018001116e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h51 h58 h59 h64 h74 h75 h81 h91 h96 h100 h108 h115 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),(R (R Z2164 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z287,(R Z4031 u20 20),Z287,Z287⟩,(R u28 Z1407 28),Z2380,Z3321⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4133,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2537 u81 81) u115 115),Z3614⟩,⟨Z805,(R u101 Z1939 101),Z2792,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u37 Z2291 37),Z3155⟩,⟨⟨Z359,(R Z4065 u96 96),Z359,Z359⟩,Z1507,Z2401,Z3380⟩,⟨⟨Z674,Z4157,Z674,Z674⟩,(R Z1760 u100 100),(R u51 Z2606 51),Z3661⟩,⟨Z883,(R u101 Z1995 101),(R u51 Z2825 51),Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3970,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u20 20),Z2340,Z3211⟩,⟨⟨(R u74 Z488 74),Z4085,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1546,Z2424,Z3488⟩,⟨Z747,(R (R u36 Z1839 36) u44 44),(R u36 Z2661 36),Z3721⟩,⟨Z968,Z2031,Z2888,Z3880⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4006,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 (R u91 Z1277 91) 121),Z2359,Z3293⟩,⟨⟨(R u74 Z507 74),Z4115,(R u74 Z507 74),(R u74 Z507 74)⟩,(R u91 Z1598 91),(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨Z783,Z1905,(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R u57 Z2924 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3934,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1449 21),Z2386,Z3327⟩,⟨⟨Z622,Z4138,Z622,Z622⟩,Z1712,(R Z2563 u58 58),Z3618⟩,⟨Z812,(R u37 Z1960 37),Z2797,Z3823⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3953,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1169 85),(R u101 Z2307 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z401,(R Z4070 u96 96),Z401,Z401⟩,Z1513,Z2408,Z3430⟩,⟨⟨(R Z697 u10 10),Z4161,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u36 Z1770 36),(R (R u51 Z2618 51) u59 59),Z3668⟩,⟨(R Z906 u20 20),(R u101 Z2000 101),Z2842,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,Z2344,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 Z495 74),Z4092,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1556,Z2428,Z3500⟩,⟨Z770,(R (R u36 Z1844 36) u44 44),Z2688,Z3737⟩,⟨Z1016,Z2051,Z2898,Z3884⟩⟩,⟨⟨⟨Z178,Z4015,Z178,Z178⟩,Z1293,Z2366,Z3301⟩,⟨⟨Z516,Z4120,Z516,Z516⟩,Z1608,Z2470,Z3564⟩,⟨Z787,(R u37 Z1909 37),Z2765,Z3778⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2096 121),(R u57 Z2928 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R (R Z2217 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,Z1470,Z2390,Z3333⟩,⟨⟨Z647,Z4143,Z647,Z647⟩,(R u36 Z1727 36),Z2571,Z3633⟩,⟨Z821,(R u37 Z1971 37),Z2806,Z3828⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3958,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1182,Z2325,Z3187⟩,⟨⟨Z405,(R Z4075 u96 96),Z405,Z405⟩,Z1519,Z2413,Z3439⟩,⟨⟨(R u74 Z709 74),Z4165,(R u74 Z709 74),(R u74 Z709 74)⟩,(R u51 (R u36 Z1775 36) 51),(R u51 Z2648 51),Z3708⟩,⟨Z924,(R u36 Z2017 36),Z2869,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1230 u96 96),Z2348,Z3253⟩,⟨⟨(R u74 Z499 74),Z4096,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1563,Z2434,Z3517⟩,⟨Z774,(R u101 Z1890 101),(R (R Z2697 u100 100) u115 115),Z3747⟩,⟨Z1028,(R Z2058 u100 100),Z2903,Z3896⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4021 u20 20),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u74 Z1331 74),Z2370,(R Z3312 u96 96)⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,(R u28 Z1617 28),(R Z2482 u108 108),Z3570⟩,⟨Z792,(R u37 Z1914 37),Z2769,Z3784⟩,⟨(R u21 Z1081 21),(R u121 Z2109 121),(R u121 Z2941 121),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3943 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1141 21),(R (R Z2222 u75 75) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z346,Z4046,Z346,Z346⟩,Z1496,Z2395,Z3340⟩,⟨⟨(R Z665 u69 69),Z4147,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1737,(R Z2589 u122 122),Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z2814,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3964,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,Z2333,(R Z3206 u122 122)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4081,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1536,Z2417,Z3454⟩,⟨Z724,(R (R Z1814 u100 100) u115 115),(R u51 (R u36 Z2653 36) 51),Z3715⟩,⟨(R Z934 u81 81),Z2025,(R Z2881 u64 64),Z3876⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3987 u96 96),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u57 Z1245 57),Z2354,(R Z3262 u123 123)⟩,⟨⟨(R u74 Z503 74),Z4100,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u91 Z1592 91),Z2444,Z3524⟩,⟨Z778,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨(R Z1039 u92 92),(R Z2063 u100 100),Z2909,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z262,(R Z4026 u20 20),Z262,Z262⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2375,(R Z3316 u96 96)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3596⟩,⟨Z796,(R u101 Z1934 101),Z2777,Z3791⟩,⟨(R u21 Z1086 21),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),Z2170,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z288,(R Z4032 u20 20),Z288,Z288⟩,(R u28 Z1410 28),Z2382,Z3322⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3615⟩,⟨Z807,Z1957,Z2793,Z3817⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3950,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1166 85),(R u37 Z2296 37),Z3158⟩,⟨⟨Z369,(R Z4066 u96 96),Z369,Z369⟩,Z1510,Z2402,Z3395⟩,⟨⟨(R Z694 u10 10),Z4158,(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z1761 u100 100),(R (R u51 Z2615 51) u59 59),Z3663⟩,⟨Z901,(R u101 Z1996 101),Z2830,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3971,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2341,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u74 Z489 74),Z4086,(R u74 Z489 74),(R u74 Z489 74)⟩,(R Z1547 u96 96),Z2425,Z3491⟩,⟨Z748,(R u36 Z1841 36),(R u36 Z2664 36),Z3722⟩,⟨(R u91 Z970 91),Z2045,Z2890,Z3881⟩⟩,⟨⟨⟨Z172,Z4009,Z172,Z172⟩,(R u121 Z1280 121),Z2361,Z3295⟩,⟨⟨(R u74 Z509 74),Z4116,(R u74 Z509 74),(R u74 Z509 74)⟩,Z1599,(R (R Z2461 u44 44) u64 64),Z3559⟩,⟨Z784,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3764⟩,⟨(R u85 Z1060 85),(R u57 Z2076 57),(R u57 Z2925 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u21 Z1458 21),Z2387,Z3328⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,(R u36 Z1723 36),(R Z2565 u58 58),Z3619⟩,⟨Z814,(R u37 Z1961 37),Z2799,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z402,(R Z4071 u96 96),Z402,Z402⟩,Z1515,Z2409,Z3432⟩,⟨⟨(R u74 Z698 74),Z4162,(R u74 Z698 74),(R u74 Z698 74)⟩,(R u51 (R u36 Z1771 36) 51),(R (R u51 Z2619 51) u59 59),Z3670⟩,⟨Z920,Z2009,(R Z2855 u115 115),Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1221,Z2345,Z3241⟩,⟨⟨(R u74 Z496 74),Z4093,(R u74 Z496 74),(R u74 Z496 74)⟩,Z1557,Z2429,Z3501⟩,⟨(R Z771 u75 75),(R u37 Z1875 37),Z2691,Z3742⟩,⟨Z1019,Z2052,Z2900,Z3885⟩⟩,⟨⟨⟨Z179,(R Z4017 u20 20),Z179,Z179⟩,(R u28 Z1299 28),Z2367,Z3302⟩,⟨⟨Z517,Z4121,Z517,Z517⟩,Z1609,Z2471,Z3566⟩,⟨Z789,(R u37 Z1910 37),Z2766,Z3780⟩,⟨Z1076,(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R (R (R Z2219 u75 75) u108 108) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R u85 Z1475 85),Z2391,Z3335⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,(R u36 Z1728 36),Z2580,Z3635⟩,⟨(R Z824 u96 96),(R u37 Z1972 37),(R u51 Z2811 51),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,Z2329,Z3200⟩,⟨⟨Z406,(R Z4076 u96 96),Z406,Z406⟩,Z1520,Z2414,Z3446⟩,⟨⟨(R u74 Z710 74),Z4166,(R u74 Z710 74),(R u74 Z710 74)⟩,(R u51 Z1782 51),(R u51 Z2649 51),Z3710⟩,⟨Z925,Z2019,Z2872,Z3873⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3980,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1232 u96 96),Z2349,(R Z3258 u123 123)⟩,⟨⟨(R u74 Z500 74),Z4097,(R u74 Z500 74),(R u74 Z500 74)⟩,Z1573,Z2435,Z3519⟩,⟨(R Z775 u75 75),(R u101 Z1891 101),Z2700,Z3752⟩,⟨Z1034,(R Z2059 u100 100),Z2906,Z3897⟩⟩,⟨⟨⟨Z247,(R Z4023 u20 20),Z247,Z247⟩,(R (R Z1336 u92 92) u122 122),Z2371,(R Z3313 u96 96)⟩,⟨⟨Z530,Z4125,Z530,Z530⟩,(R u28 Z1623 28),(R Z2483 u108 108),Z3583⟩,⟨Z793,(R u37 Z1915 37),Z2770,Z3786⟩,⟨(R u21 Z1082 21),Z2117,(R u121 Z2942 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2276,(R u121 Z3143 121)⟩,⟨⟨(R Z349 u69 69),Z4047,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1500,Z2398,Z3341⟩,⟨⟨(R Z669 u69 69),Z4154,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1755,(R Z2591 u122 122),Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z2815,Z3833⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3966 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,Z2335,(R Z3207 u122 122)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4082,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1543,Z2418,Z3458⟩,⟨Z731,(R (R Z1815 u100 100) u115 115),(R u51 (R u36 Z2655 36) 51),Z3716⟩,⟨Z936,(R u36 Z2028 36),(R Z2884 u64 64),Z3877⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3990,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1256 u27 27),Z2355,(R Z3263 u123 123)⟩,⟨⟨(R u74 Z504 74),Z4101,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1595,(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z779,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨(R Z1040 u92 92),Z2064,Z2910,Z3904⟩⟩,⟨⟨⟨Z265,(R Z4028 u20 20),Z265,Z265⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2376,Z3317⟩,⟨⟨(R u28 Z573 28),Z4130,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3608⟩,⟨Z797,(R u101 Z1935 101),Z2778,Z3792⟩,⟨(R u85 Z1103 85),(R (R Z2142 u10 10) u58 58),Z3052,(R Z3925 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1108 85),Z2183,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z289,(R Z4033 u20 20),Z289,Z289⟩,(R u28 Z1413 28),Z2383,Z3323⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,(R u101 (R u65 Z1703 65) 101),Z2551,Z3616⟩,⟨Z808,Z1958,Z2794,Z3820⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3951,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1167 85),Z2299,Z3178⟩,⟨⟨Z379,(R Z4068 u96 96),Z379,Z379⟩,Z1511,Z2404,Z3408⟩,⟨⟨Z695,Z4159,Z695,Z695⟩,(R Z1762 u100 100),(R (R u51 Z2616 51) u59 59),Z3665⟩,⟨Z903,(R u101 Z1997 101),Z2840,Z3860⟩⟩,⟨⟨⟨Z113,Z3972,Z113,Z113⟩,Z1215,Z2342,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z491 74),Z4087,(R u74 Z491 74),(R u74 Z491 74)⟩,(R Z1550 u96 96),Z2426,Z3495⟩,⟨Z749,(R (R u36 Z1842 36) u44 44),Z2684,Z3724⟩,⟨(R u91 Z979 91),Z2046,Z2896,Z3882⟩⟩,⟨⟨⟨Z173,Z4011,Z173,Z173⟩,Z1288,Z2362,Z3296⟩,⟨⟨(R u74 Z510 74),Z4118,(R u74 Z510 74),(R u74 Z510 74)⟩,(R Z1603 u96 96),Z2464,Z3560⟩,⟨Z785,(R u37 Z1907 37),Z2753,Z3775⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),(R u57 Z2926 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z309,Z4039,Z309,Z309⟩,(R u21 Z1461 21),Z2388,Z3330⟩,⟨⟨(R Z644 u5 5),Z4140,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u36 Z1724 36),(R Z2566 u58 58),Z3620⟩,⟨Z816,(R u37 Z1969 37),Z2802,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨⟨Z403,(R Z4073 u96 96),Z403,Z403⟩,Z1516,Z2411,Z3433⟩,⟨⟨(R u74 Z702 74),Z4163,(R u74 Z702 74),(R u74 Z702 74)⟩,(R u51 (R u36 Z1773 36) 51),(R (R u51 Z2620 51) u59 59),Z3680⟩,⟨Z921,Z2011,(R Z2858 u115 115),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3977,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2346,Z3246⟩,⟨⟨(R u74 Z497 74),Z4094,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1561,Z2430,Z3505⟩,⟨(R Z772 u75 75),(R u37 (R Z1888 u5 5) 37),(R (R Z2694 u100 100) u115 115),Z3743⟩,⟨Z1022,Z2053,Z2901,Z3886⟩⟩,⟨⟨⟨Z181,(R (R Z4019 u20 20) u96 96),Z181,Z181⟩,(R (R Z1313 u10 10) u58 58),Z2368,Z3304⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,(R u28 Z1611 28),Z2475,Z3568⟩,⟨Z790,(R u37 Z1911 37),Z2767,Z3782⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u121 Z2939 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3940,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1133 21),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z3132 121)⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,(R u85 Z1481 85),Z2392,Z3337⟩,⟨⟨Z651,Z4145,Z651,Z651⟩,Z1729,Z2583,Z3652⟩,⟨(R Z826 u96 96),(R u37 Z1974 37),(R u51 Z2812 51),Z3830⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1191,Z2330,Z3204⟩,⟨⟨(R u1 Z417 1),(R Z4077 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1532,Z2415,Z3449⟩,⟨⟨Z717,Z4167,Z717,Z717⟩,(R u51 Z1785 51),(R u51 (R u36 Z2650 36) 51),Z3712⟩,⟨Z927,(R u36 Z2022 36),Z2875,Z3874⟩⟩,⟨⟨⟨Z141,(R Z3981 u20 20),Z141,Z141⟩,Z1235,Z2352,(R Z3259 u123 123)⟩,⟨⟨(R u74 Z501 74),Z4098,(R u74 Z501 74),(R u74 Z501 74)⟩,(R Z1574 u27 27),Z2437,Z3521⟩,⟨(R Z776 u75 75),(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨(R Z1036 u92 92),(R Z2060 u100 100),Z2907,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z258,(R Z4024 u20 20),Z258,Z258⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2372,(R Z3314 u96 96)⟩,⟨⟨(R Z533 u27 27),Z4127,(R Z533 u27 27),(R Z533 u27 27)⟩,(R Z1630 u64 64),(R Z2484 u108 108),Z3589⟩,⟨Z794,(R u101 Z1932 101),Z2771,Z3787⟩,⟨(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3946 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨(R Z352 u69 69),Z4048,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1501,Z2399,Z3357⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1757,(R Z2592 u122 122),Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),(R u51 Z2823 51),Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3967,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,Z2336,(R Z3209 u122 122)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4083,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1544,Z2420,Z3467⟩,⟨Z736,(R u36 Z1819 36),Z2658,Z3718⟩,⟨(R (R Z957 u20 20) u27 27),(R u36 Z2029 36),(R Z2885 u64 64),Z3878⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3995,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u121 (R u91 Z1265 91) 121),Z2356,Z3291⟩,⟨⟨(R u74 Z505 74),Z4102,(R u74 Z505 74),(R u74 Z505 74)⟩,(R u91 Z1596 91),(R (R Z2458 u44 44) u64 64),Z3546⟩,⟨Z780,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨(R Z1041 u92 92),(R u57 Z2067 57),Z2911,Z3905⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4029 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2377,Z3318⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4131,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3611⟩,⟨Z799,(R u101 Z1937 101),Z2790,Z3810⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3932,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1109 85),Z2188,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z293,(R Z4035 u96 96),Z293,Z293⟩,(R u28 (R (R Z1418 u20 20) u27 27) 28),Z2385,Z3325⟩,⟨⟨Z621,Z4137,Z621,Z621⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3617⟩,⟨Z810,(R u37 Z1959 37),Z2796,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z400,(R Z4069 u96 96),Z400,Z400⟩,Z1512,Z2406,Z3427⟩,⟨⟨(R Z696 u10 10),Z4160,(R Z696 u10 10),(R Z696 u10 10)⟩,Z1765,(R u51 Z2617 51),Z3666⟩,⟨(R Z904 u20 20),(R u101 Z1998 101),Z2841,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,Z2343,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u74 Z492 74),Z4088,(R u74 Z492 74),(R u74 Z492 74)⟩,Z1553,Z2427,Z3496⟩,⟨Z760,(R (R u36 Z1843 36) u44 44),Z2686,Z3735⟩,⟨(R (R Z985 u81 81) u115 115),Z2047,Z2897,Z3883⟩⟩,⟨⟨⟨Z175,Z4013,Z175,Z175⟩,(R u28 Z1290 28),Z2365,Z3298⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,(R u28 Z1607 28),Z2469,Z3563⟩,⟨Z786,(R u37 Z1908 37),Z2764,Z3776⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R u57 Z2927 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z320,Z4040,Z320,Z320⟩,(R u21 Z1467 21),Z2389,Z3331⟩,⟨⟨Z645,Z4142,Z645,Z645⟩,(R u36 Z1726 36),(R Z2567 u58 58),Z3632⟩,⟨Z818,(R u37 Z1970 37),Z2803,Z3827⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3957,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1180,(R u101 Z2317 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z404,(R Z4074 u96 96),Z404,Z404⟩,Z1518,Z2412,Z3436⟩,⟨⟨(R u74 Z703 74),Z4164,(R u74 Z703 74),(R u74 Z703 74)⟩,(R u36 Z1774 36),Z2647,Z3707⟩,⟨Z922,(R u36 Z2016 36),Z2859,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1229 u96 96),Z2347,Z3247⟩,⟨⟨(R u74 Z498 74),Z4095,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1562,Z2432,Z3506⟩,⟨(R Z773 u75 75),(R u101 Z1889 101),(R (R Z2696 u100 100) u115 115),Z3746⟩,⟨Z1025,Z2057,Z2902,Z3895⟩⟩,⟨⟨⟨Z184,(R Z4020 u20 20),Z184,Z184⟩,(R u74 Z1322 74),Z2369,Z3307⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,(R u28 Z1612 28),Z2477,Z3569⟩,⟨Z791,(R u37 Z1913 37),Z2768,Z3783⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),(R u121 Z2940 121),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,(R u21 Z1140 21),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z335,Z4045,Z335,Z335⟩,(R u85 Z1488 85),Z2394,Z3339⟩,⟨⟨Z657,Z4146,Z657,Z657⟩,Z1732,(R Z2588 u122 122),Z3653⟩,⟨(R Z827 u96 96),Z1983,(R u51 Z2813 51),Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3963 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1192,Z2332,(R Z3205 u122 122)⟩,⟨⟨(R Z429 u10 10),(R Z4078 u96 96),(R Z429 u10 10),(R Z429 u10 10)⟩,Z1533,Z2416,Z3452⟩,⟨Z721,Z1809,(R u51 Z2652 51),Z3713⟩,⟨(R Z932 u81 81),(R u36 Z2023 36),(R Z2880 u64 64),Z3875⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,(R u57 Z1242 57),Z2353,(R Z3260 u123 123)⟩,⟨⟨(R u74 Z502 74),Z4099,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u91 Z1591 91),Z2439,Z3522⟩,⟨Z777,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨(R Z1037 u92 92),(R Z2062 u100 100),Z2908,Z3901⟩⟩,⟨⟨⟨Z261,(R Z4025 u20 20),Z261,Z261⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2374,(R Z3315 u96 96)⟩,⟨⟨(R Z538 u27 27),Z4128,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1659,Z2485,Z3591⟩,⟨Z795,(R u101 Z1933 101),Z2776,Z3789⟩,⟨(R u21 Z1085 21),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z2944 121),(R Z3922 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1156 85),(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1504,Z2400,Z3372⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,Z1758,(R Z2593 u122 122),Z3660⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1988 101),(R u51 Z2824 51),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1203 u20 20),Z2339,(R Z3210 u122 122)⟩,⟨⟨(R u74 Z486 74),Z4084,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1545,Z2421,Z3475⟩,⟨Z737,(R u36 Z1830 36),(R u36 Z2659 36),Z3719⟩,⟨(R u91 Z967 91),(R u36 Z2030 36),Z2886,Z3879⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4001,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u121 (R u91 Z1274 91) 121),Z2358,Z3292⟩,⟨⟨(R u74 Z506 74),Z4114,(R u74 Z506 74),(R u74 Z506 74)⟩,(R u91 Z1597 91),(R Z2459 u64 64),Z3547⟩,⟨Z781,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨(R u21 Z1057 21),(R u57 Z2070 57),(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨Z284,(R Z4030 u20 20),Z284,Z284⟩,(R u28 Z1406 28),Z2379,Z3319⟩,⟨⟨(R u74 Z602 74),Z4132,(R u74 Z602 74),(R u74 Z602 74)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 (R u51 Z2490 51) 57),Z3613⟩,⟨Z804,(R u101 Z1938 101),Z2791,Z3811⟩,⟨(R u85 Z1105 85),(R u74 Z2150 74),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
