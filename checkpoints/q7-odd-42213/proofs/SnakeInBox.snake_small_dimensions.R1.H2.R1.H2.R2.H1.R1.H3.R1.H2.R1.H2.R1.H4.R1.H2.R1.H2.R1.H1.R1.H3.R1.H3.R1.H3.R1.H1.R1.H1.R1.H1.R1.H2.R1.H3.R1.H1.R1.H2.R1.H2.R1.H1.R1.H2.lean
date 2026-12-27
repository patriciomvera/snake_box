import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2569989 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132505178595529) (lf 3375481) (lf 9518817198302440767492)) (node (lf 117108525703317) (lf 123709890928797) (lf 426019) (lf 117108525703317)) (node (lf 4094042157) (lf 909419) (lf 14227914836) (lf 4094042157)) (node (lf 125908377182341) (lf 3449251) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 13355786375) (lf 186922681647172) (lf 85771570872336) (lf 13355786375)) (node (lf 118757524668552) (lf 15101321375) (lf 15033761888) (lf 118757524668552)) (node (lf 11879702673) (lf 1067481769849749676) (lf 15301697636) (lf 11879702673)) (node (lf 1477224663142137864) (lf 3424565) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 110512261111941) (lf 14899937495) (lf 13087473688) (lf 110512261111941)) (node (lf 14899470478) (lf 141302345441489) (lf 1925172) (lf 14899470478)) (node (lf 4094124085) (lf 811091) (lf 4094124085) (lf 4094124085)) (node (lf 1925339) (lf 3342667) (lf 1925339) (lf 1925339))) (node (node (lf 927837191354310790) (lf 123709622493337) (lf 109961632350236) (lf 927837191354310790)) (node (lf 125905692565637) (lf 1612349146651181126) (lf 1925315) (lf 125905692565637)) (node (lf 1630403) (lf 2097374) (lf 1630403) (lf 1630403)) (node (lf 16040730831) (lf 3473761) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 13020217476) (lf 114912724066449) (lf 3473785) (lf 13020217476)) (node (lf 116558702772373) (lf 1008927826794610844) (lf 14362001443) (lf 116558702772373)) (node (lf 15906250925) (lf 1941613) (lf 125358687682646) (lf 15906250925)) (node (lf 56629748359175) (lf 3383707) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 40133852209159) (lf 186922681532436) (lf 13087408144) (lf 40133852209159)) (node (lf 50029859676187) (lf 14967038111) (lf 1925288) (lf 50029859676187)) (node (lf 11879686289) (lf 1080995317913600174) (lf 876646) (lf 11879686289)) (node (lf 8560262138234951729288) (lf 3350935) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 110512261243017) (lf 123709622509781) (lf 123155503644696) (lf 110512261243017)) (node (lf 53328528793617) (lf 1153045214430691536) (lf 13423370312) (lf 53328528793617)) (node (lf 12684992669) (lf 17181909208) (lf 12684992669) (lf 12684992669)) (node (lf 7315497029) (lf 3424597) (lf 7315497029) (lf 7315497029))) (node (node (lf 936845489248256136) (lf 136904298930377) (lf 10469818396) (lf 936845489248256136)) (node (lf 11342749833) (lf 136905372803301) (lf 16644595832) (lf 11342749833)) (node (lf 55531042054213) (lf 2105593) (lf 55531042054213) (lf 55531042054213)) (node (lf 13893165199) (lf 3391845) (lf 13893165199) (lf 13893165199)))) (node (node (node (lf 4630585349) (lf 8855446076609906966728) (lf 3391869) (lf 4630585349)) (node (lf 47830433718279) (lf 53332690001951) (lf 16107044899) (lf 47830433718279)) (node (lf 7449485359) (lf 7584194605) (lf 131955757547606) (lf 7449485359)) (node (lf 118211393167559) (lf 3358995) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 92918464454791) (lf 120960574849172) (lf 131951059927056) (lf 92918464454791)) (node (lf 10478020867438799962132) (lf 193520556818512) (lf 1597492) (lf 10478020867438799962132)) (node (lf 8855234388183685070992) (lf 1657386792661942320) (lf 16108052592) (lf 8855234388183685070992)) (node (lf 1695949) (lf 3375433) (lf 1695949) (lf 1695949))) (node (node (lf 86321394720901) (lf 123709622509769) (lf 15771828248) (lf 86321394720901)) (node (lf 303139) (lf 1603340847750594596) (lf 14362894422) (lf 303139)) (node (lf 2097340) (lf 1007675) (lf 2097340) (lf 2097340)) (node (lf 15906513101) (lf 3359063) (lf 15906513101) (lf 15906513101))) (node (node (lf 29139004465171) (lf 9150593986187843240136) (lf 10603626526) (lf 29139004465171)) (node (lf 128104984289445) (lf 128108474212521) (lf 125357748158536) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 17249018097) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53331750412361) (lf 3539301) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 13221568645) (lf 6107603027) (lf 3506557) (lf 13221568645)) (node (lf 2214797321) (lf 15101321435) (lf 1597608) (lf 2214797321)) (node (lf 1958063) (lf 132507057823917) (lf 15772418144) (lf 1958063)) (node (lf 1646665) (lf 3522845) (lf 1646665) (lf 1646665))) (node (node (lf 84122371432581) (lf 1540282755446358038) (lf 10200834072) (lf 84122371432581)) (node (lf 1302559) (lf 193520556703776) (lf 15033172020) (lf 1302559)) (node (lf 1387141674136010772) (lf 9445818464106941382832) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1695939) (lf 3490121) (lf 1695939) (lf 1695939))) (node (node (lf 87420906365063) (lf 119311441666201) (lf 10469269532) (lf 87420906365063)) (node (lf 10773348923200854310916) (lf 129757943210148) (lf 15302418532) (lf 10773348923200854310916)) (node (lf 581699) (lf 25502367804) (lf 581699) (lf 581699)) (node (lf 8707854109071898083468) (lf 3318163) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 46732801155093) (lf 122060556427418) (lf 10604036126) (lf 46732801155093)) (node (lf 1433773) (lf 136904835670185) (lf 136352864600136) (lf 1433773)) (node (lf 117111478853765) (lf 3187075) (lf 117111478853765) (lf 117111478853765)) (node (lf 53331750363153) (lf 3506535) (lf 53331750363153) (lf 53331750363153))))) (node (node (node (node (lf 1106053) (lf 123709085573265) (lf 3408249) (lf 1106053)) (node (lf 117108257235077) (lf 121510330736797) (lf 1597475) (lf 117108257235077)) (node (lf 3020201997) (lf 1007723) (lf 14227955796) (lf 3020201997)) (node (lf 8412670170696942895236) (lf 3482023) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 1171591) (lf 186922681647124) (lf 86871082516496) (lf 1171591)) (node (lf 14496768136) (lf 14967070935) (lf 15302197348) (lf 14496768136)) (node (lf 16174686383) (lf 1957999) (lf 15772450916) (lf 16174686383)) (node (lf 8560262142083443769540) (lf 3506485) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 92919001391241) (lf 14497276102) (lf 109961363914776) (lf 92919001391241)) (node (lf 18144022470681) (lf 1153045214564942040) (lf 16107044916) (lf 18144022470681)) (node (lf 4094074925) (lf 2039929) (lf 4094074925) (lf 4094074925)) (node (lf 1053962173398220994) (lf 3359055) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 114910844559497) (lf 136903762026697) (lf 116558702215196) (lf 114910844559497)) (node (lf 1433769) (lf 196819964190818) (lf 16107044931) (lf 1433769)) (node (lf 1613893) (lf 17181819102) (lf 1613893) (lf 1613893)) (node (lf 14027448463) (lf 3490145) (lf 14027448463) (lf 14027448463)))) (node (node (node (lf 1089541) (lf 132506252353741) (lf 3506553) (lf 1089541)) (node (lf 47830433718291) (lf 1826911) (lf 15301640227) (lf 47830433718291)) (node (lf 15906218149) (lf 7584194661) (lf 14362132566) (lf 15906218149)) (node (lf 56630687948871) (lf 3178761) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 40133852209157) (lf 120960776315076) (lf 109960827043856) (lf 40133852209157)) (node (lf 120407194837147) (lf 14966972575) (lf 16107503728) (lf 120407194837147)) (node (lf 16174686381) (lf 1974385) (lf 16107044966) (lf 16174686381)) (node (lf 8560262142083443769480) (lf 3547567) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1155085) (lf 119311441764553) (lf 125354526933016) (lf 1155085)) (node (lf 53328528777241) (lf 6913040483) (lf 14227767363) (lf 53328528777241)) (node (lf 12684984476) (lf 16712007896) (lf 12684984476) (lf 12684984476)) (node (lf 5167947789) (lf 3473749) (lf 5167947789) (lf 5167947789))) (node (node (lf 936845489248239752) (lf 123709622395033) (lf 131951865233436) (lf 936845489248239752)) (node (lf 15637749925) (lf 132506789388457) (lf 116561655005256) (lf 15637749925)) (node (lf 46734143692805) (lf 2105585) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040845519) (lf 3424613) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 2483134469) (lf 8855378520966094717072) (lf 3416479) (lf 2483134469)) (node (lf 1253401) (lf 53332689936415) (lf 16643981347) (lf 1253401)) (node (lf 1450159) (lf 7315693645) (lf 136353804124246) (lf 1450159)) (node (lf 118210990497927) (lf 3473689) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 92919001325703) (lf 990910679573102740) (lf 136349106503696) (lf 92919001325703)) (node (lf 10478020867438799912972) (lf 193520556818464) (lf 13422362676) (lf 10478020867438799912972)) (node (lf 4094074917) (lf 1657386792527724592) (lf 16643981419) (lf 4094074917)) (node (lf 1679555) (lf 3408201) (lf 1679555) (lf 1679555))) (node (node (lf 95117487743109) (lf 136904298930391) (lf 131951596797976) (lf 95117487743109)) (node (lf 811043) (lf 1603336999258325028) (lf 15033172035) (lf 811043)) (node (lf 2097328) (lf 8255283261) (lf 2097328) (lf 2097328)) (node (lf 14027432077) (lf 3408215) (lf 14027432077) (lf 14027432077))) (node (node (lf 46732801122323) (lf 9150593986187843141784) (lf 109961766567966) (lf 46732801122323)) (node (lf 128104447385737) (lf 136905372803273) (lf 13422608456) (lf 128104447385737)) (node (lf 117111747322053) (lf 17249018081) (lf 117111747322053) (lf 117111747322053)) (node (lf 62128917192783) (lf 3359079) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 13221666949) (lf 5704933395) (lf 3539325) (lf 13221666949)) (node (lf 10330320810210796666888) (lf 123710025162959) (lf 13423149128) (lf 10330320810210796666888)) (node (lf 16040452239) (lf 132507057627309) (lf 131956428636256) (lf 16040452239)) (node (lf 1477224663142154308) (lf 3227941) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 92918464454789) (lf 1540278906820018198) (lf 11275534360) (lf 92918464454789)) (node (lf 122606218076303) (lf 123710025212113) (lf 15301640244) (lf 122606218076303)) (node (lf 8120606745) (lf 9445818463007429755056) (lf 8120606745) (lf 8120606745)) (node (lf 1794255) (lf 3162443) (lf 1794255) (lf 1794255))) (node (node (lf 96217938927759) (lf 136903762043033) (lf 11275567132) (lf 96217938927759)) (node (lf 95119098552453) (lf 1062977070777794724) (lf 835651) (lf 95119098552453)) (node (lf 680003) (lf 208915397443644) (lf 680003) (lf 680003)) (node (lf 100949364644900102929432590) (lf 3375457) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 46732801187861) (lf 123709890978005) (lf 131951999451166) (lf 46732801187861)) (node (lf 1925293) (lf 1117024664621449416) (lf 117661971955796) (lf 1925293)) (node (lf 125907571875973) (lf 3326211) (lf 125907571875973) (lf 125907571875973)) (node (lf 62127843385361) (lf 3457393) (lf 62127843385361) (lf 62127843385361))))) (node (node (node (node (lf 1597573) (lf 123709085556937) (lf 3424633) (lf 1597573)) (node (lf 117108525670533) (lf 1008927827197329564) (lf 13422362659) (lf 117108525670533)) (node (lf 7315234829) (lf 1941739) (lf 131955623329876) (lf 7315234829)) (node (lf 56630151028807) (lf 3514795) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 1630343) (lf 1531270608053633044) (lf 11275468816) (lf 1630343)) (node (lf 118757524668552) (lf 14967070879) (lf 1376358) (lf 118757524668552)) (node (lf 11879686313) (lf 62129856897103) (lf 131956697071716) (lf 11879686313)) (node (lf 7969930299079227113608) (lf 3522869) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 110511187435657) (lf 122060287959238) (lf 116558433779736) (lf 110511187435657)) (node (lf 53328528793629) (lf 1153045214564942032) (lf 16643981364) (lf 53328528793629)) (node (lf 4094074909) (lf 3080313) (lf 4094074909) (lf 4094074909)) (node (lf 1679437) (lf 3375445) (lf 1679437) (lf 1679437))) (node (node (lf 792713258540826760) (lf 119311307448473) (lf 123155772080156) (lf 792713258540826760)) (node (lf 1384583) (lf 196819494387782) (lf 16107724912) (lf 1384583)) (node (lf 46734412161093) (lf 1949918) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972615) (lf 3514795) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 872488965) (lf 123709085556881) (lf 3539321) (lf 872488965)) (node (lf 17044108140551) (lf 53332690034775) (lf 835619) (lf 17044108140551)) (node (lf 15906349229) (lf 62129722662989) (lf 14362173526) (lf 15906349229)) (node (lf 56630151012359) (lf 3178765) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 40133852274697) (lf 120960776315028) (lf 125353990062096) (lf 40133852274697)) (node (lf 14631026843) (lf 1843297) (lf 16644374648) (lf 14631026843)) (node (lf 11879653521) (lf 62129722499121) (lf 16643981414) (lf 11879653521)) (node (lf 8560262142083443753096) (lf 3178821) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 42333143965709) (lf 136903762043093) (lf 10201382936) (lf 42333143965709)) (node (lf 53328528777233) (lf 1876069) (lf 14228676692) (lf 53328528777233)) (node (lf 1540272) (lf 140754200363224) (lf 1540272) (lf 1540272)) (node (lf 7315496973) (lf 3490133) (lf 7315496973) (lf 7315496973))) (node (node (lf 10109185061857406386195) (lf 136904298930329) (lf 136349911810076) (lf 10109185061857406386195)) (node (lf 15637815465) (lf 136904835899593) (lf 117661166649416) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 2105569) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040714383) (lf 3457381) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 9463472261) (lf 8855446076609906966672) (lf 3441021) (lf 9463472261)) (node (lf 2214797335) (lf 52232909938719) (lf 1376308) (lf 2214797335)) (node (lf 16040468655) (lf 7315693613) (lf 125359358771296) (lf 16040468655)) (node (lf 927851487757353094) (lf 3522841) (lf 927851487757353094) (lf 927851487757353094))) (node (node (lf 110511187370119) (lf 1761367) (lf 85772107743256) (lf 110511187370119)) (node (lf 990878240020267148) (lf 1585320401457250336) (lf 14227767348) (lf 990878240020267148)) (node (lf 3557072917) (lf 141303419363565) (lf 16644923512) (lf 3557072917)) (node (lf 1794253) (lf 3424585) (lf 1794253) (lf 1794253))) (node (node (lf 112710479126669) (lf 123709622509721) (lf 136349643374616) (lf 112710479126669)) (node (lf 1351717) (lf 1603340847750348836) (lf 15033983072) (lf 1351717)) (node (lf 1597507) (lf 25502367852) (lf 1597507) (lf 1597507)) (node (lf 14832738501) (lf 3473751) (lf 14832738501) (lf 14832738501))) (node (node (lf 29139004497941) (lf 6376087579) (lf 116558836432926) (lf 29139004497941)) (node (lf 1044931881915941000) (lf 136905372803241) (lf 13422649416) (lf 1044931881915941000)) (node (lf 112713432342661) (lf 17248952545) (lf 112713432342661) (lf 112713432342661)) (node (lf 62128917192781) (lf 3408231) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 7231862348606289805445) (lf 6107619411) (lf 3383707) (lf 7231862348606289805445)) (node (lf 10268868744) (lf 15101321431) (lf 14228455508) (lf 10268868744)) (node (lf 1450033) (lf 130307497500845) (lf 136354475212896) (lf 1450033)) (node (lf 1477220814650114056) (lf 3309867) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 92919001325701) (lf 1540282755446259734) (lf 10200973336) (lf 92919001325701)) (node (lf 14899470490) (lf 123710025179345) (lf 835636) (lf 14899470490)) (node (lf 20938948632) (lf 1007715) (lf 20938948632) (lf 20938948632)) (node (lf 1925327) (lf 3244363) (lf 1925327) (lf 1925327))) (node (node (lf 113810124972175) (lf 123709622493385) (lf 10469408796) (lf 113810124972175)) (node (lf 125905692598437) (lf 127558718357668) (lf 1597542) (lf 125905692598437)) (node (lf 811075) (lf 25502253116) (lf 811075) (lf 811075)) (node (lf 14027448519) (lf 3408225) (lf 14027448519) (lf 14027448519))) (node (node (lf 46732801122309) (lf 121510733455517) (lf 136350046027806) (lf 46732801122309)) (node (lf 15704899756) (lf 1080992018976014504) (lf 123159530176596) (lf 15704899756)) (node (lf 125908377247941) (lf 3350935) (lf 125908377247941) (lf 125908377247941)) (node (lf 62128917192721) (lf 3482023) (lf 62128917192721) (lf 62128917192721))))) (node (node (node (node (lf 1597575) (lf 132505178579145) (lf 3449251) (lf 1597575)) (node (lf 85772108734596) (lf 1008927827197264028) (lf 14227767331) (lf 85772108734596)) (node (lf 12685025453) (lf 1958123) (lf 136353669906516) (lf 12685025453)) (node (lf 56630687899719) (lf 3547567) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1122313) (lf 1531270608053633044) (lf 9664102416) (lf 1122313)) (node (lf 17044376608787) (lf 14967038159) (lf 1376363) (lf 17044376608787)) (node (lf 132503030833321) (lf 62129856897071) (lf 136354743648356) (lf 132503030833321)) (node (lf 8560226109437932765320) (lf 3326265) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 110512261177481) (lf 14899929286) (lf 117657945423896) (lf 110512261177481)) (node (lf 53328528793625) (lf 1153045214564909264) (lf 13422362691) (lf 53328528793625)) (node (lf 4094009373) (lf 17181909224) (lf 4094009373) (lf 4094009373)) (node (lf 5436448837) (lf 3391829) (lf 5436448837) (lf 5436448837))) (node (node (lf 936845489248256140) (lf 136903762026649) (lf 125354795368476) (lf 936845489248256140)) (node (lf 11678318726) (lf 196819964190790) (lf 16643981379) (lf 11678318726)) (node (lf 55530505183301) (lf 17249018097) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040714439) (lf 3375461) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 2483101701) (lf 132506252353737) (lf 3187075) (lf 2483101701)) (node (lf 47830836387863) (lf 53332690001999) (lf 1925155) (lf 47830836387863)) (node (lf 15906218125) (lf 7584194637) (lf 15772336214) (lf 15906218125)) (node (lf 56630687883271) (lf 3326221) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 9740205138888510980100) (lf 118761551593620) (lf 15771762704) (lf 9740205138888510980100)) (node (lf 1286173) (lf 53332689952801) (lf 548916) (lf 1286173)) (node (lf 16174686377) (lf 1657386792662171728) (lf 16107044971) (lf 16174686377)) (node (lf 12175328519692063703106) (lf 3227973) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 9887797121270329483268) (lf 119311441764505) (lf 10201423896) (lf 9887797121270329483268)) (node (lf 53328528744465) (lf 1603340847750594628) (lf 14362001475) (lf 53328528744465)) (node (lf 17181409456) (lf 1007707) (lf 17181409456) (lf 17181409456)) (node (lf 14832771277) (lf 3539285) (lf 14832771277) (lf 14832771277))) (node (node (lf 1220629) (lf 136903761928345) (lf 11275583518) (lf 1220629)) (node (lf 15637749897) (lf 136904835899561) (lf 123158724870216) (lf 15637749897)) (node (lf 97926681079912863791333380) (lf 141303956250849) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1712209) (lf 3506533) (lf 1712209) (lf 1712209)))) (node (node (node (lf 10000343173) (lf 5839167571) (lf 3473789) (lf 10000343173)) (node (lf 1677910025) (lf 123710025195735) (lf 1376323) (lf 1677910025)) (node (lf 1433743) (lf 132507057823949) (lf 15033221216) (lf 1433743)) (node (lf 963883583311200390) (lf 3440925) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 110512261111943) (lf 1540282755446358086) (lf 86871619387416) (lf 110512261111943)) (node (lf 990895282651824268) (lf 1585320401457250336) (lf 14362001460) (lf 990895282651824268)) (node (lf 33538661720085) (lf 132507192074417) (lf 136355548954736) (lf 33538661720085)) (node (lf 1925325) (lf 3457353) (lf 1925325) (lf 1925325))) (node (node (lf 43432789811215) (lf 136903762043081) (lf 86871887822876) (lf 43432789811215)) (node (lf 55528894275589) (lf 129757943210180) (lf 15301640259) (lf 55528894275589)) (node (lf 565315) (lf 208915397443644) (lf 565315) (lf 565315)) (node (lf 15906480269) (lf 3490135) (lf 15906480269) (lf 15906480269))) (node (node (lf 46731190542357) (lf 14967087323) (lf 125354929586206) (lf 46731190542357)) (node (lf 10994736881380318609442) (lf 132506789159081) (lf 131954818023496) (lf 10994736881380318609442)) (node (lf 125908377215173) (lf 3162371) (lf 125908377215173) (lf 125908377215173)) (node (lf 62128917192777) (lf 3457383) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1122439) (lf 1744981) (lf 83572547584016) (lf 1122439)) (node (lf 14496768148) (lf 15101321423) (lf 14362673238) (lf 14496768148)) (node (lf 11879702697) (lf 1080994218401956012) (lf 15301656676) (lf 11879702697)) (node (lf 1477224663142154248) (lf 3391797) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 110511187370117) (lf 122060287959238) (lf 10201096216) (lf 110511187370117)) (node (lf 122056462254222) (lf 141302345474257) (lf 876596) (lf 122056462254222)) (node (lf 1548349) (lf 1007699) (lf 1548349) (lf 1548349)) (node (lf 1794243) (lf 3293515) (lf 1794243) (lf 1794243))) (node (node (lf 927837190414786694) (lf 136904298930389) (lf 13087506460) (lf 927837190414786694)) (node (lf 125905424130181) (lf 129757741613220) (lf 1597547) (lf 125905424130181)) (node (lf 1614019) (lf 2097390) (lf 1614019) (lf 1614019)) (node (lf 14966989007) (lf 3440993) (lf 14966989007) (lf 14966989007))) (node (node (lf 86321931657349) (lf 123709890928845) (lf 1376291) (lf 86321931657349)) (node (lf 3288703013) (lf 893035) (lf 125358553464916) (lf 3288703013)) (node (lf 117111747289221) (lf 3416479) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709085573321) (lf 3252619) (lf 123709085573321) (lf 123709085573321))))))
set_option maxRecDepth 65536 in
private def p2569989 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da29cc187046d 0x8e229dc18b051e 0xcfc110453d842e 0xe0c20a83cb06aa) (w 0xb541f583ed0702 0xb2216ac30b02d2 0x104c1f4438386da 0x1506153823e8a7f)) (q (w 0x10422a1c41d07a1 0x151e1ee85458826 0x152e159854986aa 0x2d202fc11b00bd) (w 0x64412240ad815a 0x9bc27540b58536 0x994283424584ce 0x12d2122c24509f2))) (q (q (w 0xf1214dc4b304ca 0xe5a2a6c3d1083a 0x12821cbc3a1080e 0xf6a2a7c49d04c2) (w 0xdb41614551883a 0x13bc13284fc8aa7 0x9ac13084ea8aab 0xbe41a645558aaa)) (q (w 0x15661a082d28aaf 0xf742adc413078d 0x157e17882d68abb 0x4e22a8c55107a1) (w 0xf8a1cbc0b3072e 0x101c1e443e387ca 0x158e09280fc8ac3 0xefa2b2c2f90695)))) (q (q (q (w 0x3dc0d7839d07b2 0x15a60c980088acf 0x15ae22e80810969 0x221cfc413073d) (w 0xff41e544e989d2 0xf941e6456d87da 0x15a60b085688adf 0x100a2b8c4070809)) (q (w 0x10741f945738ab6 0x3da2bac3e707e7 0x7540e140f7873a 0xb1c16481e504ee) (w 0xe76097815283ab 0x10522bbc2a10181 0x33415a4579880e 0xf7c20383b4856b))) (q (q (w 0xc7a1dac2b7033e 0x15ee16b82dd0216 0xc7c084810b01e9 0x42e2a482b08213) (w 0x15261bf841106b1 0xae42bec54706b1 0x16061ff83bc8aff 0xeca2c1c33d05a1)) (q (w 0xdea209c3c70826 0x103c1dd437b86fa 0xb3a1bec1af071a 0xf1c1f482210682) (w 0xf941eb438d86fe 0xfa603d822287af 0xae22c2c5470571 0x15f4159458783ee))))) (q (q (q (q (w 0xee61f283b88afb 0x11721cac3870729 0x158420a407780ee 0xd6419f822287cb) (w 0xe1420a83cd0ac3 0xe861d083a30702 0xe061c083c90445 0x13da1d1c113029d)) (q (w 0xd521e4c4f10616 0xe1c1d241c98392 0xe960fb819a870f 0xd621dec3bd035d) (w 0xf1c2088221067e 0xff41fd437f86fe 0xae419983e1078f 0xa94055827887c3))) (q (q (w 0xfee29f83b284f3 0xe4c1dbc3fd076d 0x1de03c80768727 0x10460fb81fd0855) (w 0xdde1bc83770001 0xf141c483d10475 0xe1420c43798446 0x8f42a882b6870b)) (q (w 0xf46133834a8713 0x4e2215c26f0699 0xc2c1aa43a18742 0x15462a882b08b13) (w 0x1822c5c0490149 0xd04170458d822e 0x67a2c8c23b0b1f 0x97c1a441fb83f6)))) (q (q (q (w 0x4c22cac3730b27 0x54c0a88115020e 0x165e2bc83ea8263 0x54c0a8810701f9) (w 0x166e14e83608b33 0x14f629e854d0445 0xd822cec14901f9 0xe4c04d459f8542)) (q (w 0xd041724393833e 0x85c0c383788b43 0x4ac09180fc86f3 0xb222d1c1530247) (w 0xf941ad45a5840a 0x101c1f543e5844e 0x101e2b682ce87d7 0xfda2d3c0a90161))) (q (q (w 0xcdc0a943f787fa 0x1534110433786be 0xfb61fe83ec8b53 0xff60518017013d) (w 0xd64202c5790809 0xdb42cd4579868a 0xd142b982228b37 0x22d5c2170ae7)) (q (w 0x61c173400186f6 0x16b616582e286f7 0xd922d7c4030689 0x45c06045b18646) (w 0x16d616582e48b67 0xdcc1a445b7830e 0x7c01180648b73 0x16f607c814a8b77)))))) (q (q (q (q (q (w 0x54a2dfc11506bd 0x85c29e45c18226 0xf341c2835c8a7b 0x6bc2c083ae870b) (w 0xc2c187816f079b 0x17e0f6805e8b03 0xca20cbc161032d 0x5840ca4329860e)) (q (w 0x60e0af8182832b 0xc7a05ac2510169 0xc14190431f860a 0x5c60ab81708643) (w 0x5b20b7c15702dd 0x34406c416d82ae 0x7560af81d481b3 0x1602084c3050211))) (q (q (w 0xe44036430585fe 0xe461dd81ae80db 0x6ba1ddc3bf035d 0xf0c0ed41af8782) (w 0x1b620e806c83b7 0xe620edc41d03b5 0x103c1c843998756 0xe6e1ff839a8723)) (q (w 0xeea1d5c3ff075d 0xea41c743af87b2 0xe9e1d483a6871f 0x221d4c4e10011) (w 0x57c00441b98372 0xeee241800882bf 0x221dfc4df0011 0x584004415582aa)))) (q (q (q (w 0x6ce0d9800882c3 0x220dfc1bf0011 0x136400443c18932 0xf6626480088787) (w 0x221ffc4cd0011 0x1344004440f89ca 0x120e26e8008883b 0x22220c4410011)) (q (w 0x12c4004449989aa 0x10a621480088963 0x70a004c45f0011 0x1c0e14005800a) (w 0x70e1b58336800f 0x13a2182c1570609 0xcde29a8005000e 0x117e14c829f000d))) (q (q (w 0x6aa264c0830781 0x12f20d5c20f05ee 0x1b2266c4b3030e 0xaa41b0406d814e) (w 0x13461d6816c814f 0x1514168833d06a9 0x7dc0d044d58a7e 0x1376126834889b3)) (q (w 0x137e094812101f9 0x13860f981f5035d 0x139629a84df0865 0x15022c0c2a3066d) (w 0xb4424545418322 0xb3a2e1c0d101a6 0x55c0ae84d70616 0x171e18584d48b8b))))) (q (q (q (q (w 0x882181c30306a9 0x9022e4c15b02ae 0xbfc18145cb8496 0x44608885ac8607) (w 0xd5a2d6c2cb059d 0x682080c3150202 0x160c08045cd83f2 0x1c1e14101862a)) (q (w 0xee42054315800a 0x173e1fb84088b07 0x143c00280070839 0x17461b583608a1f) (w 0x8061008207066d 0xe322e9c2a908e9 0x71c167438d8616 0x17560ba81ac838f))) (q (q (w 0x17322ebc34f06a9 0xc4c16745cd805a 0x54033416782ce 0xa4c15b401580d2) (w 0xc4e19182e280cf 0xd642ecc33d06ca 0x100c200854507e6 0xcfc2bc45db868a)) (q (w 0xf7c2b883448af3 0xac22b8c2b307bf 0x6d414245dd83ee 0xca41af42858512) (w 0x28a2efc29f0513 0xd41e045e184d6 0xf022f0c5e1007e 0x8426445e3803e)))) (q (q (q (w 0x132604f80a30486 0xf922f2c1870949 0xd6a1f2c33d0682 0x15bc20b8227067e) (w 0x179e16783ef07da 0xcfc1f7856f044d 0x89e1f2835b059e 0xb3e156854f0145)) (q (w 0x16621adc26d0b71 0x127a1f2c36d0b82 0x1bc05182550b56 0xb3c1ad84ad013a) (w 0xfbe2548122859f 0x1bc2d5459982a6 0x178e1fe85e28b83 0xfa422d85bf0b39))) (q (q (w 0x54c10b84a9092a 0xd14201855b06da 0xd6c256836d02a2 0x7760ee823e8b7f) (w 0x54c1f780630426 0xa7416382c3039e 0xdb42df849f04aa 0x1272031c2cf0bc2)) (q (w 0xab4031854f0992 0x7bc2f2819e8427 0xfbe1b682c70587 0xf02161c0270585) (w 0xe0c13f845f000a 0xfbc14c829f0586 0x102c1dc80270952 0x126c109849f068a))))))) (q (q (q (q (q (q (w 0x153c24e82cf0bc2 0x165425682ad00c6 0xd22031c063093a 0x150c11c421386d2) (w 0xada161c2b307b6 0xcfc2be42b787be 0xf742ad83e9028a 0x178c05142cf8566)) (q (w 0xfbe037809e8707 0x117e012811901cd 0x138215bc1f7056d 0x61c1c4438f871e) (w 0x6521c4c1f70522 0x138612084c983ca 0x272161c33f0585 0xd404e454f807e))) (q (q (w 0xddc1d6816e8b2b 0x16162c2835c82df 0x39a02fc05f06c9 0x11bc0608023022e) (w 0x9942e0849c8b7f 0x9bc2568259093e 0x17842ca83c08bc3 0x153e1c185e10a9e)) (q (w 0xd822cac3df0561 0x178e1b485e18516 0xfa42ad83dd0562 0x96c24f8495042e) (w 0x7dc1c18267093a 0x18c250854f0936 0xa2c06285be8707 0x12b41ef82b10572)))) (q (q (q (w 0x153c24d81f70706 0x17a1c1c0630942 0x45c2ce814d09be 0x17e25480c10046) (w 0x127c1b2845f048d 0xa2c02f846f0522 0x12840fb85950942 0x12b41c1845b00c6)) (q (w 0x167202fc54f0936 0xda40a981510226 0x12a41c1845b00be 0x5a42d4853880bf) (w 0x44e0a4814c80c7 0x168a08bc5a10a71 0x17c25584a906d6 0xe0e14585d080bf))) (q (q (w 0x14fc112813505a5 0x10041a2445b8ab6 0xd9c174834688bf 0x153e19e82e488df) (w 0xd1a2d0c1eb0651 0x46419441c38386 0xbf62cc82fc8233 0x125420a80790701)) (q (w 0x85c0a8813f06ba 0x98c12b849d093e 0xc2c1b4805f0876 0xda41a482f30956) (w 0xd1a1c0c369068e 0xb3417e459986d2 0xbf61c0859906d2 0xe06256813b0929))))) (q (q (q (q (w 0xbf602f843b05fa 0xfcc19e831306bd 0x15f409f81508627 0xac41ed84a50626) (w 0xd1c176849b03ee 0x128c23784ab06d2 0x137c0a942ed85fa 0x12a4067842505fb)) (q (w 0xda4176805f0876 0xbb602f843b0702 0xf5c0cf80970479 0x4542ce43138772) (w 0x4560a9815106c6 0xbb21ebc36906c1 0x17c21d83810bc6 0xe060bb822a85db))) (q (q (w 0xfcc2c8457d84ba 0x83c19d45918a86 0xbb42dc84a08b53 0x10ec24a813b095a) (w 0x25c11d45bf80be 0x116c1d983d3033a 0x12940b482cb030e 0x9a424d82e90946)) (q (w 0x1274129849f042e 0xbb425083730b26 0x10ec24a813b095a 0x12841b9834700be) (w 0x125409d84ad05da 0x8da04bc05f0876 0x7ea1e9c5430bc2 0x54c26f8425005a)))) (q (q (q (w 0x12940c383d30762 0x127c10b80970956 0x16fc13482530936 0xdcc2c9849d0952) (w 0x4ec25682ed0942 0x17e02f843b092a 0xb4204bc1690451 0x151c1ae42698596)) (q (w 0xdce187858705db 0x8b6115801b0459 0xf4e1b1811b0181 0x109604281790465) (w 0xe960ab81590749 0x136a0cec5830339 0xa841b1443b8b6a 0x3661cd80d888b7))) (q (q (w 0x79612081e50485 0x17221cdc32305c1 0xfec2e244a38a9a 0xfee0ab81590336) (w 0xd12252c26f0ac9 0x151e1d283b90816 0xc7a162c2a10589 0x6741a2431f821e)) (q (w 0x5520cec15702b2 0xaca2a6c033007a 0x9c0ce45658522 0x6b20cec4c70146) (w 0xd40514583841e 0xe942dc84d28b27 0x8922dfc3cb076e 0x55c0ad85bf07de)))))) (q (q (q (q (q (w 0x15340514225898e 0x151c26943ef892e 0x1536037809c8a8f 0x10042dfc3f305c9) (w 0x17860ae8159068a 0xb5a2f2c55b0b91 0xa2c1b08365066a 0x56e0ad8159046e)) (q (w 0x56a19ac5e109b5 0xec20adc2e90946 0x56c27183a50b7e 0x134c26784c70996) (w 0x9b412d826f04ce 0xfbc26d833509ce 0xfea0adc15d02b2 0x15b42e443ef83ee))) (q (q (w 0x99c10943fb8b8a 0x56c1fd84cb0947 0x10041f9843a87f7 0x5641fd84e7068a) (w 0x16d21fdc15b09ae 0x136c22f815907e6 0x117e13383488877 0xd9c22f85c90995)) (q (w 0x5740ac85bf078a 0x10ec273845f89b6 0x56c26b83fb09c6 0xfee2e7834482b7) (w 0x282267c0270145 0x67200cc0190036 0x84c273815b02ee 0x9842a384e68037)))) (q (q (q (w 0x5dc263801b04ce 0xb9426d401b82b6 0xf9c1f9815d02b2 0xf4200dc01b0b8a) (w 0x3142b8415d85ea 0x57421d84e6833b 0x57624b801b09c6 0x139a1e8c2e907a1)) (q (w 0x57426b83d1066a 0x28a00dc01b09c6 0x894271415d803e 0x640c1834b05d2) (w 0x60e00d84cb02b6 0x131c1f7845f09c5 0xe942f283b2844b 0x132c112846f09c6))) (q (q (w 0x60a00dc4c70036 0x6e00d84d304da 0x9bc00c859302a9 0x139a00cc01b02b6) (w 0x28a00cc0190bc2 0x6426d401b84b2 0x56e03f83fe8033 0x65a0c1c11f0ac5)) (q (w 0x68c0d681e70042 0x89618783548043 0x46e08d81ed0651 0x1212136c2f908fd) (w 0xbe4245849105aa 0x34c0c382e48653 0xb4a1a5c48d066b 0x34e06980d102d2))))) (q (q (q (q (w 0x122a19ac3fb0669 0xd9c1a342d585aa 0xb54248436785ea 0xb5606882f505de) (w 0x20409c814508b1 0xe9624080d100de 0x11fc1cf82650b16 0x12321e8c487090a)) (q (w 0x99c04f4335866a 0xe7c1d283350926 0x124219ac3d1090e 0xbd424585c30616) (w 0x14fc23f859905de 0xe9609d8492873f 0xcd421c8481073e 0xe7e0638564866b))) (q (q (w 0x3d21e8c13b0871 0xfbe01e83e781b6 0x38c0c183bb01fa 0x16ba1fdc48f01ca) (w 0x1664249443b866a 0x9b4242445f8876 0xcd41fa845f0696 0x34a136c43b0926)) (q (w 0x122c24685b70aea 0x34e17982e9090a 0x1bc04e80ef07f5 0x85c2d7855b0446) (w 0xe82077c47f04da 0x1204068814500f6 0x34c177832885d3 0x346136859901a2)))) (q (q (q (w 0x34e23f80ef0926 0x10e41d280d108fd 0x9c2068c48101a6 0x34e04f809d0092) (w 0x3be08e813f029d 0x1224136c36909b9 0xb54242432981a2 0xca4243847f05f2)) (q (w 0x16740a642d58b32 0x123c1fd80e301da 0x121c174845908fe 0x10e40688489049e) (w 0x120416a84930276 0x28c00f83ba81a3 0x124c1e880d107fa 0x10fa00fc48105aa))) (q (q (w 0x75c18f40198032 0x3b6125838081a3 0x1b216ac13b0031 0x3fc080406d80e2) (w 0x12b4023843280e3 0x12b401b84e881ff 0x40600f816e806f 0x5be0fb830b0b09)) (q (w 0xf72174c5230629 0xc56185858709aa 0x115a18fc2610149 0x1082194c423019a) (w 0xca619480c50192 0xcd60fe81f909ed 0x10bc00380050851 0x23c14a82388697)))))))) (q (q (q (q (q (q (q (w 0xa5600f83768473 0x3da000c01f0001 0x7c2b340f7803e 0x11541278512803f) (w 0x934133844686ef 0x96c222437786ee 0x1fc274438189f6 0xd0c1bb8380874b)) (q (w 0xeee0fb85368703 0xbe01782950715 0x146400280070931 0xe2e00081ae852b) (w 0xf4603c807508c5 0xe426f805300c9 0xa3c14683bc87eb 0x108e07180fc87f7))) (q (q (w 0x692217c1650715 0x5e0bc8233002e 0x10e60a2830b0bcd 0xd7a21dc13b0981) (w 0xc1c1af443f86d2 0xd9414582b088b3 0x14d41a2840b07c6 0xa540fe8307087e)) (q (w 0x6f41a5845906da 0x14c409681b70382 0x66a0dbc4a9025e 0x1fc04e41bd830e) (w 0x45e0c381168383 0x45a1a5c0250485 0x65208bc54307e6 0xc9c00f4459804a)))) (q (q (q (w 0xac41c683dc803f 0xc1c21f432782d2 0x8bc0408286860f 0x20404f445f8456) (w 0xc1c21d8534813f 0x244000430788a2 0x5041ab40018116 0x12c035408b86a2)) (q (w 0xd5e1b683628123 0x70221dc33d05c5 0x3941d48451807a 0x3ec0a6814b0952) (w 0x28207dc307036e 0x5a42ac40a18106 0x6de0ca82468297 0xb12183c24f0481))) (q (q (w 0x7b41b242c586da 0x3ec07e41ed8182 0x75607d81d481fb 0x16721d4c0fb0af5) (w 0x3ec002447f81f6 0x120607d84de800b 0x48a003c0fb000d 0x3ec2d1412381f6)) (q (w 0xbf607d82fc890b 0xf9208ac0fb0229 0x3ec0c143e581f6 0x108e07d84228307) (w 0x130a07dc0fb07e9 0xdac1ce43f586d6 0x12261b68360890f 0x54c0a8811f08fd))))) (q (q (q (q (w 0x16aa246c36d0917 0xbdc2c1448f80f6 0x60c0a644918092 0x37418c82d88927) (w 0x4740a642d985d6 0x87c2e080d28633 0x12e224bc343046a 0x6aa254c44900f2)) (q (w 0x12420d5c26b0092 0xb2c169449184d6 0x10d403d843c85a7 0xc8c1b1407780ee) (w 0xf4e1e980fc86c7 0x120a260c2f70b51 0x16c03244c7830e 0x19609d844880b7))) (q (q (w 0xd9203fc07f0931 0x44a24cc0c10236 0x16ac03b8423024a 0xab424b407780be) (w 0x54a03bc07700be 0x12e41b681138306 0x125e03b818380be 0xce2265c1ef0341)) (q (w 0x125a19cc20f05ee 0x34a269c07700ca 0x394247846500fe 0x12841a18235043e) (w 0xf9424b807709a6 0x1fe0b5842e80ef 0x72217c13b0881 0x44a16dc2db01a2)))) (q (q (q (w 0x44e03b84c506d2 0x2fa247c28b0b61 0x65c0d340bf8236 0x80c1068336892f) (w 0xa9615283368943 0x8821b7c36f0699 0x83c0ea4407880e 0xcda0d5c4910356)) (q (w 0xa920eac299053e 0x5a420342a58556 0x12461378556880f 0x18a000c001035d) (w 0xdb428e4063842e 0x124a269c36900ee 0x4cc1ae4493827e 0x14ec1d381ae89af))) (q (q (w 0x14b409e834f061e 0x139c249835906ba 0x10641e285430a6e 0x34c03782230ade) (w 0x87c11a82ad08aa 0x134c1b580d3842e 0x1764296413d80ee 0xa2c0d7c49306b2)) (q (w 0x10641e283f30a7a 0x85c03c82230ade 0xe9e03b8113027a 0x6bc14580950565) (w 0x10641e283f3074e 0x88c2ad83dd0ade 0x134c09e821700f2 0x14e204ac0770226)))))) (q (q (q (q (q (w 0xae209ec1f70aa2 0x2520d7c0cf03fa 0x177c1b0409586d2 0xe9e24581510b7a) (w 0x124e111855d0561 0xe7406983a70a39 0xcea069c077012a 0x2541ce4207840e)) (q (w 0xe7404a83a6873b 0x10cc0968152874f 0x88c2ad83dd035e 0xe7429b83a70a3a) (w 0x44c10b80d300f2 0xd1a069c077012a 0x5141c243a785de 0x1244279438587d2))) (q (q (w 0x122c23044d3889a 0xf5a1c2c3c9070a 0x54c08f843f0b42 0x2561ce80d3012a) (w 0x34e0c7818b0715 0x1fa17ec2fd0859 0xe9c02f407f82ae 0x1400383d88717)) (q (w 0x7e192801e873b 0x167a0adc08102b5 0x87411c44db86da 0x4060ab8100843b) (w 0x34a0d5c26b0355 0xc0400f40d382b2 0x56603d8438803f 0x2da11cc2f30855)))) (q (q (q (w 0x30205bc051010a 0x77c034426b80ba 0x57a0efc05d0182 0xbce0c0817d000e) (w 0x13e2180c3ad02e1 0x28a016c433005a 0x440b8442b84ca 0xfea0b8c19f0336)) (q (w 0x69a21cc1710756 0x5320d3c2f102ee 0x15ac05244dd825a 0xe360b4838c89bf) (w 0x12fa01fc03f0141 0x15b42d640a18276 0xe9c2908169012e 0x129c03c82ff06d2))) (q (q (w 0x140c109825709ea 0x28429984bf04da 0x28622785290a1a 0xbfe1a583fd077d) (w 0x14cc1a284050605 0x143405082ff04b6 0x27e127809e8143 0x17a0f4c1e90181)) (q (w 0xbdc02f42eb85d6 0x7360e6804e85ff 0x144a181c13b0889 0xd821a5c4470276) (w 0x5a42d642998532 0x129e178805e880b 0x12ca13cc27d04f1 0x1212022c427008a))))) (q (q (q (q (w 0x7e41da44f586e2 0x49c1f783fe876b 0x127417a80e50846 0x10fc0f58118824f) (w 0x49e09381eb87ae 0xf021ebc3710691 0x95416342ef85de 0xc2c1968170858f)) (q (w 0xfbe17b83c0865b 0x93c18384c90485 0x66e0c2819a860f 0x169221fc1450011) (w 0xdc411c44c984fe 0xdb414e82c68473 0xc9e0fb8326858f 0x15ca281c2810465))) (q (q (w 0x94c11f450d8af2 0x14661548246847f 0x90a177c2ef0751 0x7dc2ca452182c2) (w 0x96414a84e907b2 0x6fc0dc825504b6 0x91c290828b0366 0x4ec274452382c2)) (q (w 0x926124822a8a53 0xcda298c13b0961 0x57c195853105de 0x11040d981bf0372) (w 0x26415c42ef8a46 0xe341d983dd09b2 0x148c220816903ee 0x13a204cc2ef0786)))) (q (q (q (w 0xece13682ef8a62 0xda412b855700bd 0xe74298833704af 0x11041d983ff0132) (w 0x6cc0df81b90a46 0xa7411f82ee8133 0x26414a423f82c2 0x6e42918441047e)) (q (w 0xea204cc1b3037e 0x10bc274423f85e2 0x6fc1ce826304ca 0xd72131c1b30372) (w 0x51418584030a8a 0x98c11542ef868a 0x11c10a43b382be 0x10ba10ac1a30352))) (q (q (w 0xbe427482870102 0x5840af832b042a 0x6cc0dc81bf073a 0xcba040c3b30782) (w 0xd7420b83c706c6 0xafc17883c30616 0x6940d481ef0576 0x2404381450092)) (q (w 0x57c11780810502 0xecc1e0839d02c2 0x98c0df81b30372 0xf041df80948103) (w 0x264040850f07fe 0x12c40dc81b3037e 0xda407182888103 0x117a043c32b0372))))))) (q (q (q (q (q (q (w 0x21c1e0421584ce 0x12c42208529010f 0x7dc14682b0845f 0xeac263817084c7) (w 0xac4144c30f07f6 0x5541df858906aa 0xee4201854500ee 0x143c1a2840b07c6)) (q (w 0x6fc0d981b90132 0x2040fb808709d2 0xa54130822a8577 0x1dc1ff822f0576) (w 0x264287808709d2 0x57c0df81b30372 0xa0421f83588457 0xaec14a84b10456))) (q (q (w 0x100c2a2807707fe 0x6e404c850f068a 0x21c27481bf0366 0x8c418f82868457) (w 0x4e402f806f01e6 0xba41d482df01aa 0x5141ae83090616 0xffc0af832b0012)) (q (w 0x1514206838700ee 0x26428783450806 0x13a40df81b30372 0xa22004c22f010e) (w 0x5541df835d0616 0xee4201854500ee 0x102c1f181f70562 0x143c04384e9068a)))) (q (q (q (w 0x6fc0d981b90132 0xc6419940f38102 0x7dc079813f06a6 0x2041a28409078e) (w 0x3ce04384e90456 0x3cc14a82610a05 0xffc0af800902b6 0x143c04384e900ee)) (q (w 0x6fc0d981b90132 0x6f2004c4b1045e 0x21e10b82210826 0xd5419f833d080d) (w 0x14fc0a582208133 0x48423f40f38ab6 0x52e06383888243 0x556141827d0009))) (q (q (w 0x51e0a3831106b9 0x4e2110c2970481 0xc2c13483f1070e 0x81e18d82068273) (w 0x6ee0d881bb050d 0x8ae2b481910009 0x8be20a83eb0809 0x125201ec03d00bd)) (q (w 0x44c25a426985f2 0x4c6098835e8227 0x12da140c2f500bd 0x16e4129825f0226) (w 0xfe4172411380be 0x133425e83130596 0x9b425184b7087a 0x6640fb8327096a))))) (q (q (q (q (w 0xe9c25d81130972 0xd9c261411386d2 0x125426285e30226 0xff401a80808227) (w 0x16b201ac4b30146 0x9a41a340818616 0x131408984b306d2 0x9a6091814e8227)) (q (w 0x9b61c683dd0b0d 0x54204cc22f0131 0xd92090c1530242 0x7f415a40bf817e) (w 0x11e023805e82a3 0x17a117c36b0675 0xd0c08940438086 0x3940f481948227))) (q (q (w 0x7a6004840e832b 0x12da144c2f305ad 0xad625a84c500ee 0xd9201fc265007d) (w 0xcda15dc33d0736 0x73215fc27b04fe 0xdd40d54105820a 0x73615381dc8357)) (q (w 0x3ca0eec2ab03d9 0x140f440f382d2 0xb5e16c80fc83db 0xf9a13dc27b0af9) (w 0x37c07a42d98082 0xba62de83a285cb 0x1fa055c0ab017d 0x8a411182190436)))) (q (q (q (w 0x2fe12c859280ff 0x86e0fe80c90571 0xf8c158848f0661 0xbce20483c70816) (w 0xc4e25980450035 0x8ca18cc39109a1 0x1042ea417f82fe 0xf7419f85488467)) (q (w 0xa661b682988637 0x172a08bc2af022d 0x11426f431f8552 0x10f406480c50536) (w 0x116148839f0566 0x11214dc1f707e9 0x1174090829b00ee 0xacc06480c5084e))) (q (q (w 0xa4408984c50562 0x11608984c507be 0xc9e26184870929 0xd1420583e30436) (w 0x176a1a3c113098a 0x12f4096814d027e 0xd1c2138113098a 0x482096c4950516)) (q (w 0x10f422e83130536 0xacc15880c7018a 0x11425b8347084e 0xd142624045825a) (w 0xf8c022412d8226 0x130a022c12d0816 0xae40fb812d8706 0xa6e20583e30566)))))) (q (q (q (q (q (w 0x91c011819501cd 0x8e15480c10b66 0x39e0cc804508e2 0xf8c20081170561) (w 0x12dc14d84bd0816 0x89421c411781ce 0xabc09682bb0b12 0x1dc26681170516)) (q (w 0x12bc25f80e7096e 0x10041f984030a8a 0x13140cc840b0772 0x39e14d84bd0226) (w 0x126208bc2a90ba1 0xcac02284710176 0xa2c15940bb864e 0x11c405d80bd025b))) (q (q (w 0x2ee20583e3008a 0x30420583e30259 0x2ee02284710176 0x125426e81490845) (w 0x32c22e80cf084e 0x99401a40bb8176 0x12cc24c82a9056a 0x44c193832b01ce)) (q (w 0x11423880bb087a 0x11607182d6806b 0xd1205dc04105c9 0xd608984c5006a) (w 0x60a05ec08f0479 0x4840984035806a 0x682073c36d091a 0x120402d402b8056)))) (q (q (q (w 0xa9c2c0405b88fe 0xfa419f857e8227 0xae41ee855b028a 0x9bc27a84f6825b) (w 0xd3417a849a8263 0x52609884f706e2 0x8e40c1c3fd03d1 0x4c609881490b26)) (q (w 0x16620a4c2a306c1 0x7a20cac4ab05f2 0x65427b41a1810a 0xa8c120419589ea) (w 0x65409d85368473 0x96405f8182847b 0x60e245805e817f 0x90605f80770a21))) (q (q (w 0x99401f859303d1 0x8f422982410a0a 0xd427b81950a6e 0x90609d8034847b) (w 0x2ec11982d90641 0x17c09782f70b52 0x3f2119c20f06ea 0x944119426f85d2)) (q (w 0x4ae09582068537 0x81e24f80770939 0xc17b8041092d 0x111a0bac1750362) (w 0x81a157c44500ee 0x5d614d820f02ea 0x97413f8197002d 0xc10781b102ea))))) (q (q (q (q (w 0x97411940178536 0xb6405d832082eb 0xdd409782f70982 0xa6c00b8175040e) (w 0x5dc0104017847a 0x4340a7402184ba 0xbdc10780210642 0x17c09784c10672)) (q (w 0x904157402186ea 0x8f402f81ab0042 0x1c0af81a28043 0x94405a82210456) (w 0x88405a80068177 0xfbc05d40b584a2 0x8f401080b5041e 0x4ac1374017802e))) (q (q (w 0x81c1ba82f70916 0x8412e84c88043 0x8f41ba80170b36 0x861208442802f) (w 0x8205ac13b0885 0xcc24d4021802e 0x15541fe80a307b2 0x5c01082ad043e)) (q (w 0x5741fe85208177 0x1dc276802104aa 0x5e00b80bb09d6 0x17a010c1450a19) (w 0x104c11440bb81ca 0x37e06f805e821b 0x5fa095c1e10421 0x4b2097c00502aa)))) (q (q (q (w 0x1c0f6414f83f2 0x5fe19a843082eb 0xc020d1c20502e9 0xc3c0b841ab8722) (w 0x6140ed41718616 0x76e155826a830b 0xb1a095c12b06c9 0x106c2b041cd839a)) (q (w 0xbc425641e1879e 0x7841cc80b283db 0x81e12a8238840b 0x83e13e828302e9) (w 0x6ca0d1c1ff0345 0x76c060833700b2 0x73c19b40598156 0x109427440ab84ee))) (q (q (w 0xc2c17681508183 0x80410485370866 0x51414582390226 0xa5c2c181a28227) (w 0x544089851c82a3 0x3b429380c108da 0x6440c980ab006a 0x89a055c24b0352)) (q (w 0x1502060c5ad0b2e 0x14cc04a41138496 0x27204ac077095a 0x3942564151874a) (w 0x1144256419189d2 0x3f407184ac8327 0xdac1dd812c83ff 0x41e062810702a6))))))))) (q (q (q (q (q (q (q (q (w 0x41c0a6814f09c9 0x64c23680c503fe 0x6441fe82550a3a 0x154a04ac0950a26) (w 0x41e14e82c7039e 0xe0404cc30b0131 0x142c1d383490a12 0x6462a683a0829f)) (q (w 0x53a0c9c3ed05a5 0xd9c276851106d2 0x127c2898093094a 0x7fe1b58484829f) (w 0x38416f810f0039 0x43e0e7828681c3 0x17a022c04500bd 0xde01b80418082))) (q (q (w 0x9ec0d181ed0359 0x1140bb851d04ba 0x2ac2e541a3806e 0xdc0bb824b035a) (w 0x73c1d440ab85e2 0x69c0128196839f 0x17c17880ab039e 0x1140bb80af0376)) (q (w 0x960d182ad006e 0x1140bb823f00bd 0x96012846d0506 0x150c1f9858f046d) (w 0x2ae14783250316 0x6c40e88197034d 0x157c17880450212 0x3b401b817701ca)))) (q (q (q (w 0x17a012c4ad004a 0x108c02f4037823e 0x5a40c983ca808b 0x37402f40af812e) (w 0x3961a7835881bb 0x1124084c11d05e5 0x47622980e7029a 0xae2045c08b01ed)) (q (w 0x17a066c1fd019a 0xcc02f40f581ea 0xacc06285d281ef 0x10440bf411f8516) (w 0xff401981e882ff 0x62e2af805e8067 0x14aa0c9c5e30bb9 0x156c1ee819303fe))) (q (q (w 0xd403d82170446 0x64c1ad85168327 0x64c0c184688327 0x134c02f418386d2) (w 0x60e1b480930306 0xd41d384910709 0x17c098832b06d2 0xcac0f54131842e)) (q (w 0x65e27a85248327 0x18a0d1c46f03d5 0x64c0d181970bc6 0xf5a031c1310306) (w 0xd0c031814f04b6 0x1ac0f180608263 0xe407c812901f6 0x96c01980a28073))))) (q (q (q (q (w 0xd0c031814f00be 0xce25181270262 0x6a2030c14506b9 0x9540e6406385fe) (w 0x3ee12683d681f3 0x41a093c085025d 0xc01c410784aa 0xe60ab83188007)) (q (w 0x17a094c30f0659 0x36c02f4125824a 0x3c6078805e81b7 0x17a024c04900bd) (w 0xc402f403b8076 0x38e071805e8063 0x17a074c0e900bd 0x14c4220405f81d6))) (q (q (w 0x7a423784e881d7 0x1a428c858c825f 0x7bc0fc84290086 0xd1420583e30562) (w 0x91c1ec82950516 0x148412c82550246 0x6fc0d9816103d2 0x1a609780eb0372)) (q (w 0x3ac12c80490351 0x7a40af83d905fe 0x12403140eb82c2 0x4be17582dc80c7) (w 0xd7a098c2650351 0xfcc173832306d6 0x10740c383450802 0xf640f48483060e)))) (q (q (q (w 0x584074805f0262 0x99c1b740e982be 0x7a407484e9042a 0x17c0df81b302be) (w 0x13a40e181e880bf 0x18a074c4e906e2 0x1dc20e406384ca 0xffc0cc80eb0263)) (q (w 0x7a40af816100c6 0xc1c2db841c80c7 0xf641a2840107e6 0x17c097406380c6) (w 0x120a02fc15f03d2 0x17e02f83c300c6 0x3cc1bf8137012d 0xf0c2d781690ab6))) (q (q (w 0xffc09880eb00d2 0x13a202fc03500be 0x10bc02fc05f0066 0xc24265822e80c7) (w 0x3d406083b7004e 0x25c06a81330796 0x48c0ca8169015e 0x17c22080790012)) (q (w 0x7a414080690786 0x2603184e90906 0x7a400480fb07fd 0x9e071847e8013) (w 0x242944063829a 0x3a2004c05f0882 0x17c22081e90276 0xe5a060c03500d3)))))) (q (q (q (q (q (w 0x19a006c00f001a 0x5ec16d400f83e6 0x61c05e406781be 0xcea071c4f90a26) (w 0x3a6091837505d6 0x3ae219802d03f5 0x75c0da81b10511 0xb7c078815281e7)) (q (w 0xdb407981d702fa 0x3ae07584f881e3 0x1ac01d80310181 0xa2c191835680d7) (w 0x61c04780bd0b22 0x74416240bd8a86 0xb0415e83d281e7 0x2f423e80f303b2))) (q (q (w 0x37416f40f38a5a 0x3ac1d880f3063a 0x37627c852d030e 0x3a6105831701d1) (w 0x5f413f80f103b1 0x12840e980dc81e3 0x98422a81b501e2 0x9fc0be82490a26)) (q (w 0x97c074853704ba 0x2f4162847c81bb 0x14b40c380eb0762 0x120403540bd89f2) (w 0x3740e880d1017a 0x144c12e80e90a6e 0x115413f817d0492 0x1162035c25f04c2)))) (q (q (q (w 0x109205ec24303ca 0x138412140d182aa 0x3a605d80c081bb 0x412001c0530005) (w 0x2cc054801306fa 0x41c0ba40538162 0x1a2078c0f90292 0x3e41038005000e)) (q (w 0x1406040f3820e 0xf40344005800e 0xc940c2400781ee 0x3de0c682e0807b) (w 0x2ec00480070381 0x86c21040f9806a 0x8207dc46508d6 0xc07d402180f6))) (q (q (w 0x2ec07c8009008a 0xf8c01a80210172 0x115a001c3450816 0x8400180f90046) (w 0x4240a64003806a 0x7dc013811c8013 0x8409d8453086a 0xd405a834500ca)) (q (w 0x9a2001c1ff0006 0x8e1b58435004e 0x8409d80e70869 0xc01a836d01e2) (w 0x4ec0108022816b 0xd400180f3016a 0x51408f85da8007 0xf8c27e80f908c6))))) (q (q (q (q (w 0xc28083450816 0x8601a80030606 0xc01080f30605 0x1c0514003806a) (w 0x1dc1a1834b0043 0xc1a182710006 0x7dc267819e8047 0x102c1dc818709fa)) (q (w 0x141205ac303068a 0x140427d80b503fe 0xd0c138802309d6 0xe01a83e50006) (w 0x12404e80bb02b5 0xef4187835c8047 0x15142b040b581ca 0x7c17140f18ab6))) (q (q (w 0xcfc1a082190392 0x8a411181410286 0x100c2a2855b01e2 0x3e61a2840107e6) (w 0xcf4080832501ed 0xd741ac830f060a 0x3962a2837f01ca 0x2207bc4810299)) (q (w 0x4fc07b841f03fa 0x3e4039807d01ca 0xd14201840107e6 0xb3411e8019089a) (w 0x9c07b40098276 0x6640048064804f 0xa004c003017e 0x151426b4073817e)))) (q (q (q (w 0xd14185840309aa 0x24039813b0896 0x166c0018199047a 0x19c03780f88013) (w 0xb5402480bb00d2 0x1dc2858199047a 0xd2c00184a70012 0x19e00480770686)) (q (w 0xd7419f81370445 0x156c2c4830b0b8e 0x100c03385090a8a 0x8f40048077068a) (w 0x112004c0030332 0x37c07a8067824a 0x120402380f480df 0x26004803480e7))) (q (q (w 0x2400180230605 0x2ec03780688047 0x2418184a70092 0xbbc231406f8006) (w 0xc0cc823d0046 0xd4004806f09fe 0xec0f4400383fe 0x93c05e40098062)) (q (w 0xfc2b482428047 0x2ec0db40318496 0x91c0f3836480df 0x1be00185cb00de) (w 0x44c12580d10ad1 0x17e041805e80fb 0x93c1948043014a 0x107c02a80ac8087))))))) (q (q (q (q (q (q (w 0x68415b84370192 0x14154828b041e 0x2ec03782a70546 0x664001802308a6) (w 0x20c0ce84348107 0xa2c0018023086e 0x20e0cc806f0552 0xc04180230891)) (q (w 0x20e0cc806f053a 0x29610781a10461 0xd40ff813b0105 0x6e024801a8107) (w 0x1a2011c0230005 0x93c0ae8023007e 0x43c0d640238006 0xfe12580ed094e))) (q (q (w 0x3c09a85a70071 0xfac1f1808105a2 0x106c20a84190732 0x112c18582cb00c2) (w 0x1040a2844d007e 0x29403484350016 0x71414e821f0176 0xaa421b844f047a)) (q (w 0x20c011844302e6 0x1bc15382a3000a 0x10a005c1ff0006 0x8e127815d013e) (w 0x11c104807d0349 0x92c0b9841f086a 0x10dc22180c9018a 0xc00580050046)))) (q (q (q (w 0x1bc15382a30552 0xd409d80350106 0x20c01884ee8017 0x2c037829d0006) (w 0x1bc14e800b00ca 0x834002400b806a 0x49407e40058406 0xc603185b30047)) (q (w 0x16a01fc11906bd 0xee05b80510076 0x13e4219802d0769 0x10e05d8068805b) (w 0x10ea015c16b0055 0xd4418883f3003e 0x15fc2c283db069e 0x13e40fb858706e6))) (q (q (w 0x92c116401f89ce 0x32c2838043003e 0x14629b81450a5a 0x2c40278275071d) (w 0x7d40fe81030026 0x81416783a10732 0x51402881e1025a 0x32c29b84e70a66)) (q (w 0x115423680750a3a 0x3c0548390809f 0x5b418f83ad08fa 0x2cc05880810396) (w 0x10641cc83eb07c6 0x18406b841b082a 0x94293830b0272 0x14cc296801f0332))))) (q (q (q (q (w 0x87c03a80cb09ce 0x11b40278285028a 0x3e29b851d08aa 0xc52027c06700c5) (w 0x3a028c16f0266 0xaa007c1ff009e 0x3a015c16b021a 0x37c16d400f8b36)) (q (w 0x24c1bb80dc80b7 0x8d41bb815d046a 0x19600780638126 0x1774033c28b0931) (w 0x3c406283dd08fa 0x194283807b025a 0x11b40a284f903ee 0x3a032c5370a3a))) (q (q (w 0x3a032c0650036 0x11f408b806501e6 0x18c283800f012a 0x66a031c00f09f2) (w 0x6c031406583e2 0xf2007c04f001e 0x6e0fb829300ae 0x62404680290725)) (q (w 0xf6065812c8053 0x11d427f80c700a1 0x14141b480a70716 0xbf404c8478809f) (w 0x1461b480a70716 0xa4216801b00fd 0xf6c23b81210ab6 0x161c053846707ba)))) (q (q (q (w 0x2840fb851f007a 0xda41c5826d046a 0x33c028401b801e 0x934027801b018e) (w 0x484235401b801e 0x194063813300a6 0x59c21880a708f6 0xedc1f685cd080a)) (q (w 0x2bc1e783cb0732 0x14940b480970596 0x138c29783690716 0x934027801b0a56) (w 0x4dc0b7401b801e 0x68c27f4029862a 0x452014c0790052 0xa406385d306d2))) (q (q (w 0x6c1e880790a0a 0x112a00dc00f049a 0x3c22680990346 0x8d400d838108a6) (w 0x2400e401b801e 0x58c208804b01aa 0x56401e82050742 0x1e40448461028a)) (q (w 0x2627b844309d6 0x5fc2c280ef07c1 0x13dc02180090242 0x29c23940098596) (w 0x13c41e48009018e 0x110c27983690346 0x26007824d0036 0x5a4114856d0101)))))) (q (q (q (q (q (w 0x6c0d185148037 0x13f428b851b0952 0x94c126800909de 0x84c0074009801e) (w 0xcc00740098012 0x2600782570012 0x2600484f5001d 0x3e23f80230299)) (q (w 0x5200dc0cb003d 0x6c402e84810256 0x5613c8059024e 0xa4423e828b0061) (w 0x7600485130a3a 0xb200dc1450035 0x7a200fc433019e 0x120409380550b76))) (q (q (w 0x9e400a82ab054a 0x61c28e801f04e6 0x115400484f90a26 0x11f4047814a802b) (w 0x6c236801d002a 0x115400485130a3a 0x11f200ac4f90a6e 0x122400a401b8aee)) (q (w 0x16dc293401d8a5a 0x3ac00282c900d6 0x38c1ea83b707ee 0xa7c0ea847d057e) (w 0xa6400e828b0542 0x61c22a801506da 0x14dc29680090a26 0xa3c000400589f2)))) (q (q (q (w 0xac1bc8165051a 0x85c0fb80870926 0x11f404783788003 0x1e4000851d09b6) (w 0x13e429680050a0e 0x24289853309ce 0x242000c53708aa 0x10cc0598481008e)) (q (w 0x106c0f781fd0732 0x51406580610b0a 0xb0c085400580ea 0x152a00ac1fd019e) (w 0xec074401d8586 0x5e40428230803f 0xa7c01f402381d2 0x53409f85848053))) (q (q (w 0x10cc01b81fd019e 0x1352007c01f001e 0x6bc2c283dd0266 0x76c21981fd019e) (w 0x14236800f041e 0x149c185829108fa 0x144c22a8001004a 0x83a007c5370012)) (q (w 0x3fc00f848103be 0x32c063846d08fa 0xc2c00a801d0866 0x2428980250a4e) (w 0x77410740158a6e 0x11f4002846d0046 0x149c1858015011e 0x14dc0048513004a))))) (q (q (q (q (w 0x160008455001e 0xdb4007c0290911 0x16002851d002b 0x2d4009830b01b1) (w 0x2cc03081470742 0xf3c1cc81450196 0x1e4111856f0832 0x9c2364013842e)) (q (w 0x14ec0d784330026 0x14b429b853309ce 0x156c1ee83c50a86 0x85c22a80790446) (w 0x2428980050a0e 0x116c08d801a8027 0x34a00dc36d0172 0x63c006802f009a))) (q (q (w 0x1b411d809b0166 0x11f4047821d0186 0x139c23681450036 0xf3c1cc83950a66) (w 0x1e411183c50a86 0x39c0048513042e 0x1428380130a3a 0x115400081990a5a)) (q (w 0xc941e6400183fe 0x16199833102e2 0x149a006c42b0001 0x10cc1858073094e) (w 0x35420c80cd00c2 0x3c41d0856f07ba 0x144c10b807b07d2 0x12400685070012)))) (q (q (q (w 0x914051400d8002 0xac418d813c8027 0x14dc033801b83ee 0x7fc29680090a26) (w 0x6c289401d89f2 0x13e429b852d0012 0x7423e829103fe 0xe92004c0090a26)) (q (w 0x34236809d0176 0x4a006c0010092 0x3d406a80010322 0x3429b812305fe) (w 0x400481990092 0x2ec00381508013 0x240a2846d0002 0x41f2851c8003))) (q (q (w 0x427a81eb0003 0x1134004c13b0003 0x4a4038808a801b 0x140d583ab0222) (w 0x67c00883bd075e 0x142a78224800b 0x340558187037a 0xee41f183c704c6)) (q (w 0x102429f854507e6 0xd1420184010816 0x113c224844703ee 0x87c004801908a6) (w 0x5400080030016 0x111c0058000800b 0xc8c1bd400b8012 0xfcc002836b06be)))))))) (q (q (q (w 0x3400583450802 0x71c19740058002 0xf1c201853f061a 0x123c158400d8812) (w 0x35c01c81f5001a 0xc2c04082d10bae 0x14fc22780050596 0x102c1f184030a8a)) (q (w 0x21402d400d8012 0x3a008c0e90082 0x400b836d0656 0x3e0048449000a) (w 0x10d403083090315 0x110c0bb84030a8a 0x2ac006844b000a 0x3c1a2844d0802))) (q (q (w 0x1dc22281ff08a6 0x4e004800b0002 0x112c0bb84a70021 0x113420080ab001a) (w 0x7fc229800f068a 0x2c0008077088a 0x4c00280090886 0x382004c021000b)) (q (w 0x36c07a82fb0302 0x1c0608045024a 0x41a180bb00be 0x22003c1ff000a) (w 0xc002800704ca 0x350002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569989 : (runProg 5 (evenMask 217) (s2569989,get4 s2569989 0) p2569989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h20 h28 h44 h46 h52 h58 h59 h62 h64 h75 h80 h81 h91 h96 h115 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u19 := (R u83 Z936 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2569989 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2043,Z3858,(R (R u1 Z18 1) u5 5)⟩,⟨Z498,Z2368,(R Z3983 u90 90),Z498⟩,⟨(R u21 Z1078 21),(R u37 (R u21 Z2716 21) 37),(R Z4117 u115 115),(R u21 Z1078 21)⟩,⟨Z1758,Z3333,Z1758,Z1758⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3896,(R u65 Z118 65)⟩,⟨(R (R Z615 u75 75) u92 92),(R u127 Z2418 127),(R Z4025 u20 20),(R (R Z615 u75 75) u92 92)⟩,⟨(R u96 Z1216 96),(R Z2804 u126 126),Z4142,(R u96 Z1216 96)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3566,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z183,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3927,Z183⟩,⟨(R (R (R Z775 u75 75) u80 80) u95 95),Z2478,(R Z4045 u90 90),(R (R (R Z775 u75 75) u80 80) u95 95)⟩,⟨(R u62 Z1507 62),(R u57 Z2926 57),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u101 Z1901 101),Z3670,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R Z352 u69 69),Z2262,Z3949,(R Z352 u69 69)⟩,⟨Z928,(R (R Z2615 u52 52) u59 59),Z4094,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z1987 101),Z3761,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z2050,Z3862,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z508 u73 73) u90 90),(R Z2381 u126 126),Z3997,(R (R Z508 u73 73) u90 90)⟩,⟨(R u85 Z1106 85),Z2753,Z4125,(R u85 Z1106 85)⟩,⟨Z1775,Z3341,Z1775,Z1775⟩⟩,⟨⟨Z150,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3905,Z150⟩,⟨Z622,(R u127 Z2427 127),(R Z4029 u20 20),Z622⟩,⟨(R u96 Z1222 96),(R Z2855 u115 115),(R Z4148 u115 115),(R u96 Z1222 96)⟩,⟨Z1868,Z3613,Z1868,Z1868⟩⟩,⟨⟨Z187,Z2250,Z3931,Z187⟩,⟨Z786,(R Z2487 u80 80),Z4080,Z786⟩,⟨(R u96 Z1540 96),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u37 Z1911 37),Z3710,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R Z404 u80 80),Z2266,(R Z3954 u115 115),(R Z404 u80 80)⟩,⟨(R u83 Z1018 83),Z2684,Z4098,(R u83 Z1018 83)⟩,⟨Z1726,(R u127 (R u96 Z3297 96) 127),Z1726,Z1726⟩,⟨(R u101 Z1997 101),Z3776,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2058,Z3874,(R u1 Z39 1)⟩,⟨Z521,Z2389,Z4009,Z521⟩,⟨(R u21 Z1133 21),(R u62 Z2768 62),Z4129,(R u21 Z1133 21)⟩,⟨Z1796,Z3401,Z1796,Z1796⟩⟩,⟨⟨Z173,(R (R Z2168 u105 105) u122 122),Z3914,Z173⟩,⟨(R Z694 u46 46),(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z4037 u90 90),(R Z694 u46 46)⟩,⟨Z1231,(R (R Z2884 u52 52) u64 64),Z4155,Z1231⟩,⟨(R u101 Z1889 101),Z3652,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z284,Z2254,Z3935,Z284⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2563 u52 52) u58 58),Z4084,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R u62 (R u57 Z3112 57) 62),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96)⟩,⟨(R u101 Z1934 101),Z3716,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z465,Z2270,(R Z3964 u90 90),Z465⟩,⟨Z1028,Z2689,Z4106,Z1028⟩,⟨Z1737,(R u96 Z3308 96),Z1737,Z1737⟩,⟨Z2016,Z3783,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z2070 57),Z3878,(R u65 Z65 65)⟩,⟨(R u28 Z582 28),(R u127 Z2411 127),(R Z4021 u20 20),(R u28 Z582 28)⟩,⟨(R u85 (R u83 Z1168 83) 85),Z2792,Z4136,(R u85 (R u83 Z1168 83) 85)⟩,⟨Z1818,Z3458,Z1818,Z1818⟩⟩,⟨⟨Z178,(R (R Z2193 u44 44) u59 59),Z3920,Z178⟩,⟨Z724,(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z4041 u90 90),Z724⟩,⟨(R (R Z1313 u25 25) u58 58),Z2910,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1894 101),Z3658,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z331,Z2258,Z3941,Z331⟩,⟨(R Z906 u20 20),(R (R Z2589 u113 113) u122 122),Z4088,(R Z906 u20 20)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z1957,Z3756,Z1957,Z1957⟩⟩,⟨⟨Z475,(R (R Z2325 u105 105) u125 125),(R Z3974 u115 115),Z475⟩,⟨(R u85 Z1060 85),Z2693,Z4111,(R u85 Z1060 85)⟩,⟨Z1753,Z3318,Z1753,Z1753⟩,⟨Z2029,Z3791,Z2029,Z2029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2046,Z3859,(R u65 Z19 65)⟩,⟨Z500,Z2373,Z3990,Z500⟩,⟨(R u21 Z1082 21),(R u37 (R u21 Z2720 21) 37),Z4118,(R u21 Z1082 21)⟩,⟨Z1762,Z3335,Z1762,Z1762⟩⟩,⟨⟨(R u83 (R u65 Z126 65) 83),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3897,(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u127 Z2420 127),(R Z4026 u20 20),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u96 Z1217 96),Z2806,Z4143,(R u96 Z1217 96)⟩,⟨Z1865,Z3569,Z1865,Z1865⟩⟩,⟨⟨Z184,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3928,Z184⟩,⟨Z778,(R Z2484 u80 80),(R Z4046 u90 90),Z778⟩,⟨(R u62 Z1518 62),Z3052,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3680,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z398,Z2263,Z3950,Z398⟩,⟨(R u91 (R u83 Z967 83) 91),(R (R (R Z2616 u19 19) u52 52) u59 59),Z4095,(R u91 (R u83 Z967 83) 91)⟩,⟨Z1712,(R u127 (R (R Z3262 u95 95) u123 123) 127),Z1712,Z1712⟩,⟨(R u101 Z1988 101),Z3762,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩⟩,⟨⟨⟨Z35,Z2051,Z3863,Z35⟩,⟨Z516,Z2382,Z4001,Z516⟩,⟨(R u85 Z1109 85),(R u62 Z2764 62),(R Z4126 u115 115),(R u85 Z1109 85)⟩,⟨Z1782,Z3351,Z1782,Z1782⟩⟩,⟨⟨Z156,(R (R Z2164 u105 105) u122 122),Z3906,Z156⟩,⟨Z648,(R u127 Z2428 127),(R Z4030 u20 20),Z648⟩,⟨(R u96 Z1223 96),Z2859,(R Z4150 u115 115),(R u96 Z1223 96)⟩,⟨Z1869,Z3620,Z1869,Z1869⟩⟩,⟨⟨Z247,Z2251,Z3932,Z247⟩,⟨Z790,(R u57 Z2490 57),Z4081,Z790⟩,⟨(R (R (R Z1551 u90 90) u93 93) u126 126),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z1551 u90 90) u93 93) u126 126),(R (R (R Z1551 u90 90) u93 93) u126 126)⟩,⟨(R u37 Z1912 37),Z3712,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R Z405 u80 80),Z2267,Z3957,(R Z405 u80 80)⟩,⟨(R u83 Z1019 83),Z2686,Z4103,(R u83 Z1019 83)⟩,⟨Z1727,(R u127 (R u96 Z3299 96) 127),Z1727,Z1727⟩,⟨(R u101 Z1998 101),Z3778,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2060,Z3875,(R u1 Z41 1)⟩,⟨Z565,Z2391,Z4011,Z565⟩,⟨(R u85 (R u83 Z1156 83) 85),(R u62 Z2770 62),Z4130,(R u85 (R u83 Z1156 83) 85)⟩,⟨Z1800,Z3436,Z1800,Z1800⟩⟩,⟨⟨Z175,(R Z2169 u122 122),Z3915,Z175⟩,⟨(R Z697 u46 46),(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z4038 u90 90),(R Z697 u46 46)⟩,⟨(R u28 Z1299 28),(R (R Z2885 u52 52) u64 64),Z4156,(R u28 Z1299 28)⟩,⟨(R u101 Z1890 101),Z3653,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z285,Z2255,Z3936,Z285⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2565 u52 52) u58 58),Z4085,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R u62 Z3167 62),(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96)⟩,⟨(R u101 Z1935 101),Z3718,(R u101 Z1935 101),(R u101 Z1935 101)⟩⟩,⟨⟨Z469,Z2274,Z3969,Z469⟩,⟨Z1031,Z2690,(R Z4107 u115 115),Z1031⟩,⟨Z1749,(R u96 Z3309 96),Z1749,Z1749⟩,⟨Z2019,Z3784,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z2074 57),Z3879,(R u65 Z70 65)⟩,⟨(R Z587 u44 44),Z2413,(R Z4022 u20 20),(R Z587 u44 44)⟩,⟨(R u85 Z1171 85),Z2795,Z4137,(R u85 Z1171 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3491,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨Z179,(R (R Z2194 u44 44) u59 59),(R Z3922 u20 20),Z179⟩,⟨Z765,Z2463,(R Z4042 u90 90),Z765⟩,⟨(R u28 Z1410 28),Z2911,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u101 Z1895 101),Z3661,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z334,Z2259,(R Z3943 u20 20),Z334⟩,⟨Z921,(R Z2590 u113 113),(R Z4089 u115 115),Z921⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u62 (R (R Z3183 u46 46) u58 58) 62),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z1983,Z3758,Z1983,Z1983⟩⟩,⟨⟨Z478,Z2356,Z3977,Z478⟩,⟨(R u85 Z1064 85),(R Z2694 u115 115),Z4114,(R u85 Z1064 85)⟩,⟨Z1754,Z3327,Z1754,Z1754⟩,⟨Z2030,Z3829,Z2030,Z2030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2048,Z3860,(R u65 Z23 65)⟩,⟨Z503,(R Z2378 u126 126),Z3993,Z503⟩,⟨(R u21 Z1086 21),(R u101 (R u85 Z2736 85) 101),Z4120,(R u21 Z1086 21)⟩,⟨Z1771,Z3337,Z1771,Z1771⟩⟩,⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z2141 u44 44) u58 58),(R Z3900 u20 20),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z617 u80 80) u92 92),(R u127 Z2424 127),(R (R Z4027 u20 20) u115 115),(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1219 96),Z2812,Z4144,(R u96 Z1219 96)⟩,⟨Z1866,Z3570,Z1866,Z1866⟩⟩,⟨⟨Z185,(R (R Z2221 u75 75) u123 123),Z3929,Z185⟩,⟨Z781,(R Z2485 u80 80),(R Z4047 u90 90),Z781⟩,⟨(R u62 Z1519 62),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z1905,Z3707,Z1905,Z1905⟩⟩,⟨⟨(R Z400 u80 80),Z2264,Z3952,(R Z400 u80 80)⟩,⟨(R u91 (R u83 Z970 83) 91),(R (R (R Z2618 u19 19) u52 52) u59 59),Z4096,(R u91 (R u83 Z970 83) 91)⟩,⟨Z1723,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z1723,Z1723⟩,⟨(R u101 Z1995 101),Z3763,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2052,Z3864,(R u1 Z36 1)⟩,⟨Z517,Z2383,(R Z4003 u115 115),Z517⟩,⟨(R u85 Z1111 85),Z2765,Z4127,(R u85 Z1111 85)⟩,⟨Z1784,Z3372,Z1784,Z1784⟩⟩,⟨⟨Z159,(R (R Z2166 u105 105) u122 122),Z3910,Z159⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z2435,(R Z4031 u20 20),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u96 Z1225 96),Z2875,(R Z4151 u115 115),(R u96 Z1225 96)⟩,⟨Z1870,Z3632,Z1870,Z1870⟩⟩,⟨⟨Z262,Z2252,(R Z3933 u115 115),Z262⟩,⟨Z792,Z2541,Z4082,Z792⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),(R (R Z3103 u92 92) u123 123),(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u95 95) 96)⟩,⟨(R u37 Z1915 37),Z3713,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨(R Z429 u25 25),Z2268,Z3958,(R Z429 u25 25)⟩,⟨(R u83 Z1022 83),Z2687,Z4104,(R u83 Z1022 83)⟩,⟨Z1734,(R u127 (R u96 Z3300 96) 127),Z1734,Z1734⟩,⟨(R u101 Z2000 101),Z3780,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2061,Z3876,(R u65 Z62 65)⟩,⟨(R u28 Z571 28),Z2395,(R (R Z4017 u20 20) u90 90),(R u28 Z571 28)⟩,⟨(R u85 Z1159 85),(R u62 Z2771 62),Z4133,(R u85 Z1159 85)⟩,⟨(R Z1814 u115 115),Z3439,(R Z1814 u115 115),(R Z1814 u115 115)⟩⟩,⟨⟨Z176,Z2170,Z3918,Z176⟩,⟨(R Z719 u80 80),(R (R Z2459 u46 46) u64 64),(R Z4039 u90 90),(R Z719 u80 80)⟩,⟨(R u28 Z1302 28),Z2887,Z4157,(R u28 Z1302 28)⟩,⟨(R u101 Z1891 101),Z3654,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z288,Z2256,Z3937,Z288⟩,⟨Z883,(R (R Z2567 u52 52) u58 58),Z4086,Z883⟩,⟨Z1659,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z1659,Z1659⟩,⟨(R u101 Z1936 101),Z3721,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z471,(R u37 Z2291 37),Z3970,Z471⟩,⟨(R Z1041 u92 92),Z2691,Z4108,(R Z1041 u92 92)⟩,⟨Z1751,(R u96 Z3310 96),Z1751,Z1751⟩,⟨Z2025,Z3786,Z2025,Z2025⟩⟩⟩,⟨⟨⟨Z87,(R u57 Z2076 57),Z3881,Z87⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u127 Z2414 127),(R Z4023 u20 20),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨Z1182,Z2798,Z4138,Z1182⟩,⟨(R (R Z1842 u44 44) u52 52),Z3524,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨Z181,(R (R Z2195 u44 44) u59 59),(R Z3923 u90 90),Z181⟩,⟨(R (R (R Z773 u75 75) u80 80) u95 95),Z2466,(R (R Z4043 u90 90) u115 115),(R (R (R Z773 u75 75) u80 80) u95 95)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R u57 Z2923 57),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R u101 Z1896 101),Z3665,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z335,Z2260,(R Z3944 u90 90),Z335⟩,⟨Z922,(R (R Z2591 u113 113) u122 122),(R Z4090 u115 115),Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z1985 101),Z3759,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z479,Z2362,Z3978,Z479⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93),(R Z2696 u115 115),Z4115,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u93 93)⟩,⟨Z1755,Z3328,Z1755,Z1755⟩,⟨Z2031,Z3830,Z2031,Z2031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2049,Z3861,(R u65 Z27 65)⟩,⟨(R (R Z506 u73 73) u90 90),(R Z2379 u126 126),Z3995,(R (R Z506 u73 73) u90 90)⟩,⟨(R u85 Z1104 85),(R u101 (R u85 Z2742 85) 101),Z4121,(R u85 Z1104 85)⟩,⟨Z1773,Z3339,Z1773,Z1773⟩⟩,⟨⟨Z141,(R (R Z2142 u46 46) u58 58),(R Z3901 u90 90),Z141⟩,⟨Z619,(R u127 Z2425 127),(R Z4028 u20 20),Z619⟩,⟨Z1221,Z2813,Z4145,Z1221⟩,⟨Z1867,Z3587,Z1867,Z1867⟩⟩,⟨⟨Z186,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3930,Z186⟩,⟨Z784,(R Z2486 u80 80),Z4079,Z784⟩,⟨(R u62 Z1520 62),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u37 Z1906 37),Z3708,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R Z403 u80 80),Z2265,Z3953,(R Z403 u80 80)⟩,⟨(R (R u83 (R Z985 u81 81) 83) u115 115),(R (R (R Z2619 u19 19) u52 52) u59 59),Z4097,(R (R u83 (R Z985 u81 81) 83) u115 115)⟩,⟨Z1724,(R u127 Z3295 127),Z1724,Z1724⟩,⟨(R u101 Z1996 101),Z3775,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2054,Z3866,(R u1 Z38 1)⟩,⟨Z519,Z2387,Z4006,Z519⟩,⟨(R u85 Z1112 85),(R u62 Z2767 62),Z4128,(R u85 Z1112 85)⟩,⟨Z1785,Z3380,Z1785,Z1785⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z2167 u105 105) u122 122),Z3913,(R Z164 u20 20)⟩,⟨Z671,Z2444,(R Z4036 u90 90),Z671⟩,⟨(R u96 Z1226 96),(R (R Z2880 u52 52) u64 64),Z4154,(R u96 Z1226 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3635,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R Z270 u5 5),Z2253,Z3934,(R Z270 u5 5)⟩,⟨Z795,(R (R Z2562 u52 52) u58 58),Z4083,Z795⟩,⟨(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u62 (R u57 Z3111 57) 62),(R u96 (R (R Z1654 u92 92) u95 95) 96),(R u96 (R (R Z1654 u92 92) u95 95) 96)⟩,⟨(R u101 Z1933 101),Z3715,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z459,Z2269,(R Z3963 u20 20),Z459⟩,⟨(R u83 Z1025 83),Z2688,Z4105,(R u83 Z1025 83)⟩,⟨Z1735,Z3307,Z1735,Z1735⟩,⟨Z2011,Z3782,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2067 57),Z3877,(R u65 Z63 65)⟩,⟨(R u28 Z573 28),Z2409,(R Z4020 u20 20),(R u28 Z573 28)⟩,⟨(R u85 (R u83 Z1167 83) 85),Z2791,(R Z4134 u115 115),(R u85 (R u83 Z1167 83) 85)⟩,⟨(R Z1817 u115 115),Z3454,(R Z1817 u115 115),(R Z1817 u115 115)⟩⟩,⟨⟨Z177,(R (R Z2191 u44 44) u59 59),Z3919,Z177⟩,⟨(R Z723 u80 80),(R (R Z2460 u44 44) u64 64),(R Z4040 u90 90),(R Z723 u80 80)⟩,⟨Z1305,Z2892,Z4162,Z1305⟩,⟨(R u101 Z1892 101),Z3656,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z309,Z2257,Z3940,Z309⟩,⟨Z903,(R (R Z2588 u113 113) u122 122),Z4087,Z903⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z1941 101),Z3722,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z472,(R u101 Z2304 101),Z3973,Z472⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2692,Z4110,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1752,Z3317,Z1752,Z1752⟩,⟨Z2028,Z3789,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z2117,Z3895,(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u127 Z2416 127),(R Z4024 u20 20),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u96 Z1213 96),(R Z2803 u126 126),(R Z4141 u115 115),(R u96 Z1213 96)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3564,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z182,(R (R Z2217 u105 105) u123 123),Z3926,Z182⟩,⟨(R (R Z774 u80 80) u95 95),Z2475,(R Z4044 u90 90),(R (R Z774 u80 80) u95 95)⟩,⟨Z1500,(R u57 Z2924 57),Z1500,Z1500⟩,⟨(R u101 Z1898 101),Z3668,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R Z349 u69 69),Z2261,Z3948,(R Z349 u69 69)⟩,⟨Z925,(R (R Z2592 u113 113) u122 122),Z4093,Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z1986 101),Z3760,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z496,Z2366,(R Z3981 u20 20),Z496⟩,⟨(R u21 Z1077 21),(R u37 (R u21 Z2710 21) 37),Z4116,(R u21 Z1077 21)⟩,⟨Z1756,Z3331,Z1756,Z1756⟩,⟨Z2042,Z3854,Z2042,Z2042⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569989 ok2569989)
