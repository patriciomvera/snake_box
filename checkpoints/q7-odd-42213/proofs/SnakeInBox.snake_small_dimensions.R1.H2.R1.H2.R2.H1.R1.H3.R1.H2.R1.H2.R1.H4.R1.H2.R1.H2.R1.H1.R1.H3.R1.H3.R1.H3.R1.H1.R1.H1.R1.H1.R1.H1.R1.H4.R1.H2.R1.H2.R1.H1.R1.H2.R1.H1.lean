import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2570471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644866148) (lf 57349) (lf 57349)) (lf 837768498751226002) (lf 139103053766869) (lf 3416479)) (node (lf 13758472325) (lf 4362592303) (lf 57731139018789) (lf 3178833)) (node (lf 155037179789339) (lf 13289160840) (lf 140203773452463) (lf 3416479)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 8523833435) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 17046683760) (lf 2483200005) (lf 2483200005)) (lf 170428463464470) (lf 69825498701915) (lf 3326241)) (node (lf 1543675923) (lf 1441187619047702576) (lf 13208364209916567371846) (lf 3277149)) (node (lf 12819062935) (lf 6241787981) (lf 1007699) (lf 117657408552976)) (node (lf 11879686285) (lf 1531270608053633044) (lf 141304224719037) (lf 15772155968))) (node (node (lf 2617434119) (lf 8254890043) (lf 140202699612375) (lf 3391797)) (node (lf 12147925139) (lf 1630403) (lf 1941739) (lf 3359079)) (node (lf 1368227) (lf 1695823) (lf 2056403) (lf 15033172003)) (node (lf 11879702695) (lf 122609976631495) (lf 141304358887647) (lf 917571))) (node (node (lf 1122439) (lf 139101174472891) (lf 141302345474257) (lf 3547567)) (node (lf 14429642899) (lf 1630279) (lf 139104127590605) (lf 3539313)) (node (lf 6912598055) (lf 16040714383) (lf 17114800375) (lf 12886278208)) (node (lf 62126769446929) (lf 14967070931) (lf 141304224555201) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772467302) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1387141674136125476) (lf 139103322218709) (lf 3383707)) (node (lf 9731956871) (lf 12953575611) (lf 13134550210374361710628) (lf 3424597)) (node (lf 14698111123) (lf 745549) (lf 1144045712696787118) (lf 3539325)) (node (lf 1925295) (lf 14430150867) (lf 17114833147) (lf 12080513076))) (node (node (lf 10000343173) (lf 106115288703145) (lf 69825364418639) (lf 3211559)) (node (lf 10403111059) (lf 141300197744817) (lf 131407143297191) (lf 3408225)) (node (lf 122058542629014) (lf 7315628109) (lf 679987) (lf 1376419)) (node (lf 15906218149) (lf 1098999269653364932) (lf 9445872513900345000124) (lf 139650862661696))) (node (node (lf 11208302727) (lf 12550824091) (lf 14967038159) (lf 3522869)) (node (lf 1745045) (lf 55531042086981) (lf 1941613) (lf 3506535)) (node (lf 55528894341157) (lf 6375989319) (lf 1728691) (lf 15435874339)) (node (lf 12819226791) (lf 1108007568553951430) (lf 9445881521099734106302) (lf 16912449603))) (node (node (lf 11342520453) (lf 12953559221) (lf 1153045214564942032) (lf 3293509)) (node (lf 14429642899) (lf 14430101703) (lf 1135037413930401964) (lf 3473779)) (node (lf 127005338443943) (lf 62128917192781) (lf 17114783959) (lf 14362673238)) (node (lf 106114751766697) (lf 1810525) (lf 1157564759124213952) (lf 138552827412566)))) (node (node (node (node (lf 1335431) (lf 2031723) (lf 1335431) (lf 1335431)) (lf 1387141674136010772) (lf 16980386013) (lf 3522835)) (node (lf 13892706439) (lf 17114341567) (lf 1099008066820260004) (lf 3359063)) (node (lf 12684845197) (lf 1794253) (lf 62129856716849) (lf 3441023)) (node (lf 3288703013) (lf 14430134419) (lf 17114816699) (lf 12885450816))) (node (node (lf 11074117765) (lf 136901614280873) (lf 140202833862875) (lf 3244331)) (node (lf 1220629) (lf 1153027620231119024) (lf 1108012517094375590) (lf 3539297)) (node (lf 53330676293649) (lf 15906513101) (lf 2007267) (lf 12886237248)) (node (lf 8707709976289488437388) (lf 1098999269653250196) (lf 2089087) (lf 15033172035))) (node (node (lf 13355835527) (lf 68723839311931) (lf 1843297) (lf 3473719)) (node (lf 12147925125) (lf 14295867589) (lf 68727060930637) (lf 3211631)) (node (lf 125905692598437) (lf 14966989007) (lf 16712114389) (lf 1335408)) (node (lf 16040583343) (lf 1108007568553853078) (lf 9408965512754617893054) (lf 117661971955796))) (node (node (lf 1187977) (lf 16980123837) (lf 6913040483) (lf 3162443)) (node (lf 12416360585) (lf 15503777927) (lf 62129856897071) (lf 3449251)) (node (lf 101716705222823) (lf 14027448465) (lf 1153058410315284664) (lf 1376363)) (node (lf 1466419) (lf 53332555767885) (lf 3187075) (lf 15033262176)))) (node (node (node (node (lf 873787397950718084) (lf 17046683755) (lf 873787397950718084) (lf 873787397950718084)) (lf 9002839869819446395028) (lf 16980353229) (lf 3277079)) (node (lf 792713258540826760) (lf 1581121) (lf 1892455) (lf 3490135)) (node (lf 120958896783508) (lf 1925339) (lf 13577312605488510795824) (lf 10939924496)) (node (lf 7315365933) (lf 51132995625029) (lf 1711436586065690684) (lf 123158187999296))) (node (node (lf 13221798021) (lf 16711688377) (lf 15101321431) (lf 3457325)) (node (lf 1243039678052057092) (lf 581699) (lf 893035) (lf 3391845)) (node (lf 319523) (lf 15906611405) (lf 2023651) (lf 1597603)) (node (lf 7449485359) (lf 1540282755446358038) (lf 1720444884026638398) (lf 15435874371))) (node (node (lf 7305658333200028598407) (lf 68723839311917) (lf 1585320401457348640) (lf 3375425)) (node (lf 5838659603) (lf 14295801989) (lf 68726792429613) (lf 3408241)) (node (lf 125906229436549) (lf 16040714439) (lf 16980549813) (lf 16912769148)) (node (lf 35737416622097) (lf 104576584825608357357961242) (lf 141304358969569) (lf 16644735060))) (node (node (lf 1207006482650996740) (lf 16980091053) (lf 1876069) (lf 3293515)) (node (lf 101165137297544) (lf 14027382921) (lf 69826438291503) (lf 3309947)) (node (lf 828759099802173576) (lf 15101206673) (lf 2056315) (lf 16912810108)) (node (lf 483379) (lf 12839492374438441861196) (lf 3260675) (lf 138553498501216))))) (node (node (node (node (node (lf 155653) (lf 138553766936676) (lf 155653) (lf 155653)) (lf 1482805) (lf 14832853205) (lf 3449251)) (node (lf 13758734477) (lf 8523358271) (lf 59930162274341) (lf 3342673)) (node (lf 1269907) (lf 13960265864) (lf 131407143362735) (lf 3441021)) (node (lf 1433773) (lf 5704933395) (lf 8523833403) (lf 126455917625396))) (node (node (node (lf 4630683653) (lf 16913465468) (lf 4630683653) (lf 4630683653)) (lf 170427658059798) (lf 53332690001999) (lf 3178789)) (node (lf 82814444134824463330082835) (lf 1441187619047702560) (lf 13208364209916567371814) (lf 3211615)) (node (lf 14966546583) (lf 7315529805) (lf 1007667) (lf 15771762704)) (node (lf 15906250925) (lf 1531274456545656852) (lf 141304224653533) (lf 12885819456))) (node (node (lf 4764917767) (lf 12819341499) (lf 14967070935) (lf 3424565)) (node (lf 14295408787) (lf 1728707) (lf 1958123) (lf 3408231)) (node (lf 1466531) (lf 5436465223) (lf 2056371) (lf 15033720928)) (node (lf 12819243183) (lf 122609976631447) (lf 141304358887615) (lf 1597552))) (node (node (lf 11342520455) (lf 12685107381) (lf 1153045214564942032) (lf 3178821)) (node (lf 1237127) (lf 56630687948871) (lf 139104127590573) (lf 3359091)) (node (lf 6912532487) (lf 8781650092566125265038) (lf 16712130791) (lf 1376323)) (node (lf 11216124826914795126800) (lf 16846151899) (lf 141303956119745) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 16644882534) (lf 1106053) (lf 1106053)) (lf 1387141674136125460) (lf 15101305045) (lf 3178765)) (node (lf 11745239183) (lf 140200686117051) (lf 13134568224772871192612) (lf 3473749)) (node (lf 14698111123) (lf 745551) (lf 62129856946257) (lf 3359103)) (node (lf 1925307) (lf 14698586323) (lf 16980599003) (lf 16644472884))) (node (node (lf 11074084997) (lf 12953526453) (lf 12913288357932669026382) (lf 3309863)) (node (lf 12013756563) (lf 141300197728433) (lf 1108016365720846534) (lf 3473761)) (node (lf 122058542629006) (lf 100344827939109294114897932) (lf 1666398938913718322) (lf 12080021539)) (node (lf 12684992653) (lf 990909030104334484) (lf 9445872513899808129212) (lf 14227767363))) (node (node (lf 13355786375) (lf 9224227824150620029082) (lf 17114587351) (lf 3359031)) (node (lf 12147925125) (lf 46734412128261) (lf 68727060930661) (lf 3342697)) (node (lf 55528894275589) (lf 7449731143) (lf 9224480056518695862450) (lf 1925155)) (node (lf 11745419407) (lf 999917328870719638) (lf 9445881521099733975230) (lf 16913031292))) (node (node (lf 1122437) (lf 139101174472885) (lf 140752589668560) (lf 3211591)) (node (lf 14429642887) (lf 15503843527) (lf 1957999) (lf 3506547)) (node (lf 127004935774343) (lf 62128917192721) (lf 16577781975) (lf 15033761888)) (node (lf 97318390276241) (lf 53332555817045) (lf 1157564758855778496) (lf 139652339056726)))) (node (node (node (node (lf 1597575) (lf 2031851) (lf 1597575) (lf 1597575)) (lf 6936804533563976614036) (lf 139103053717709) (lf 3178773)) (node (lf 927837190414786694) (lf 17114325179) (lf 1062975421309026468) (lf 3408215)) (node (lf 14832607387) (lf 1695939) (lf 62129722499121) (lf 3473791)) (node (lf 4094042157) (lf 14698569875) (lf 9372081034554964132026) (lf 13087801408))) (node (node (lf 13221601413) (lf 16711622837) (lf 15101321435) (lf 3260715)) (node (lf 46732801122323) (lf 1153027620096901296) (lf 1108016365720617126) (lf 3309923)) (node (lf 158333969637392) (lf 14832738501) (lf 2007251) (lf 548899)) (node (lf 1433647) (lf 1761367) (lf 1720444884832075870) (lf 15033983072))) (node (node (lf 11208417415) (lf 68723570860085) (lf 53332690051105) (lf 3506487)) (node (lf 14295408773) (lf 15369609413) (lf 68727060930605) (lf 3285391)) (node (lf 99517145063557) (lf 16040730831) (lf 16712114357) (lf 2031651)) (node (lf 16040452239) (lf 1794139) (lf 141304359002361) (lf 125358553464916))) (node (node (lf 11342585993) (lf 12685058221) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 101165137297544) (lf 8486466157489704943750) (lf 69826572574799) (lf 3187075)) (node (lf 97318121824393) (lf 123709085573265) (lf 136905708437688) (lf 1925288)) (node (lf 434227) (lf 68725987057749) (lf 3195139) (lf 15772418144)))) (node (node (node (node (lf 1089541) (lf 17047576702) (lf 1089541) (lf 1089541)) (lf 9002857885867424645268) (lf 9298167940976811344076) (lf 3162395)) (node (lf 936828446616682632) (lf 35738356260913) (lf 57731273252903) (lf 3539287)) (node (lf 120958896783500) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 11275468816)) (node (lf 90673421238059478307602444) (lf 51132995510293) (lf 1711436586065559612) (lf 125357211287616))) (node (node (lf 7231862348606289805445) (lf 16711622825) (lf 140202833862863) (lf 3178801)) (node (lf 1220755) (lf 680003) (lf 909419) (lf 3424613)) (node (lf 417827) (lf 14832738445) (lf 2023635) (lf 14227767331)) (node (lf 4228243495) (lf 1540278906820018198) (lf 14093884496544365527102) (lf 876611))) (node (node (lf 9731907719) (lf 68723570810925) (lf 1585320401457250336) (lf 3408193)) (node (lf 5838659591) (lf 15369543813) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 16443547861) (lf 17046683683)) (node (lf 62126769446959) (lf 14967087323) (lf 141304358969537) (lf 138552693194836))) (node (node (lf 9731940485) (lf 9298023808194401697964) (lf 59930162520133) (lf 3342667)) (node (lf 12349259912) (lf 13960265924) (lf 110620845065368920025317422) (lf 3342715)) (node (lf 828759099802157192) (lf 1008921229322190992) (lf 8523849851) (lf 17047027838)) (node (lf 417811) (lf 123709890978005) (lf 3293443) (lf 139653010145376))))) (node (node (node (node (node (lf 548871) (lf 139653278580836) (lf 548871) (lf 548871)) (lf 33538661834773) (lf 16980353243) (lf 3514795)) (node (lf 918828891648401540) (lf 8523341883) (lf 13134568226422340206660) (lf 3375445)) (node (lf 1532059) (lf 13960249480) (lf 140203773255855) (lf 3473789)) (node (lf 1925293) (lf 6107619411) (lf 8255135803) (lf 12080472116))) (node (node (node (lf 4630814725) (lf 17047683198) (lf 4630814725) (lf 4630814725)) (lf 170428463366166) (lf 69825498701911) (lf 3227941)) (node (lf 10134659219) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3318163)) (node (lf 104463940632718) (lf 6241755205) (lf 811091) (lf 16644177936)) (node (lf 12684992677) (lf 121510330785989) (lf 9445872513900345131228) (lf 16644571200))) (node (node (lf 4765048839) (lf 12685107355) (lf 17114587355) (lf 3473717)) (node (lf 1220741) (lf 1859779) (lf 1925347) (lf 3424615)) (node (lf 1859747) (lf 6376005711) (lf 1859795) (lf 15301640227)) (node (lf 11879702671) (lf 118211661586583) (lf 141304358756543) (lf 2031683))) (node (node (lf 9731907717) (lf 139100906021045) (lf 123709958095056) (lf 3227973)) (node (lf 1761431) (lf 56630687883271) (lf 130307497500845) (lf 3391859)) (node (lf 10847144907794593103878) (lf 1712209) (lf 16712130775) (lf 1597608)) (node (lf 106114751783081) (lf 14967070875) (lf 1157564759124410592) (lf 14362214486)))) (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 1387137825643986964) (lf 139103322218701) (lf 3408145)) (node (lf 13892722831) (lf 12953575599) (lf 13134568226422339960868) (lf 3490133)) (node (lf 12684845205) (lf 12175328519692063703106) (lf 62129856946225) (lf 3383707)) (node (lf 1053944579064430754) (lf 14295916691) (lf 16980598971) (lf 138550545711156))) (node (node (lf 13221568645) (lf 136902151184565) (lf 12913288357382577635406) (lf 3162411)) (node (lf 14161240211) (lf 869299194305118384) (lf 1108016365720846502) (lf 3490145)) (node (lf 122058542596238) (lf 14027432133) (lf 2023669) (lf 12080930868)) (node (lf 15906349229) (lf 1098999269653364884) (lf 9335178535360133824700) (lf 14362001475))) (node (node (lf 10134610055) (lf 1548349) (lf 17114587343) (lf 3408183)) (node (lf 14295408773) (lf 55531042021381) (lf 62129722662989) (lf 3309933)) (node (lf 10773348923200854310916) (lf 100949364644900102929432590) (lf 16980582645) (lf 1925283)) (node (lf 16040452263) (lf 1108007568553951382) (lf 9445881521099197104318) (lf 17046683715))) (node (node (lf 11342520453) (lf 12953559213) (lf 140752589652176) (lf 3293511)) (node (lf 10134659209) (lf 15503909063) (lf 69826572574823) (lf 3539315)) (node (lf 783718705347707014) (lf 12396716465226540220432) (lf 141303956283577) (lf 15302197348)) (node (lf 106114751733905) (lf 68725987057755) (lf 1157563659344150720) (lf 125359358771296)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 9002857885867424759972) (lf 14832804045) (lf 3326229)) (node (lf 1187857) (lf 17114325167) (lf 1099004218327990436) (lf 3424599)) (node (lf 103364428988556) (lf 1794255) (lf 13577312605488510992464) (lf 3506559)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 2072701) (lf 116561118134336))) (node (node (lf 11074183301) (lf 12953526441) (lf 123710025162959) (lf 3309867)) (node (lf 46732801122309) (lf 1597507) (lf 62129454243941) (lf 3342691)) (node (lf 1335331) (lf 15906480325) (lf 2007219) (lf 1597475)) (node (lf 3288719399) (lf 52232641372183) (lf 1720444884832075838) (lf 15301640259))) (node (node (lf 13355901063) (lf 35738221977645) (lf 53332689952801) (lf 3522871)) (node (lf 14295670933) (lf 13758931077) (lf 62129722466349) (lf 3342703)) (node (lf 125906229469349) (lf 14027448463) (lf 16980549861) (lf 2031779)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 141304359002337) (lf 15772319828))) (node (node (lf 1384585) (lf 139100905971885) (lf 15504023779) (lf 3244363)) (node (lf 10067542152) (lf 14027382981) (lf 69826572574767) (lf 3219847)) (node (lf 792726454291169416) (lf 15101206733) (lf 140754200477880) (lf 1376368)) (node (lf 3959857203) (lf 68725987057741) (lf 3227907) (lf 15033303136)))) (node (node (node (node (lf 4630585349) (lf 2031728) (lf 4630585349) (lf 4630585349)) (lf 4228177943) (lf 1826911) (lf 3244315)) (node (lf 936845489248256136) (lf 35738356260897) (lf 56631493189671) (lf 3359067)) (node (lf 120958896734348) (lf 1679437) (lf 13577312604388730732592) (lf 9664225296)) (node (lf 11879686309) (lf 1531274456545771588) (lf 1711436585126035516) (lf 126456722931776))) (node (node (lf 1105927) (lf 1116998273120764072) (lf 15101321423) (lf 3244337)) (node (lf 12147925139) (lf 811075) (lf 876643) (lf 3457381)) (node (lf 811043) (lf 15906480269) (lf 2023603) (lf 14362001443)) (node (lf 7449468967) (lf 1540282755446259734) (lf 141304358985967) (lf 1925187))) (node (node (lf 9731907719) (lf 106115557187765) (lf 1585320401323032608) (lf 3506497)) (node (lf 1252047976952643590) (lf 125907840311429) (lf 110016824881924623630434348) (lf 3482023)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 16443547829) (lf 17046986878)) (node (lf 35737416605713) (lf 16846135515) (lf 141304224751841) (lf 139652204838996))) (node (node (lf 11611021453) (lf 1564735) (lf 59930162520101) (lf 3457357)) (node (lf 12349243528) (lf 114362498449544) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 385069) (lf 1728595) (lf 8389615707) (lf 12080144436)) (node (lf 12550840499) (lf 139103322218715) (lf 3326211) (lf 15772450916))))) (node (node (node (node (node (lf 548883) (lf 15435915366) (lf 548883) (lf 548883)) (lf 33538661720085) (lf 123709890928845) (lf 3547567)) (node (lf 1171471) (lf 8523341871) (lf 13134568226422340206628) (lf 3391829)) (node (lf 1794203) (lf 647245) (lf 1076488969238724782) (lf 3506557)) (node (lf 1532079) (lf 5839151123) (lf 114248139091603012690067514) (lf 15772057652))) (node (node (node (lf 9463472261) (lf 139654889193596) (lf 9463472261) (lf 9463472261)) (lf 1396149972701069334) (lf 69825364451415) (lf 3326245)) (node (lf 10403094675) (lf 1441187618913386528) (lf 127008828350631) (lf 3375457)) (node (lf 122056126677134) (lf 7315497029) (lf 811059) (lf 1376291)) (node (lf 11611185293) (lf 121510330671253) (lf 9445872513900345131196) (lf 138551351017536))) (node (node (lf 10134560903) (lf 12819325083) (lf 140202699579599) (lf 3506485)) (node (lf 1482901) (lf 1613893) (lf 2056427) (lf 3457383)) (node (lf 1351717) (lf 7449747535) (lf 1859763) (lf 15302156388)) (node (lf 16040468655) (lf 122609976533143) (lf 9445881521099734106334) (lf 2031811))) (node (node (lf 9731907717) (lf 16980091067) (lf 140752589668572) (lf 3260741)) (node (lf 14429642887) (lf 12027736546106338197510) (lf 1067481769849749676) (lf 3424627)) (node (lf 96218610196615) (lf 62128917192783) (lf 17114783975) (lf 14228455508)) (node (lf 97318524493969) (lf 9224371956933029675162) (lf 1157564759124410560) (lf 16644751446)))) (node (node (node (node (lf 1597573) (lf 1925232) (lf 1597573) (lf 1597573)) (lf 11363464594523139899412) (lf 15101305037) (lf 3391763)) (node (lf 11745222791) (lf 140200686117039) (lf 1099008066820260036) (lf 3539285)) (node (lf 14832328853) (lf 1695949) (lf 62129856913489) (lf 3408255)) (node (lf 1417261) (lf 14698602707) (lf 17114816731) (lf 139650057355316))) (node (node (lf 10000375941) (lf 12416622761) (lf 123710025195735) (lf 3195179)) (node (lf 7748434236364146507923) (lf 1153027620231151800) (lf 1071983720075411622) (lf 3514795)) (node (lf 999903581216882830) (lf 14832771277) (lf 2056437) (lf 12885426211)) (node (lf 15906218125) (lf 1098995421161226388) (lf 9445872510601273245884) (lf 14362894422))) (node (node (lf 11208351879) (lf 35738222026805) (lf 9371954918371161194702) (lf 3424567)) (node (lf 14295670933) (lf 11953940561512599404548) (lf 62129722662957) (lf 3342701)) (node (lf 99517413531813) (lf 14027448519) (lf 16712114405) (lf 917539)) (node (lf 12819226767) (lf 1108003719927611542) (lf 9445881518900173848766) (lf 17047249022))) (node (node (lf 11342585993) (lf 139101174472877) (lf 1859683) (lf 3342663)) (node (lf 12416376981) (lf 14430036103) (lf 62129856897103) (lf 3252619)) (node (lf 1035923583015338118) (lf 15101206735) (lf 140754200477940) (lf 15436415078)) (node (lf 864788446912544936) (lf 68725718605909) (lf 3162371) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 9002857885867424759956) (lf 16980353237) (lf 3227927)) (node (lf 82209907429028706310520840) (lf 1144019871287689390) (lf 1099008066820014244) (lf 3473751)) (node (lf 120956615032972) (lf 1925327) (lf 13577312605488510992432) (lf 3539327)) (node (lf 7315234853) (lf 1744981) (lf 1711436586065690716) (lf 117660629778496))) (node (node (lf 13221666949) (lf 136902151184553) (lf 140202833862871) (lf 3326251)) (node (lf 1243022085866012676) (lf 565315) (lf 197919140266084) (lf 3375461)) (node (lf 303139) (lf 13758931085) (lf 2056439) (lf 1335363)) (node (lf 4228259887) (lf 1540282755446358086) (lf 1720444884831944766) (lf 15302418532))) (node (node (lf 13356032135) (lf 68723839311925) (lf 1585320401457348688) (lf 3350935)) (node (lf 1237015) (lf 15369674949) (lf 68726792429645) (lf 3375473)) (node (lf 125905424130181) (lf 14966972615) (lf 16980549845) (lf 16912449571)) (node (lf 1450033) (lf 8255152219) (lf 141304359002305) (lf 14227996756))) (node (node (lf 1206988890464952324) (lf 16980091061) (lf 8634112179769926238370) (lf 3260747)) (node (lf 12349259924) (lf 13356277897) (lf 69826438291535) (lf 3277179)) (node (lf 828755251310133384) (lf 14027432081) (lf 140754200461496) (lf 2031784)) (node (lf 3557187603) (lf 68725718556749) (lf 3252619) (lf 16644833376)))) (node (node (node (node (lf 4630618117) (lf 16912449648) (lf 4630618117) (lf 4630618117)) (lf 170428463464486) (lf 53332690034775) (lf 3277083)) (node (lf 936845489248239752) (lf 35738356162593) (lf 61029808136231) (lf 3391835)) (node (lf 10403111055) (lf 5436448837) (lf 1007715) (lf 13087408144)) (node (lf 12685025453) (lf 1531274456545771540) (lf 141304224719069) (lf 12885778496))) (node (node (lf 2617368583) (lf 1531963) (lf 17114603743) (lf 3375413)) (node (lf 14295408787) (lf 1614019) (lf 1007723) (lf 3539301)) (node (lf 1351843) (lf 8707854109071898083468) (lf 2056419) (lf 14362632278)) (node (lf 7449600047) (lf 12617996332616565440534) (lf 141304358985951) (lf 1925315))) (node (node (lf 11342520455) (lf 12953559227) (lf 141302345490653) (lf 3522881)) (node (lf 1237139) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 3506545)) (node (lf 1368103) (lf 14966972559) (lf 16443416757) (lf 12080971828)) (node (lf 62126769446957) (lf 14832853147) (lf 141304224751809) (lf 125358687682646))) (node (node (lf 13758505101) (lf 4362592315) (lf 55531981545509) (lf 3457359)) (node (lf 155035032051730) (lf 114362498449544) (lf 140203773452495) (lf 3391869)) (node (lf 876591) (lf 5839167571) (lf 8389615675) (lf 13087703092)) (node (lf 12148170899) (lf 15101305051) (lf 3350935) (lf 15301738596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda2c3c4bf0b0d 0x86a414c2e30846 0x54c109c2130a6a 0x15ec2db40d181a2) (w 0x86e1bf83b882a7 0x14d62cb85210739 0xa2e145828f0319 0x62147c5210b6d)) (q (w 0x1ae2415c06100d6 0x14bc2d5482d8e02 0x1c3434845ab8b5e 0x20be386864a8b5f) (w 0x1aa4418c7010dfd 0x124c29884969067 0x17c4311814c8927 0x24a24bc0090bde))) (q (q (w 0x151c256483583a6 0x13b42da48378a7a 0x16dc29182209073 0x180c30287110ca6) (w 0xeaa41dc6950d32 0xeb21d5c3b10a66 0x16242d243b18a82 0x20fe1bf839e907b)) (q (w 0x394420c5690799 0x2116386870a9087 0x38c00c48478dfa 0x14ec1e8484981be) (w 0x212e17483cb8796 0xb641d7484d886a 0x165c41886d8909f 0x8ec3b048518a2a)))) (q (q (q (w 0x174c41e48538f4a 0x8c42b9483d8a9a 0x154c2ac882290ab 0x177c2ee879890af) (w 0x1fe42f187a690b3 0xa340c6485990b2 0x11c425042898512 0x216e06783ac851b)) (q (w 0x177411d854d0aed 0x1e2c3c0875f0f1a 0x217e386868490bb 0x1b8c29548618d22) (w 0x1c0432d46e38c12 0x219611c885290c7 0x219e2ed85d30f4d 0x219c41385df0f51))) (q (q (w 0x15dc296857490cf 0x15da434c8650aef 0x1bd4339486b846e 0x219411a877690db) (w 0x1c34353485390a6 0x15ba438c70b10df 0x15442b748738a9a 0x21de2e9857690eb)) (q (w 0x21e611782330eed 0x15da43dc5d30add 0x1ab422d487d8462 0x172a43fc65d0c0a) (w 0x175c3d248818522 0x219e4338823104a 0x220e36386dd0d2d 0x1aa4442c7010d0d))))) (q (q (q (q (w 0x1804320820c910f 0x21be43786909113 0x1a1c30086a908b9 0x223643783b69117) (w 0x1974447c6af0d59 0x224643186408cbb 0x16ca449c2ed079d 0x1c1c2cd48958af6)) (q (w 0x22663788688912f 0x1a3430286470419 0x227621c83cc9137 0x1e2a44fc2d10751) (w 0x228643c875f0476 0xa9a451c5890b4d 0xbbc1e848a590fe 0x216a1e8c5690896))) (q (q (w 0x1ff40c645698abe 0x216e09f814f02aa 0x16da453c2ef0795 0x22ae2bd88a98506) (w 0x1962456c70d0cb1 0x14f410b48af905e 0x22ce0f4818c9163 0x1b5a45ac2d10755)) (q (w 0x15343c648b78e1a 0x155c3ec478d8aa6 0x1a9433c48b98a9a 0x22ee0c0830d0c6a) (w 0x6245ec1ff042d 0x53c10948bf85de 0x156413585a89183 0x231614882b09187)))) (q (q (q (w 0x18de0c085ff0c6d 0xeda463c0c901e9 0x16340c648c9851e 0x210e22588429197) (w 0x16e230bc6ef0c2d 0x35c07d48cd89da 0xc041968302919f 0x23463808640865b)) (q (w 0x1f1e3aa87c70031 0x234e34686af0c8d 0x23560f9889b0741 0x235e35e86dd0d15) (w 0x1c2a46cc2ef079d 0x222c1d148db915a 0x2376357868c9117 0x5da45fc2c1117d))) (q (q (w 0x229a46fc13f0282 0x3243b348e1885e 0x239621c83ca91c7 0x1c3436048e785de) (w 0x23a611d80fa8d83 0x16da475c23b0ef5 0x2ec00c48ed8b02 0x23c629483a091df)) (q (w 0x15c231ac6350301 0x10fc23548f38ac2 0x1dac11d87f691eb 0x22de45b870a91ef) (w 0x5e21efc3df08cd 0xccc18d417982d6 0x4241f348f987b6 0xa3c1dc41098726)))))) (q (q (q (q (q (w 0x39c0708018851f 0x23ee06380fc8727 0x39439f87af1091 0x1ebe45782a28e7f) (w 0x22d2424c6f10e05 0xcbc1d548af882a 0xc6c41582d1060a 0x17a2415c38b071a)) (q (w 0xf6c20083dd0ba2 0xebc1d682d10636 0x621eec2c11056 0xf74415c0cd017e) (w 0x1c407a43dd8582 0x4c4390873f116b 0x167426587e491fb 0xebc47c83ac91ff))) (q (q (w 0x16fc2c9482b9056 0x23e60c4818707c6 0xf32480c82f0df9 0x87a481c3891056) (w 0x15ec141859b1202 0x241e141821e920b 0xfcc3e984cb0fad 0xab2484c59b0b32)) (q (w 0x23ba485c1c90382 0x1ebc10f48ef818a 0x218c37f47af8506 0x243612b890490c7) (w 0x3f2485c24d1215 0xcd4274490f818a 0xd5c1f2844e9223 0xf72489c12d024a)))) (q (q (q (w 0x12a402b814105d6 0x245616b849487bb 0x181438886991191 0x87c32786530c06) (w 0x1a52464c283084a 0x246638889178de2 0x148c29488a9076e 0x171a464c4251192)) (q (w 0x1bc4327491b8b12 0x16dc10f864f8e22 0x247e37785f4923b 0x13a2490c0090c62) (w 0x248e24784950352 0x13a40d181a902f5 0x99413a818c924b 0x2448f867484cb))) (q (q (w 0x20cc2cd491f861a 0x182437e8598924f 0x24ae0f982089253 0x121a496c6ef0ce9) (w 0x10941db492f8a3e 0x24ce0f9821e9263 0x9e613382790319 0x91c14b4935823a)) (q (w 0x17f2123c12d024e 0x7fc05745fd8bfe 0x12540d189108bff 0x8c40aa849102f6) (w 0xe7429284849223 0x1ae630086870d72 0x1a6249bc88f08ad 0x24ee32989398d5e))))) (q (q (q (q (w 0x6445ec0c11179 0xa0c499493d81a2 0x2506141891c927f 0x11724a1c57b0b35) (w 0x197415148339066 0x223422c494588b2 0x251e13e8932911b 0xa8a4a4c37f076d)) (q (w 0x252e10588919122 0x2536304864b1265 0x1162493c92708b1 0x14bc2b7494f90de) (w 0x25364a6865892a3 0x254e0e0817102d9 0x88a4aac5910319 0x134c2cc49579276))) (q (q (w 0x256e286859892b3 0xacc158826d0511 0xa2412f82ae92bb 0x257e4ae81e9031a) (w 0xe7a4b0c8990e05 0x1c0c346859b0a42 0x190c32386030c0a 0x17dc2fa80088c87)) (q (w 0x180c344839e8beb 0x166c10587030a52 0x153c24745f78c86 0xe7c43089308c07) (w 0x414094496386fe 0x259e464876892cb 0x165a4b4c6370da9 0x181c32a496b864e)))) (q (q (q (w 0x25b60b4818c8cab 0x602303c6070c91 0x190c10546499242 0x18c40c049218a46) (w 0x25be4b0839e8c63 0x14842cb49718b2e 0x25ce34286fd073e 0xc324bac51f0909)) (q (w 0x98c0c646758cea 0x218c2ce426384e6 0xe74290859a84e7 0x25de30086870dfe) (w 0x1aac36dc6dd0db5 0xf9a4bcc45d0a3a 0x25ee2c78445020e 0x22a2055c0ab0401))) (q (q (w 0x41412548a98a46 0x25f627184908497 0x224bfc3f10739 0x24f22f7c5f10bde) (w 0x255c1dd45f18462 0x131e2638954927b 0x25562c784450ba1 0x255e30182c70739)) (q (w 0x166c3ef84c90a42 0x1bfc34388ff0b3a 0x182434883ba8d0f 0x10944a789308c13) (w 0x23fe2c485c88fbf 0x24c24a7c14112a5 0x9f4112495386fe 0x22b64568690844b))))))) (q (q (q (q (q (q (w 0x1d824c0c3e90759 0xd9418249838bbe 0xeec2948222930b 0x1c1a4c3c64b0d22) (w 0x98c2f846058c0a 0x17c62a9814102d2 0x9f44c4c0d71225 0x4624c5c21f0446)) (q (w 0x148c2cd498d8206 0x190437f898f8416 0x1bcc30d46018c02 0xef4437845a8c37) (w 0x16fc1f1844e9323 0x35c09643e386ae 0x1da4212877a9327 0x265e14985d0932b))) (q (q (w 0x263e3838647131d 0x15ca4ccc65d08b9 0x266e3c685631142 0x152a4cec0650135) (w 0x15442b9499f872a 0x268e0f989409343 0x4624d2c4170759 0xb844b349a7820e)) (q (w 0x15cc11d85d30ef6 0x57c17685630ade 0x194c4c4822292cf 0x7cc4a986990d5e) (w 0x1dec4b387970f2a 0x6240e581c907ba 0x8ec11c85d302da 0x57c17685730ade)))) (q (q (q (w 0x15c17085630282 0x1de24b3c99b08a2 0x158c2b989898476 0x8ec2b9496792ce) (w 0x15d611d85749337 0x259c2a685630ef2 0x26ae11d85769353 0x1de403a88ef01f9)) (q (w 0x26be03880fa935b 0x15344d4856d1359 0x15c160814112ce 0x26a647780f692cf) (w 0x57c49e89ad81ae 0x15c16082e10282 0x26c62b6837f03e6 0x3f439f80690ed1))) (q (q (w 0x5044d888ef1352 0x1cfe2b680570582 0x72c07d807502d9 0x19344c3898b01ae) (w 0x1bfc37e87010e1a 0x15c170814102be 0x23bc0b980fc8dff 0x93448582ad02da)) (q (w 0x1e5413e86ff1212 0x5040af88c9123a 0x114402b82c105c2 0x15ec0f9856d0a9e) (w 0x15443e887dd084a 0x5ce17689670e7e 0x82237fc0b1073d 0x132c2cb473f9122))))) (q (q (q (q (w 0x72c0e4812c9123 0x24262b9823b02da 0x1074485c0570282 0x4924c5c1730ac6) (w 0xf0447c854b0156 0x61c0e581c91216 0x5042b9823b02da 0xf06101859500ae)) (q (w 0x15cc11c89a30f2d 0xf062bd815f0782 0x14ac27d813d12d1 0x94c1028347037e) (w 0x54c25c81990a16 0x165c2cd84570b66 0x1bf435387110dd6 0x1a6438686f10d5e))) (q (q (w 0x254c4b186910d2a 0x6661f9857b06fe 0x158c24c898b0782 0x259c0b984a705c2) (w 0x8e44d18794837f 0x5040af89030ae6 0x8e4464879484a7 0xf8441585730fa2)) (q (w 0x5040af8253089e 0x114402b82c105c2 0x8ec4d0425386ae 0x6243ea816d0783) (w 0x158c0a0890b04a6 0x259c2bd817300ae 0x107448441bf837e 0x15c2b18141037e)))) (q (q (q (w 0x7241ee41bf82e6 0x268411d823902da 0x114402b85630282 0x7cc486425382e6) (w 0x41c2c9899e89f7 0x39406f812b0402 0x5b40c381cb0392 0x80c2ca81410476)) (q (w 0x66621281988b27 0x158c12985930ae5 0x259c25380570582 0x5b2129c1bf02e6) (w 0x15cc100823b030e 0x113c1f080df0a96 0x5041e3835707c6 0x266c0b6420180ae))) (q (q (w 0x6fc10082530312 0x129c02b85630282 0x23ac0b9820308a2 0x5ce2b181730ae6) (w 0x6fe2ce8513054d 0x10b4186886d0d45 0xb1c344839d0702 0x1c438183050de2)) (q (w 0xda41b58721037e 0x116422e8365068a 0x6fe3f087ad07e6 0x253c0b681cb0131) (w 0x1c403d80fd0476 0x4c4390814111fa 0x94e03d899c8403 0x1aa40df88ef0401)))))) (q (q (q (q (q (w 0x95c34387010cb6 0xb040a087e50f2e 0x9ea0dfc3f300ae 0x45c0cf8201848a) (w 0xf1e2c88996848b 0x3cc08180690031 0x7cc49e80d7024e 0x57c0e4816d0476)) (q (w 0xb0402b88ef05c2 0x264c4c343e18282 0x1bf40b6870d0396 0x15e42b9859b0476) (w 0x5040af85d10a5e 0x72404983e087c7 0x95c02b82e107c6 0xf8e03a80fc87c3))) (q (q (w 0x23bc38d842d8476 0x4c402b82c10282 0xddc4aa831a8a27 0x7040e581c9013a) (w 0x5b20e5c0710312 0x5044778591885a 0x16422c9c0570582 0x1abc4c745918282)) (q (w 0x1644058839f0d1a 0xb042b182eb0396 0x259c1f984a900ae 0x6fc1bf85130397) (w 0x129c0b985b10bb6 0x72a289c96704ae 0x16c42ed81bf06fe 0x259c12b84a702e6)))) (q (q (q (w 0x116420e83e08397 0xf861bf83f30d5a 0x223420e89470ba1 0x194c383859b0af2) (w 0x72c17583e10d5e 0xb840af82570a26 0x6fc1bf83f30952 0x259c0b985b10bb6)) (q (w 0x1d820dfc563094e 0xb040a088ef085a 0x24ec1dd41cb80ae 0x72a253c22707c3) (w 0x6fe0b985db037e 0x158c3ca88651341 0x72e0df81730bb6 0x6240e483dd0ecd))) (q (q (w 0x50411d856d02da 0x176c22880570ac6 0x24a20b9c1bf02e6 0x233c49e89870a42) (w 0x57c3b3807503e6 0x1f4c265825705c2 0x15cc3e887d70a9e 0x6fc0e581731342)) (q (w 0x5ce17689670ac6 0x8cc0dfc5530ae5 0x5cc0b4875e8397 0xf76383889082e7) (w 0x158c0e581730b25 0x144e2ba816c82e7 0x5cc02b85630282 0x16cc45b85168aeb))))) (q (q (q (q (w 0x164e4a885c88b23 0x1d7a343c8750ecd 0x57c0e5886909f6 0x15d40b4868707e6) (w 0x1dec4b3856302e6 0x15d40e481690b26 0x5ce254856302e6 0x144a27dc8eb0aed)) (q (w 0x50427d85930392 0x25442e341c980ae 0x158c25481c889f7 0x12a621c84648393) (w 0x88a289c8eb0ae5 0x1c043268575935a 0xb040a0815f0c82 0x24f22c9c1f300ae))) (q (q (w 0x35c1c987eb06fe 0x2c407e80f700d2 0x1dec0f985930416 0x144c2a8856d0fba) (w 0x158c0a0815f04ae 0x178c3d482c105c2 0x5cc3fd85dd104e 0xb1c1d543938392)) (q (w 0x1e3c2f8877a8a27 0x206c02b82c10726 0x164e4b0839c8727 0x15ca2f8c06b0609) (w 0x17640b9856311ee 0x10b2320c1c90726 0x18fc10586878162 0x1c3432585748d13)))) (q (q (q (w 0x7cc0a0815f0d12 0x15b43b580570582 0x19042a9878104ae 0x17643fc85db0f32) (w 0x5cc0e483930ba6 0x128428f85ba80af 0x150c0ce82148393 0x2721c9c1a30b4e)) (q (w 0x13b42d945758116 0x192e37887108c83 0x12c2344c5510ae1 0x472348c56308ea) (w 0x212435d469580fa 0x86c430839e8d5b 0x97c136818c8e43 0x9b621f85ca84bf))) (q (q (w 0x12923c0c96f0b35 0xac10c45258a4a 0x12923c7c0cb01fa 0x1a6429386af0d92) (w 0x11b2252c3bb094e 0x1aea293c40d06ea 0x235c24246998de2 0x192e32586c48d5f)) (q (w 0x1b1a35dc85f0e15 0x1ac48746c78dba 0x1c2e26585988d93 0x3da35ec6dd0d79) (w 0x15ca3cac0fb0052 0x1e662b187978a9e 0x16a2292c5250775 0x12c25847a98822)))))))) (q (q (q (q (q (q (q (w 0x14c42a382148fa3 0x14c42a382188fa7 0x17f62fe80088a8f 0x2723ebc08b0259) (w 0x11c425147e18112 0x1fae17883028fcb 0x197a415c4371081 0x2341b1465f8cc2)) (q (w 0xac614482b086c7 0xc12362c6f10d89 0xdfc3904849869e 0x217e01683ae8e43) (w 0x181634686050b39 0xb3c186892d0cc9 0x1a3626584d10ccb 0x131c0c682930b95))) (q (q (w 0x173429b85ce90cb 0x173e1b088348b9b 0x141a179c2c105e5 0xb1423b45078986) (w 0xe561618394858b 0x5b216fc2bf05bd 0x5040b7416d8282 0x11de261850882df)) (q (w 0x13a2273c4c109cd 0x4fc0ad44e98982 0x57609f815c82b7 0x2aa284c56510e9) (w 0x15944d040ab8492 0x137e25c84de8493 0x136a26ec4b909b9 0x4e40b244db8972)))) (q (q (q (w 0xb3e15b82ce82cb 0x13f2173c2b905cd 0x12f423944fd8976 0x53609b814c88e7) (w 0x5e21e8c0eb07a1 0x156c48a417980c6 0x21b62aa897c906b 0xe4a446c5630ae5)) (q (w 0x1304492427584ea 0x1a3625c868c8727 0x125a45bc5531221 0x17ec0044497826e) (w 0x17ce2f980088bf7 0x28a004c5f90011 0x184405145f98c1e 0x183e31681808147))) (q (q (w 0x602308c62f0301 0x18e40cd41818c66 0x18b6338830c8337 0xc32317c6730619) (w 0x19e418646338cee 0xc3633d830c8c73 0xd32195c67d0655 0x1a741ec434d8cfe)) (q (w 0xf6634f83d88ce3 0x11ca339c6b508e5 0x1b9429544738d66 0x19e6373852a8cef) (w 0x14aa33dc6ed0a55 0x1ba4295467d8dd6 0x19fe37b85868a57 0x161a34ec6fb0b0d))))) (q (q (q (q (w 0x1c3433845878df2 0x17e638085f88ce3 0x19da1ecc70107b1 0x1b740cd46778e02) (w 0xcae36e832a8337 0x19e21a6c6dd0699 0x198405146798de2 0x183e379860e8147)) (q (w 0x17ca316c6f30c59 0x1bd430845f38dea 0x18be37a862e8c23 0x199a312c6ef0c49) (w 0x1b4c00446618da6 0x60636981808013 0x19a2319c6d30c65 0x1a9433646678d4a))) (q (q (w 0x17ee35285fa8cd3 0x189a31cc6a50c71 0x195c30a46278cae 0x188632b86208c2b) (w 0x6232bc7bf0031 0xb0c00c43138626 0xafe15f80188587 0x62336c7350031)) (q (w 0xb0400c42b5856a 0x1a7e3b280188583 0x62352c7b70031 0x1f2c00c46b38f26) (w 0x1b4e3e780188d6b 0x6236ec7c30031 0x1dfc00c46e58f66 0x6638f80188dcf)))) (q (q (q (w 0xc6a00bc0170635 0x3c18d46e98e72 0x4e009831a801f 0x195a18dc74d0dd1) (w 0x51416246578e9a 0x2ae0a180aa858b 0xad2336c1350cd9 0x4f433942b58e6e)) (q (w 0x11ce09e84728ce7 0x1a9234fc7290d3d 0x1cc435946a58e8e 0x1ad63ac86b48d67) (w 0x1b72369c75d0da5 0x1d0c37246dd8ea2 0x1b9e39686e68dcb 0x9d200cc7190031))) (q (q (w 0xadc34642758ab2 0x4c00b87c68d1b 0x882374c813001e 0x6b42d446eb8caa) (w 0x6740ae46ed89ce 0x5760b5817902ee 0x1bbe0aa81ff0431 0x1bc63c484ed0f05)) (q (w 0xafa376c6ed0b49 0x1bce1d58569071a 0x26237ac83b0435 0x85237bc1c3039e) (w 0x147c2cb46f9806a 0x1bee4168831090e 0xe0e1c18381123d 0x85419c81a909cd)))))) (q (q (q (q (q (w 0x14dc29e85a70b52 0x2214478820a8e03 0x68c465470d91a2 0x17da38cc5ab0b52) (w 0x16242e545f79242 0x1cb627585168e3f 0xc32398c42111d9 0x2ba39ac36706d2)) (q (w 0x40c0ff839101d2 0x1b3426f40af8182 0x21c422c40c18c72 0x10861f584210e62) (w 0x19da26fc1fb0441 0xfac1ce473988f6 0x1d1e23f86768e87 0x16a23a6c44b0791))) (q (q (w 0x104c44f47518672 0x112422186e88827 0x11c427684a08eb3 0x1d96291821e8ebb) (w 0x1dfe03d8067013d 0x27a02ec05d0fc1 0x1ec033800f06e2 0x1e261b4845c8f07)) (q (w 0x4dc09e84870e89 0x1ece07588a68f27 0x1ed43e484cb0909 0x1c2a3dbc2b7057a) (w 0xfcc37d47bf8af6 0x12fc2cb46fb8996 0x1f2e07588d88f87 0x166a3e7c4490795)))) (q (q (q (w 0x1743e347e18afe 0x3ac3e3405d8efe 0x6e42da40eb81d2 0xadc1ce4871836e) (w 0x1d94438489f8576 0x18ea3b2c1b7036a 0x18b4340463b8c1e 0xbb41e4462d86da)) (q (w 0x12e43e146818ad6 0x64e0c9859c8f87 0x1f923f0c2510fc1 0xe0a0dcc1b9036a) (w 0x227c1cf83a30592 0xe8e2fa863c8707 0xdb231ec4710909 0xeb21b6c30b0612))) (q (q (w 0x12ec2d947e58712 0xca42424871897e 0x229e4ba85988653 0x64a464c039057d) (w 0x4fc4644193832a 0xc7c19186b89193 0x235e00b82c09197 0x236631c86cd09b5)) (q (w 0x1ba2475c53f0ba1 0x16b2476c419080a 0x1d641e548ef8b1a 0x22a411040eb81d6) (w 0x1ba23acc82f108a 0x1ab424248a9863a 0x1a061c4868091e3 0x12b2464c0131191))))) (q (q (q (q (w 0xe043a148f78a7e 0x1d0e38b85b88703 0x1f3232ec65d08b1 0x174c45148f98896) (w 0x240e1f9845891fb 0x235e17482ef11ad 0x242632c882f0441 0x242e1bb82d50609)) (q (w 0x9642698273054d 0x134e17683ca84e7 0x243617484490791 0x244619682df0601) (w 0x12c425581cd02d9 0x242e033890a82db 0xbea48ac4c50589 0xbea48fc303005a))) (q (q (w 0x221c1cf492185be 0x1be410b492588b2 0x1d463a888fc8df3 0x19c16a837705f9) (w 0x24a6442897e85ab 0x1ba2496c35308ed 0x6e41524947811a 0x227c3d541b98502)) (q (w 0xb3c33386cc929f 0xb2429a44db89b6 0x14d6418888509ae 0x87a31dc63b03c5) (w 0x88a333c28102c2 0xd0c25046cd82c6 0x15c2564347868e 0x15e2b085b10956)))) (q (q (q (w 0x15c24aac2570b31 0x31c10b49618aca 0x259e1b7846a92c7 0x73c0494969887a) (w 0xc542198129024e 0x25f633b870e92df 0x1646276857b0b21 0x261e38788310e15)) (q (w 0x23ca4c5c07101f9 0x15441d748f38bb2 0x264e030869e931f 0x265e03580cb01f9) (w 0x267606f80e30d3d 0x119a4cfc3950a95 0x1243e849a387d2 0x1a9c2d783b88fa3))) (q (q (w 0x132c478859c9353 0x26a422c48f184ae 0x26b603280fc9353 0x26c62a685df0ae1) (w 0xb0a4d9c36b0a39 0xdac4bc49b580c2 0x19434f497983c2 0x3ea4dbc0df01c6)) (q (w 0x26ee02d89b981c6 0x1eca4dec0df0d3d 0x11c07e47b3883a 0x14844d449bf81ee) (w 0x151c24a4521924e 0x27061b282fe8a8f 0x198e2f78663059d 0x22ea419c8330b39))))))) (q (q (q (q (q (q (w 0x16dc1a584f50b06 0x16bc42283b70b72 0x2716049812c9387 0x271e05d80c50d3d) (w 0x5ce25581730959 0x5ca4e4c4750c05 0x12824e5c56308ea 0xef61de88839106)) (q (w 0x2624e6c3890751 0x12d424349cf833e 0xe144d449d188e2 0xa9a4e9c3ed083e) (w 0x1d8a0c9c2590326 0x7cc10549d58476 0x276614187cc93af 0x1d8a4edc5e308cd))) (q (q (w 0x8c43b149dd846e 0x243e034890e93bf 0x1e4244fc3f3113d 0x119c4ed85d913b2) (w 0x278641d83be93b3 0x20ea4f1c0a70569 0x15c241dc4250506 0x256c2da49e593aa)) (q (w 0x1c3c37e895b8542 0x95c33b86e30cb6 0x15ec15e82bb03e6 0x13ac4e549e78506) (w 0x27ae2ee846693d3 0x4b24f6c8d30415 0x278a4f7c5cd03a6 0x16bc49849f1819a)))) (q (q (q (w 0x27d606582b493e7 0x27de06982d90755 0x3d24fcc37908c9 0x22c49a49fb80ca) (w 0x24d63de873700f6 0x159c27f82eb0955 0x8bc0aa821293fb 0x37430b863093ff)) (q (w 0x27ee06289fa8c2f 0xeea500c0750ec5 0x1732501c2bb0572 0x3c15a4a058876) (w 0xb5c1d74a07802e 0x1bbe2ae86ee9413 0x3e2505c1a902b5 0x15ac4494a0d80ea))) (q (q (w 0x224e05389f48ad7 0x532490c91f1241 0x1bac34d46258c4a 0x27d623a88348dd7) (w 0xb4507c9d501f9 0x284606684170756 0xaec15c80d713c1 0x284650882b493c3)) (q (w 0x9dc509c9df0df1 0x1d9430b4a158a9a 0xa94110858304aa 0x195442286e30546) (w 0xe7434786850cbe 0x1ccc15d82b90fbe 0xadc00380050f76 0x160f98283057a))))) (q (q (q (q (w 0x2782003c99b0ec5 0x3d407287ad084a 0x4c438e80c500ca 0xa0c50a877d000a) (w 0x15344f240058f22 0x143e685d30ac2 0x47401380f4800b 0x16e2013c2b5018a)) (q (w 0x1c54152845b0a22 0x16bc49c865f0d4e 0x14464a984250d36 0x14443d680e5004d) (w 0x1f3414187c10572 0x1c72013c7c50ba6 0x1446098811d00f6 0x254c11d89610f59))) (q (q (w 0x1f3433b86930ec6 0x9c2d485790b12 0xaf415d82b90a22 0x1f1406281f30a9a) (w 0x27544b04027856a 0x254c45682a28c2f 0x138400747658506 0x23fc2808505058a)) (q (w 0x162414a85a50a96 0xe543b287cd0ac2 0x1ef415c86170f5a 0x3da162c7ab0a9a) (w 0x1d943d680e513aa 0xae416285d30f9a 0xb163d583e9018a 0x19643ac80d701e9)))) (q (q (q (w 0x23fa30bc2830542 0x185c3e685610ba6 0x1bdc04c81d7038e 0x114c38e8065126a) (w 0x9e408882c50262 0x1df40628027049a 0x1cdc00283e9142a 0x28443d582b50f7a)) (q (w 0x1608387c50f22 0x27ac21e8527001d 0x1ec42ee87bd0822 0xad43e28107000a) (w 0x277c0688762800b 0x1f1400280ab04ee 0x257c3b14005856a 0x1cdc15982af0386))) (q (q (w 0x277413885df0f7a 0x11aa002c7c5000a 0x8e407b402786e6 0xb1611982168223) (w 0x1ea21b9c56110f5 0x158c2b746178bba 0x1608180048def 0xad44f8806b141d)) (q (w 0x1b8a3acc1030f8a 0x1be44f1476583e6 0x154c3b18231042e 0x7cc2cd877d049a) (w 0x159448641f183e2 0x93450946f98f8a 0x1c1c0f9859b0efa 0x227c34288dd0dc6)))))) (q (q (q (q (q (w 0xaf415d87a98af6 0xb0c2a4853307e6 0x247a3efc7370722 0x21ee09085d106a6) (w 0x95c456c9090545 0x1f7c43d87cc926b 0x143e483c3078a 0x15943ac87ab0f62)) (q (w 0xe4416185410f8a 0x212a1e1c7370df2 0x1ea43e643c5888e 0xe4416183c3078a) (w 0x1cdc37c85330a92 0xfcc3e282bd0576 0x1f243ac87ab0f62 0x1b8a1e1c7ad000a))) (q (q (w 0xaf415d857b03e2 0x237438386850f92 0x2b6056884083e3 0xf161b5890b0e39) (w 0x1edc25a84d30f71 0x9ec28844d38f6a 0xce4272803502b2 0x176c30184950f22)) (q (w 0x15941e6856f0a8a 0x117426982dd0a9e 0x1a2c35e83f3078a 0x1f2444f88850d52) (w 0x1eac3d881050f82 0x1ef405682b5001e 0xfcc0f887cd01ca 0x1f243d8889f0f5a)))) (q (q (q (w 0x7c447c40ad8f56 0x1ec41f9889f015a 0x2b63d687c90f56 0x2b20f8c5530589) (w 0x1d643e281070786 0x23a43b140ad800a 0x16bc50180d71402 0x2b43e4889f0d0a)) (q (w 0x1f143d887590f56 0x25a400740ad800a 0xcbc3de8103056a 0x10fc2ec88f508ce) (w 0x29c3ca82b4858b 0x22ac3c881110472 0x1eb41db89390e2a 0xae420e84390246))) (q (q (w 0x279c3e041118576 0xb76119877d0247 0x3dc05489970569 0xb74091877d1126) (w 0x1df43b286848153 0x15c41f48553129e 0x8e42f189db0d12 0x15ec08880a90f22)) (q (w 0xaf415d82c50f9a 0x178c2bb41118f92 0x1e4215ac2390247 0x15843e682b50152) (w 0x22aa054c7c90222 0x1282088c57b12fa 0xae427688390c96 0x1e643db42c5857a))))) (q (q (q (q (w 0x1f242bd82c50f72 0x1df412b870a85bb 0x158c3cc81cb0f6a 0x1f1408380a88673) (w 0x19f2002c0ad000a 0x15ec15e82bb03e6 0xf2402a83cc8153 0x95c2ed8790815b)) (q (w 0x14cc00343c38f9a 0x23e21e2c565015a 0xaf415d81f30222 0x154c42a4111883a) (w 0x159408884398efa 0xf3a088c3c50ec6 0x15cc07d85330096 0x1e442b280e70472))) (q (q (w 0x277c2b941118222 0x1f242a68006878b 0x4462b280050222 0xf2c1a8838f0025) (w 0x1594181832d079e 0x13ea024c04900a6 0x119c207801309fe 0xf7c2b185d90f7a)) (q (w 0x128621f80050bb2 0x134e2b189510b95 0x95c44f83f30c09 0x154c2a8877d0f56) (w 0x13962b184cb0ade 0x15ba27dc56310e5 0x13943da85118a9e 0xa443c884fb0f92)))) (q (q (q (w 0x134e2b187c109a6 0x1812272c563000d 0x95c44f83f30996 0x153c3be87ab0f6a) (w 0x13942a0c5530aa2 0x176c2e987910f92 0x1f0426984a10f62 0x1f22269c4a10f62)) (q (w 0x227a2a0c54d0a82 0x1eac3e4894910c2 0x181615c85510a9a 0x134c20e84e589ca) (w 0x4443d684a10f62 0x134e21284e48943 0x279c3be85530789 0x178c3e487c10f22))) (q (q (w 0x158c26987b10bba 0x1f4448844d38f9a 0x15bc29885510a9e 0x13962b1800b05e2) (w 0x25241f4841d08cd 0x1ec446e8939073a 0x1eac3e481990152 0x154c2a8854d0efa)) (q (w 0x12843e684d30ade 0x1eb415b82bb0572 0xade2b184990222 0x1ed42b98539116d) (w 0x1d8c25a80630462 0xa0c3be82c50aa6 0x1f043c8857b13ce 0x17742f187cd0f92))))))))) (q (q (q (q (q (q (q (q (w 0x15da250c7bd0bb2 0x1ec425084d393aa 0x1600282b70f72 0x1e42250c4251155) (w 0x15ec14187c90bbe 0x109427686410b72 0x1e442a0899a8c97 0x19f63e085610bb6)) (q (w 0x1f3449889190c95 0xaec15c87c10cfa 0x245c46783be8cfb 0xaec15c864b0e22) (w 0x1d8a1dfc4250476 0x1ee400284d30cfa 0x1f1408887ad056e 0x4462ad8a08800b))) (q (q (w 0x269215bc5570825 0xab2209c5570192 0x14e441a464b8512 0x1a2607388e68cfb) (w 0x3d237cc1f30ced 0x38c079471d81c6 0xf7e1f283de8e6f 0xbf21f2c37508c9)) (q (w 0x1d961ba875985a6 0x1ea642688e10025 0x281a3dbc38d0759 0x1ea23efc7bd0026) (w 0x18407382ef0eca 0x1ea60d784e88ecb 0x442420c3fd07cd 0x11d424a484b871a)))) (q (q (q (w 0xdbc21e846490c3 0x21ce4f683a0887b 0x21ee1a883530b99 0xbf2449c4330fbd) (w 0x18417948b780d6 0x72c18282fb0aca 0x23862a98233111a 0x2382473c40f08c9)) (q (w 0x1ee425a87b505a6 0x20b441882dd0672 0x1f242bd88ab0e1e 0xa0c3e0841d061e) (w 0x103c23685e30f22 0x154c47987cd11ce 0x103c23685dd0466 0x1f044f3879085bb))) (q (q (w 0x17742f187cd0f92 0x1df423683398bb2 0xb763e2840f05ba 0x882470c25912b1) (w 0x23a60f988e78506 0x13a247ac4d30f89 0x14f42488215035a 0x8c40aa85730a72)) (q (w 0xb1425a87630f6a 0x154c3e4857b0f82 0x1ee42b183c4858b 0x1df41418553058a) (w 0x178c19c87cd0f22 0xb7447a85d90bba 0xffc1f342dd8f8a 0x15bc2978533078b))))) (q (q (q (q (w 0x163e28433000a 0x1f1400283390871 0xdbc3ef40058ec6 0x1df2002c2dd000a) (w 0x118419c89d9058a 0x1f3416e88f50bba 0x142b187b90ac2 0xd4444940058f8a)) (q (w 0xb741ba82dd000a 0x1d8c03a83be800b 0x15cc162c5630f72 0x1f34212860513ba) (w 0x134c00287b10bb6 0x1416287b085bb 0x150400342c589a6 0x143d882dd0f22))) (q (q (w 0x822162c2c505bb 0x158416e433984ae 0x1672162c2c50f9a 0x132c38380a90786) (w 0x227c3be87b511ba 0x1eac2a9854f07e6 0x143d882490ae6 0xb143d6856509a6)) (q (w 0x1e2b28006800b 0x134c2b682c50f5a 0x19543a14005800a 0x5b402484b08153) (w 0x1a024c2ed0aca 0x1eb400287c90a9a 0x18ea002c7c1058a 0xbea003c7bb0e66)))) (q (q (q (w 0x51c24942c585ae 0x1600287c485bb 0xf321dfc2d71399 0x282c24743c3871e) (w 0x10e62998545092a 0x15ca230c0bf1095 0x1d407d44d38a9a 0x15060d3815a89d3)) (q (w 0xbf2302c2570545 0x284324406780ce 0x87c333822304fe 0x2414229891c8c77) (w 0x1926141857b0f5e 0x852399c1c708ed 0x22ca10ac15503fa 0x158c269474383ca))) (q (q (w 0x1df62b384aa89a7 0xa1614282871175 0xd8a01cc03902b5 0x9e4477428786e2) (w 0x2d42fe4363831a 0xfcc4bb47918166 0xdbc1ba80128f57 0x1ebe121818c8f5b)) (q (w 0x1ed62d485a5035a 0x18c21dfc55b077d 0x65c2ce46258c4a 0x74c1b085068f73) (w 0x96c3dc82088a0f 0x9ea12dc83111a2 0xb9a0c1c183030e 0x109414741878686)))))) (q (q (q (q (q (w 0x8c4393427b8506 0x4dc09d83388f73 0x70c4af87268673 0x4d412682b3055e) (w 0x18e42c341358e96 0x19b403487268f77 0x3f43e0c04701be 0x1c9a3e4c23901ee)) (q (w 0x1d439347cd8476 0x3e605887cd01f2 0xce4395823301f9 0x1d6c2e987df8eae) (w 0x23443e4872f04f6 0x1c5c32989390c9a 0x4ec09c82230caa 0x1d042ee87de84f7))) (q (q (w 0x88c32688d104f6 0x4ec09c80e50e7a 0x1f0406b87c90e5e 0x19b213dc0b101f2) (w 0x22343a447c1814a 0x1f7e2be86e28f93 0x132c3c986ad0b2d 0x32c33646ad8e8a)) (q (w 0xb8402c484b817a 0x227e11787269127 0x1d4c459c5dd0aed 0x17c42580f691df) (w 0x169a425c0d7119e 0x19b2206c40d09ce 0x19b60078013002e 0x20d244fc89f11dd)))) (q (q (q (w 0x21f439348cf82aa 0x174c3a9487d8ea6 0x23d62ef875291df 0x1cf447cc5650ae5) (w 0x1c9c2dc8231084a 0x227c3a0855909da 0x156442a489f8e9e 0x1c5c44f87490ac6)) (q (w 0x4e409d89070caa 0x1d6c3a987270506 0x227e47a887c90ab 0x227c39788ef10a9) (w 0x233c3a2485590fa 0x8cc4b0487d8e76 0x15940df489f8aa6 0x112433641bf8f72))) (q (q (w 0x1c9a467c74b0886 0x1d6c14182271096 0x154c09d813911e6 0x1f22113c1230e5e) (w 0xa0c2da874f09da 0x1c5c479875b0af6 0x48c39782270caa 0x89e2a988550eae)) (q (w 0x4f409d837f0ced 0x89e3dc82268f93 0x1d242bd84250c81 0x1ee62b085630eb6) (w 0x1adc425c8451336 0x4f409b84cb090e 0x1d5c0df873d0aa6 0x23be113874110aa))))) (q (q (q (q (w 0xe7405882c70a8d 0x212c34248f3873e 0x154c1f9837f11e6 0x21543ab81bf0e7a) (w 0x55411882270e82 0x1d22425c8ef0e8a 0x23ce2d9864113d2 0x8c442589a10e75)) (q (w 0x554425873b0cfa 0x16ca33ec8ef0e8a 0x1c9a2d9c57b084a 0x8b42b9467d8cfa) (w 0x2504397484b8aa6 0x15ec09d81391096 0x1cf421288550eae 0x212e1138741037e))) (q (q (w 0x12d43e4887d0e4d 0x158c3dc87490e1e 0x1d5c2bd884b0a72 0x1d040df873d10aa) (w 0x72a0dfc67d044e 0x6fc3ad82278ac2 0xfcc41f41bf8e9e 0x6fe0df87528cfb)) (q (w 0x124424a83350725 0x1d142658792866b 0x157412e82148f27 0x8d41f142298452) (w 0x1cac12b872f0e4e 0x97639d80c9037e 0x4dc0df82090e55 0x97612e813b11a2)))) (q (q (q (w 0x20fe0df83390e55 0x1d2c20a84030cd9 0x1d043dc874e8cdb 0x20fe468883e8e97) (w 0xc12425c7cd0ea5 0xcc424748558662 0x1cbc15a874a90fb 0x26842b0875b127e)) (q (w 0x1934387884b0ea6 0x1cac09c873b04ba 0x1ee43a0425d837e 0x19dc397870f056a) (w 0x15843ad857b127e 0x1cac09e813b0272 0x1d2e12e837f037e 0x23cc22b850f0d59))) (q (q (w 0x1aa42bd84250b66 0x143e12e83f30e1e 0x1ee63ad85db0aed 0x143e15a87410a1e) (w 0x1cac1f980f90bed 0x176413640f9837e 0x1b8c2bc80f90e82 0x9f4111863f01ae)) (q (w 0x24fc49983390eb6 0x4f409d813904ae 0x9741bf81bf0e56 0x15ec3dc40f98e96) (w 0x3e4397850f0f92 0x1d4c3a787cd04ba 0x1cbc11c813481f3 0x834104833904f6))))))) (q (q (q (q (q (q (w 0x6fc39581370276 0x1d4c07c864d11a2 0x1b8c37e870a81f3 0x17643ad874f0af6) (w 0x1cba09ac13d0276 0x1cac2f1813504ae 0x6bc2734135837e 0xfc43c4425d867a)) (q (w 0x1d4c425857684db 0x4ec13d820c8a1f 0x9ee0df872b026e 0x9ec31f882f127d) (w 0x1d6c0df872b0272 0x143c2ef85d30e5e 0x3e607c87570ea6 0x4e448388890c99))) (q (q (w 0x6fc39581370276 0x143e11a82ae8277 0x15d22bcc43f08cd 0x1d407a457583ce) (w 0x1ee61a8846c8e97 0x8923e4c5810ced 0x10dc41585cb01ae 0x3e439e85650272)) (q (w 0xc02112c5330a5e 0x11c3e047cd85c2 0x1cf418083cf0052 0xba433647c181f2) (w 0x44416b83bf0f82 0x3e439e83890aca 0x15943e0898e877f 0x19b607c873d0712)))) (q (q (q (w 0x1a0433682d1119d 0x1d1425a874905da 0x3e439e874f077e 0x1f94058813a8cdb) (w 0x193441f8757082e 0x6fc3958139127e 0x92411b872f0aa2 0x4e639380f90e7a)) (q (w 0x191435e83bf0f25 0x1d6c2e987570672 0x92411b872f0272 0x1d3c0df872b0a12) (w 0x19b439380f90e7a 0x4ee11c89b08273 0x3e439e85651335 0x1d6c09a82248493))) (q (q (w 0xfcc1cc857b0e82 0x95c2ce848b0b32 0x15343a287570996 0x4f409b82490a9e) (w 0x1cac09c873b0e9e 0x1af431f882f037e 0x1c9c30387090c8a 0x132c3cb8744826b)) (q (w 0x1d042bd83f30b2e 0x177c2f1875b0eae 0x159411b85770bb6 0x1cec3a780f90e7a) (w 0x1cbc30387090272 0x9ec09ac727026a 0x92619c8756844b 0xbb413dc2c70601))))) (q (q (q (q (w 0x1c9c3a4848b00ea 0x1ab438184b50d32 0x1d6c265857b0b2e 0x153c2ed83f30e8a) (w 0x15cc2bb87570e82 0x4dc11c813b056a 0x3e439e8565027a 0x4de09c873b0e9e)) (q (w 0x8942b7854d0491 0x159409a81370e5e 0x3e439e81bf0e56 0x4d6058874a81f3) (w 0x11ca07cc0f90ea5 0xaf43394137857a 0x4f619e87a88273 0x5ca0dfc54d11f9))) (q (q (w 0x159444e41738ac6 0x8562ae8214844b 0x14d2124c4b50eb9 0x16243a842b587ee) (w 0x576005815c857b 0x1bca19cc52d0e01 0x12e406040cf819e 0x9ce0ef82728183)) (q (w 0xe6625785390965 0x57215ec5d30579 0xc84465415d80c6 0xc0401b89108643) (w 0x1ddc03187c6877f 0xccc19b811a88e7 0xfac1f8830c866f 0x12be00b88c88917)))) (q (q (q (w 0x16ac12ec25d0239 0x12e60a5820c8967 0x842284c0f90cc5 0xfa4126839f11a6) (w 0x15da29ac5a50b4e 0x1c1d145a78466 0x258a003c0f903c6 0x1a8c21541e3845e)) (q (w 0x133424243a38c5e 0xc341f7839c8857 0x18be07c85fd0a12 0x7ee06c81fb0445) (w 0x22141fb896b0739 0x6f427e46639062 0x17bc30980b68cdb 0x32c4d640b781f2))) (q (q (w 0x1a0628085d08ce7 0x1922351c92f0e15 0x119a324c1f304ae 0x21bc10d46ad8f72) (w 0x1c061f984570de7 0x1c9e06c80db016d 0x1cae0da81bd0a35 0x145428d81950181)) (q (w 0x1cbe48482a0832b 0x1eba39dc28303e6 0x45c08c81cf0356 0x3720d5c129024e) (w 0x376110821f0082 0x11e023804b0795 0x121c19384cf1175 0x19a025c0f90912)))))) (q (q (q (q (q (w 0x19bc173406785b2 0x109c21488ba839f 0x3e42f743cb81f2 0x2607c80088913) (w 0x17f22f7c0f90be5 0x3e42fa45f381f2 0x17ee07c85fa8beb 0x18da2fec0f90c69)) (q (w 0x3e4318463581f2 0x183e07c860e8c63 0x602308c0f90c21 0x3e41c1418181f2) (w 0x18de07c88ba8707 0x18ea39ec0f91385 0x3e4142463b81f2 0x1d0607c8790850b))) (q (q (w 0x1f1a07cc0f90c49 0x3143e346258176 0x18ac0b247458176 0x17ec2fe47498bf6) (w 0x1d46311814c8e9f 0x77631681dd0c6d 0x1eea3a9c4290b71 0x221433b838307ae)) (q (w 0x107c1f589248707 0x19dc10280b68eaf 0x8c23d80a10086 0x166c2cb83b70436) (w 0x20c448b839f073a 0x16cc3878711110a 0x10941bf80050af6 0x8162f9830c816f)))) (q (q (q (w 0xb2405080430686 0xedc10d84570046 0x245c447839f073a 0x1c3c3888715110a) (w 0x472021c42506fe 0x25b20d6c1af035a 0x11c07a447b8282 0x8424b475b81ce)) (q (w 0x123224bc2090416 0x107c33a448d840e 0xb841cc475d8846 0x6f60de81648f23) (w 0x3f23c9c0bb01ed 0x20e23cbc0fb014a 0x24dc36f47a98af6 0x1ebe17082488dbf))) (q (q (w 0x17223dcc2e11381 0x17cc0e747bb8ace 0x124401c848e839f 0x131426081850073) (w 0x1f061c38676830b 0xee23f2c0c501e5 0x8c393483f81b2 0x29c160484b873a)) (q (w 0x2ec1604037806e 0x1242437c0f5018a 0x62c0c487fd10b6 0x3ca42dc4c50982) (w 0x216a444c075018e 0x222242dc7fd0aba 0xbc08c422f845e 0x1c4181402f8236))))) (q (q (q (q (w 0xb9406d85249113 0x15f41f785968a4b 0x216e42d8772911f 0x1dca44ec75d08ad) (w 0x8ec3b948bb846e 0x255a465c5771193 0x2dc38787fd110a 0x13b4260837f0b66)) (q (w 0x131426181731012 0xfcc2ed881b101e 0x177c40b85e30fe6 0x10b43b940b79196) (w 0x2dc3ea80c90983 0x222205bc8f90fc6 0x1bf439186c10f5e 0x21442cb836506d6))) (q (q (w 0x1f5426584b507e6 0x2dc2a785510ffa 0x13b42ef88170af6 0x178c3f981731012) (w 0x206c40784c50986 0x2de45d88cb0bb6 0x1c8e4d0853b0825 0x1e5405380610cad)) (q (w 0x35c09480f701f6 0x16e438889170436 0x6243ea82970506 0x13b405b87a10316) (w 0x131426181731012 0xc6418b844f101e 0x153447c87e3084a 0x17743f985d31036)))) (q (q (q (w 0x62646487231196 0x95c2fb80b10981 0x62440b80b70f42 0xfcc4d087d50f0e) (w 0x89c2b089a10faa 0x17a20c5c189102e 0x2dc46584510312 0x125a0c5c8c90316)) (q (w 0x7cc10582210142 0x24fc470870b02c6 0x181c32a857b04ae 0x1ea438788310e2e) (w 0x1c2c42d42278506 0x93406381f0852f 0x202411387870a7a 0x203c2ec881b0ac6))) (q (q (w 0x62440b818b0fe6 0x1ef446580b70f42 0x20c41138787052e 0x202414187a90e1e) (w 0x2dc3d087bd0ac6 0x176440d857b101e 0x205c465818b0fe6 0x57c49f41f18312)) (q (w 0x131426184ad052f 0x202414187a8862f 0x21143848655062e 0x206c2bd870b0dfa) (w 0x72c3c382570bb2 0x203c05b87a103e2 0x62440b818b0fe6 0x266c0c240b79196)))))))) (q (q (q (q (q (q (q (w 0x72c05b87fd0a9e 0x261c2da40b783e2 0x20e20c2c4ed0af6 0x1c4c38585170536) (w 0x1b0436388310dae 0x15ec27684cb0d86 0x62e32e82a68313 0x7c626784cd0c6d)) (q (w 0xc5e3d488db0541 0x1d3a18cc40b0951 0x1472260c0210142 0x1902190c4cd0642) (w 0x77c15044c38af6 0x1cd422d44c584b2 0x18cc35083f88caf 0x93c0ed86368cbb))) (q (q (w 0x59430886288e47 0x1cd426885148ee7 0x198e1bf86628f0f 0x88a3d0c02d0755) (w 0x1c723d4c2210376 0x1a43f2471d80b6 0x1ef606d85f48f5f 0xda439a85090701)) (q (w 0x14960b185248fab 0xa0414e826d0c6d 0x37400486188fc7 0x186605a85f481bb) (w 0x17ca05bc0b71025 0xca41ce47e581b6 0x61c1db43298592 0x1ff600281ce8fe7)))) (q (q (q (w 0x1422404c57f0b31 0x78428e480f864a 0x15ec331830c9027 0x25fa40bc4270852) (w 0x524108481b8592 0x944404485b84aa 0x9ac2f082b29013 0x1f5e14a87d69177)) (q (w 0xd0e1a1834b0a29 0x16dc1a585810619 0x198416745b78b72 0xb3e19283f90d42) (w 0xc9631885850dc5 0xe821fcc49f0a29 0x1a722c2c39f101e 0x14721ebc3d70482))) (q (q (w 0xc42a04661864e 0x1cd4330830c8a83 0x30619380c08cc3 0x123a34ec41108cd) (w 0x36426f453f8a7e 0xa2e05b828a89bf 0xa220c6c0b70319 0x2dc4ae4289816e)) (q (w 0x9e605b82788d43 0x248a131c0b704c5 0x2dc12f480f816e 0xac605b82b084bf) (w 0x2192132c0b704c9 0x2dc0074865816e 0x1c6605b8718801f 0x5a009c0b70025))))) (q (q (q (q (w 0x2dc3c14017816e 0x232605b88d68f07 0x1ed23b2c0b70ec9 0x2dc02447b5816e) (w 0x1d0e05b87428093 0xd8a3d6c0b70f59 0x2dc0d54363816e 0x192e05b864a8357)) (q (w 0x11ea257c0b7095d 0x7e437140b7816e 0x11ee06f86b483f3 0x19920fcc57f03f1) (w 0xe8a465c023000a 0xa042fe48cf8692 0xa1614283a291a7 0x16b419e81ad09cd))) (q (q (w 0x5c35a41ad823a 0xdbc3d6800f11af 0x15742a348db86ea 0x7a4145454782aa) (w 0x125a145c2af0566 0x1d0c15648e184b6 0x1d0a479c28911df 0xa2e462828b04c2)) (q (w 0x231600780170d3d 0x5ea145c5d70515 0x192e11a864b02a2 0x1c64114858d0819) (w 0x22ec0f282750e86 0x632114c55904d6 0x14b4458440d852a 0x22c612b859c8e33)))) (q (q (q (w 0x235a45dc5230411 0xa8246bc00f0026 0x125e10484970322 0x23d612782550bf9) (w 0x166a47cc0750601 0x4fc10c48bb9176 0x141c09641438286 0x6342b382930b9a)) (q (w 0xa544f7421990ca 0x1f403f84e691fb 0xeea482c11d0b5a 0xbfa3e6c0d70f9a) (w 0x1a02484c37105d6 0x1032340c567052a 0x5140a885d1078e 0x246624784930a72))) (q (q (w 0x18da10cc8fd0431 0x31c1f1492384aa 0x9e40f38098925f 0x1ec08b811d023e) (w 0x253e06b84e89283 0x212477c10511dd 0x53c48285ad067a 0x27fc08e82130a86)) (q (w 0xd642e341e383c6 0x6aa2a1c2f306ae 0x22c09245c7820e 0x4640d582790b8a) (w 0x59c04780588b8b 0x4740f3827882cf 0x24161bb807f013e 0x8224a8c1030355)))))) (q (q (q (q (q (w 0x24ca4abc2550292 0x19b627e866d0502 0x11da462c0131189 0x26fc4de49598682) (w 0x5924aec0f7132e 0x15640f141bb8376 0x23bc08c41e381a2 0x4ac026812892bf)) (q (w 0x23ce08288f2809b 0x13647982890099 0x2124b0c8f30231 0x454156833b03da) (w 0x2586479828912c2 0x1cda114c5e10451 0x37c4a8473780be 0x258e07184e892a3))) (q (q (w 0x143c15981e90511 0x9843a182b08a1f 0x16d2130c50f04de 0x544a8426f89ea) (w 0x221423883288563 0x9e408e4329905a 0x1d0e1a181ce8a1f 0x6f649981bd0b71)) (q (w 0x15da4b5c0d70269 0x4f401d496d8bb2 0xb6c0ab897d8926 0x261e283812a92ff) (w 0x1f1a4cbc15110d9 0x25824d2c0df01c6 0x9a613480d11182 0x159c340850111ed)))) (q (q (q (w 0xb2432e48c182d2 0x8bc06889a48cbb 0x7ac04e422f84ee 0x1ba24b0c18d11ef) (w 0x20ec10d49ad888a 0x78439249b1884a 0x1d5411487f6937b 0x31c0f142298f4a)) (q (w 0x9a24e0c3e904d6 0x9a63aa87210162 0x219c2c483391101 0x9a420e8425104a) (w 0x1e9413584791382 0x632114c8230452 0xbc41df426990da 0x8543e982688673))) (q (q (w 0x5dc0bd81c104ca 0x9960aa8075042b 0x2242134c9630d69 0x211c45547d392ea) (w 0xc3429285f290db 0x17c35a48819052 0x37c352405f80d2 0x1b8632f86e08d4b)) (q (w 0xaf615e84e7037d 0x5560aa88df0429 0x88210ac045039d 0x58c25248ab8c9a) (w 0x1eb423244a585ca 0xc3c16f82fe92eb 0xe640e38733125a 0x18c0b5817905e2))))) (q (q (q (q (w 0x7f40a7818c82f3 0x53e13182170426 0x22020e3c1df0bf9 0x128a0fec5af0d82) (w 0x5a16fc4f102c2 0x1b9a278c3ff081e 0x10b43cb80e3018a 0x1cce03a86e789d2)) (q (w 0xf72357c6af0739 0xe7435788dd0a3e 0x1ccc3c543dd8996 0x41c3744733925e) (w 0x147c3838596925b 0xb241ce86af11ba 0x25ec37444d789ae 0x24be1cc880a8b2f))) (q (q (w 0x1e4627587911015 0x27062b085d90add 0x722399c8a10e65 0x1a5c49c86c70e2a) (w 0xb8c21484f7076e 0x13de22689ac8393 0x8824d6c14b11a9 0x7cc14182e107c2)) (q (w 0x243c4d280fa87c3 0x2d43a149c380ea 0xeec23880450166 0x1b8c36d82230416) (w 0x1c1432a86070b5e 0xdfc38587090dfa 0xa123a1c1f30996 0x255c1dd821b0686)))) (q (q (q (w 0x16bc36c82858442 0x1adc41686550c0e 0x23c424283f70d7e 0x147c0f984cb06fe) (w 0x121612b87430afa 0x181c2d786db0509 0x1c2437e87050caa 0xe8a142c1f306fe)) (q (w 0x1b6c1dd821b0686 0x82c31f86450b5e 0xb2414288b10736 0xdfc3a1857d090a) (w 0xa160f984cb04ae 0x1c2430381350415 0x1ccc0f982570e16 0x1c941b288128687))) (q (q (w 0x19144fc84650db6 0x2c42fb820b07d2 0xa1406b843f0e96 0x95c3e2845103e6) (w 0xe8e39984cb0b62 0x208c400881d0bce 0x37c36e44858532 0x1b7235fc0f7137e)) (q (w 0x243c35f80bb12c6 0x3dc06b87428d7f 0x1ccc12b80050e66 0x1d0c05889d68e87) (w 0x1afc38587090c0e 0xa1235fc73304ae 0x1afc2bd8821129e 0x17642288733000a))))))) (q (q (q (q (q (q (w 0xb841db46bf8476 0x3dc05d805e8e87 0x38c23d481381f6 0xbca23dc90f1026) (w 0x20861808305069e 0xef24e6c4eb0731 0x11ea1dec42905c6 0x121411d84850d7e)) (q (w 0x1cdc48786a488f7 0x2552352c0b101ee 0x1c242da82a10a1a 0x234430388450cb6) (w 0x1a94286c20b0c7e 0x95c3ff81f30506 0x1764402857b0e66 0x121423d88030476))) (q (q (w 0x121602a86b488f7 0x16d609685070ba1 0x1a960ab82db0925 0x14404887590025) (w 0x2382048c7c708e6 0xa0407c447391a2 0x96c11082090fc2 0x1a4c32a86071062)) (q (w 0x1afe0f982570d36 0x125e32f8607092d 0x1a6c349860711c1 0x4dc29287408e6f) (w 0x1b1c49c86390416 0x234440b86770cc6 0x19443298429084e 0xa0c11086f50c9a)))) (q (q (q (w 0x7cc12b837f0af6 0x1d664bf89a4826f 0x86a3ffc0b100ea 0x16bc40bc3bb119e) (w 0xfbc3ff820b0c7e 0x95c3e2837f07ee 0x233e06b81f31046 0x4dc46787ff0bed)) (q (w 0x1f1423c845101ae 0x11ec411873304ae 0xa642d885e68fff 0x14cc2a2880e919f) (w 0x1eb41d0897b058e 0x191c23288dd06ea 0x17dc10587c707d2 0x10fc05880c50176))) (q (q (w 0x1ffc46788250e96 0xdfc411825703e6 0x4da323c47b0e66 0x1406b873308f2) (w 0x1e5c07186d28fff 0x8ec03a86c9119f 0x8ec27447ff8ffe 0x1c5c32d895a91c3)) (q (w 0x82c24b88d10e12 0x7cc14180db01b2 0x23824adc57b04ae 0x191c2ec847b0ffe) (w 0x37c48786b488f7 0x204a3ffc23b01c6 0x11ec3ffc7ff0476 0x25d43e3447b8c8e))))) (q (q (q (q (w 0x29c062810f020e 0x14b429c8494821f 0x204e0ab82db0c8f 0x1eac10484831161) (w 0xfcc12b88d11062 0xd2410a497583e6 0xdfc1dd821b0446 0x11ec14c85ec842b)) (q (w 0x1fb414287f48693 0x95c34385f6850b 0x8524bfc3f30e66 0x25fc14249d583e6) (w 0xa6406b85e90b62 0x14399834908f6 0x82423e8598850b 0x11f646888310cee))) (q (q (w 0x1666212886d1285 0xa1614288e10691 0x2272436c13112f1 0x314242489d8e6a) (w 0x1d421680a5077e 0xa142748397090b 0x266a142c3490476 0xa642f449798ac2)) (q (w 0x5dc0e0816e92ff 0x25e44bf416f82f6 0xd24142854f08f6 0x88c26883f882f7) (w 0x193436c8735061a 0xfcc17284730e82 0x70639980b303e6 0x20c43d5868d1161)))) (q (q (q (w 0x2d405989d50c9a 0x108c1f982570bee 0x702142c21b083e 0x1afc1dd821b083e) (w 0x95c2fb80b506fe 0x225a0e0c73307e6 0x18bc39a88dd0afa 0xd9c0e080db0e82)) (q (w 0x2d4059837f06d2 0x1ccc1f982570bee 0x1c0421181c08693 0x1c2414f84968383) (w 0x1d7426888b10a3a 0x1aa436c845d08ae 0x70406d84730bea 0x17dc05a80b303e6))) (q (q (w 0xd2439983f304ae 0x257c09081188383 0x7a4155804c8243 0xd2642989c2809b) (w 0x38c06f890f0d65 0x11d419a43f98bc6 0x37c48786e4866b 0xd2442983f901c6)) (q (w 0x5ec42984e902f6 0xaac479811a87f3 0xd6c17e42ab83d2 0xfdc1f7863686b7) (w 0x11442d885e488f7 0xd9427588508bc7 0xb8440582ff0efa 0x1b8c1dd846f08e2)))))) (q (q (q (q (q (w 0x132c44886fd0b5e 0x19542d782148c5f 0x2cc0f987090dfa 0x193434982148dcb) (w 0x1b942ce82070df6 0x2cc26581f307e6 0x167410384868dcb 0x1b940fe86fd0d6e)) (q (w 0xfcc26b84cb0166 0x1ea431b420786fe 0x20bc35e84870292 0x1c844b9868b0846) (w 0x15f42bf8207073e 0x135c163862f0a3e 0x1f141bf84cb07ba 0x81e39981f307e6))) (q (q (w 0x1a9416d88550725 0x208c00d82071002 0x269403a881d01ae 0x5ec2f1882510a6) (w 0xb34103462f87f2 0x81e1f9837f07ba 0x124c352804f057d 0x16740a384c902ee)) (q (w 0x93447746b7841e 0x81c40086b78d6e 0x4b409480a700ea 0x237420e86070e0e) (w 0x2c41cf87210d1e 0x1d541bf8291141a 0x207439981f307e6 0x208c3d285e3104a)))) (q (q (q (w 0x5ec429862f07f2 0x1b9622885e48bc7 0x15f42fa85f31139 0xf7426b8891059a) (w 0x1ada37dc3f306fe 0x1d540968129014e 0xb4c3dc40a78162 0x107427b83b708ae)) (q (w 0x1d437d8801014e 0x1c1c0f980d901b6 0x237430385af0d52 0xe7c3478685110a) (w 0xdfc1488a0d0162 0x178c41183f30f8a 0x18bc42986e5103a 0x5ec3d2873307f2))) (q (q (w 0x178e3438720814f 0x153c0ab833502dd 0x1e6c16383dc866b 0xeec17083350602) (w 0x1a1c1cf86850b5e 0x38c06f86b300d2 0x1e9c1f9837f01ae 0x214c27488530f46)) (q (w 0x5ee0bd80a707f2 0x15ec2d9850b12e1 0x1b72285c3f306fe 0x31405d80fb01c6) (w 0x16ce11b8075085a 0x2c4170860912e5 0x2014265842d077e 0x37c3698069066a))))) (q (q (q (q (w 0xdfc1cb842501c6 0x178c06b83f3046e 0x176c2d980d707e6 0xfe61fc80a702f6) (w 0x115a2d9c23709d1 0x221442286a90a16 0xfcc1bf839f0d0a 0x29c2d9817a8a17)) (q (w 0xcd435a43f987f2 0x121407180df00be 0x29c0bd8237072e 0x5ec11b84e907f2) (w 0x109428540a7814e 0x88423e864c82f7 0x15ec12b837f026e 0x256a09bc28303e6))) (q (q (w 0x35c09a881d0686 0x208c3e2857b026e 0x1d6440041378e66 0x1d4077881d0746) (w 0x1e9409b88251386 0x259211bc7f71046 0x10fc4d143358526 0x8dc09a820b0c86)) (q (w 0x1fdc09b882503e6 0x208c3d28257014e 0x166441241378e66 0x1f7a11bc3f304ae) (w 0x115c104873508fe 0x1c2437e875d0c0e 0x36c45887410bea 0x135c26583dd0d52)))) (q (q (q (w 0x1f141bf8975040e 0x17dc05a80b303e6 0x81e399825707e6 0x17dc05a86bf0509) (w 0x115a142c25707e6 0x19b43c343438fe6 0xd0c211841f0eba 0x1aa436c866f0daa)) (q (w 0x11cc3a085f50c9a 0x70414280db0e6e 0x17dc05980b5040e 0x8dc2d8881d03e6) (w 0xdfc09b83f300ea 0x208c3d282570f8a 0x221c22b41378e66 0xa641a441c1873e))) (q (q (w 0x29c4d54137826e 0xb8c10240a7826e 0x18a40de413785ca 0x1c940f6805c840b) (w 0xfa422b836506d6 0x269406f80c50242 0x524025405d8eaa 0x18e42c182df0bfa)) (w 0xfac41686770d8e 0xef4349869707e2 0x10941bf821b0e42 0x12e276847103e6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,2271773491464582780496249394085892),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(19,1153045214564835473),(23,120958896783493),(27,7342691439533838475398),(28,73753182891143742128226472),(33,63639366426696328461942222926344003650),(35,122060220211335),(36,1121523315976626344),(37,11601929382714764521210639926305426591732639907860),(38,636368282696946045318790922375),(43,1148554810150936802),(46,58491062330019685488874333735779835998),(47,1135000024628928636),(51,959381083127947397),(72,74961850406791845581545604),(81,130869245464505973024653331),(83,9297920179767735935061),(84,1400689310483333182),(85,12081062043),(86,1108007568553951367),(87,14429888659),(91,1040433780048076967),(96,307042076661112988413951754284),(103,8117526758669507674244),(104,846777897163497605),(110,767548818697306953360269688836),(117,1117010918779699332),(124,32040223829836485148057604),(132,1126021967399051411),(135,1117016417545445525),(136,125908377288852),(145,136904298733752),(154,11342626837),(155,2150190460839210870385628521054212),(156,224307217989731),(157,139104933036225),(158,16913375373),(161,1098979476296196244),(166,1315106069726666756),(167,73751264213558706180472980),(169,1720444885033271358),(170,9335083926778918805640),(173,810742502202318980),(174,8523422683936004055175),(178,1324114368627269638),(179,7305698876042572267655),(182,9076838540037124849798),(183,8486331029157569429638),(185,1121527164602957921),(188,628943363835726086382564728964),(189,38388006967742993730805780),(192,1806001728584532012),(193,1135012671898681519),(194,38388006967746293205024828),(195,1468229559052197894),(196,888879336213870784220666568769),(197,29319919527907518755242016),(198,102266259734690),(201,114859759342597481028755488),(202,500916249433740747871160036878566971506754),(204,314474552673922235021151223861),(205,128452353101016640017170444),(213,8191345249715840270484),(214,76473782561665818245431444),(220,886461786031288140784654999584),(221,1324114369768120326),(222,7748648080280028711807097214771206),(223,1148557009912430780),(224,29319919527918515348176916),(227,122105677222655503525879854),(228,38387232159450403762200638),(229,16712122549),(231,30830486412040401280090116),(238,152464114477142015958780054190553332850734),(241,76472675504795624666374292),(248,2292182188181463838263381710028846),(252,1860055372158091323),(253,170430141087763),(254,4605248180502201430216288426346504338872090628),(256,9298023808193998979227),(258,7951650444517905789264671900344326),(265,846777897163456660),(266,56830784619348350871507127334152060932),(268,9445881505701604638870),(269,1540282755446382614),(274,1121520016703504534),(275,38388006967746290856239157),(276,41209800280884839879809844435835420694),(279,1139547057516093609),(290,623988277804311466755734274188),(291,9371945894126522908814),(292,13208440776058035019846),(293,1126004373065261234),(297,114358941237381),(301,15385147558008279416877),(302,1067478470777864340),(303,106115557081250),(304,9445872482560236658850),(305,103915996954786),(306,9335083926778918805666),(308,9297987768399581708412),(310,12987016787981436035104),(311,14093884496544566591535),(313,4612194975767178092576),(314,9445872477612233072813),(316,139100905914530),(317,13288669253),(323,1071978770998018193),(324,106115691282594),(325,9408978994412817555618),(326,13208364209916567396422),(327,115465033918152339079282710),(331,1396207702229131317),(341,636367678234036238004203569292),(344,122060555845779),(346,1878069770868924493),(347,139102516822221),(350,77078356174464369856839852),(351,887298196832829572),(352,896305396087570564),(353,950348591616016516),(354,125908377272518),(359,37480390189264943884836868),(362,112713230590085),(366,129757741613093),(367,13208377720715449483311),(371,1468229558850871302),(377,1035945575865442438),(390,15053020595190753755202),(393,932334193106534532),(395,314474553079777614144354091056),(396,123709488275664),(397,119860593524899),(400,1032553218108844285700589854768),(402,8377615646859404097766704512614444),(404,126034354081518715711144013),(405,128452353245149422426816524),(406,13758939272),(410,140202632241302),(411,112713163833498),(412,8523422699327086198919),(417,58492969205788484080612352138458841094),(419,13208337187768711651407),(422,128452427041132916653998094),(429,936862535101046920),(433,76473561164703735578198178),(438,1513271053555212304),(441,140204713124084),(448,1531277205727518788),(449,20941183859800062961673525163811383460534279850194700551110660),(457,9298226478423836270728),(458,981902380739747986),(460,130857387475110),(469,120960574849172),(472,1130537661654278292),(479,1026937276561793160),(480,136905708183721),(481,1108007568822427798),(482,9224385468831423414426),(483,1148553160883421371),(485,2576128491667288936085707345477676),(488,17114521735),(491,15053110685878018875453),(492,126035018123768025208995866),(495,140752589643931),(496,60148745390680775588225046),(497,12349415572),(498,123709958095053),(518,1148522920823586978),(521,16980287698),(528,4685909893919564873760),(533,107598567378292548068548676),(534,16711491732),(540,8449559153044570308740),(542,15101296847),(560,15369674899),(571,139654017433774),(573,2535563671855448907461402672087084),(580,1751936540138848260),(581,123314344747336099095494722),(582,881445952805698018997334089749),(585,129757741613220),(587,71946493676246669305866396131615981574),(592,14093884498192760496193),(594,31435871731117794428895239),(595,26297162157932335048474646),(596,123709823836368),(599,981897982156251301),(601,9445872501804106219668),(604,11363649242107861958661),(608,2150098843603384418180325745795078),(609,14093884498193834369118),(610,11806479219254303899693),(611,1148555905367113890),(617,139104932913336),(621,33853944789819434383802372),(622,13429788193594314162220),(623,170430141284371),(626,140754200354951),(627,130307430383788),(628,12349415574),(632,123709890871443),(635,140204377366732),(637,140754468937959),(638,13503584176538181550126),(643,16040902799),(644,30225949706249592599789572),(646,21104030036377520079543816585977675796),(647,9335043388883439091852),(648,140754200477925),(649,120960574455877),(656,309514329740872988338164072470),(658,13209409045030117236743),(659,140754468741325),(661,1909593318791725106),(666,42540427933790804630471768255534235668),(671,1130537662728151236),(672,98967322140813),(673,633902378359595182179548192902),(675,8449491592453157101716),(692,120960574963893),(693,127008023134358),(698,936844941103079560),(699,17181909176),(700,140754602959068),(706,6896266878942124250284575321800708),(707,14905536733288342437946),(712,314474553079800153585719427120),(713,1715922041267961924),(715,9408956491259832811724),(716,38388006895682650913644604),(723,17181909173),(725,1153060608667254972),(727,3383639),(730,77078245480481431733387414),(731,8276168942867201469388755357417534),(738,5213210694031190230580181733638289),(739,8191345281052458533012),(742,1153061708313116862),(743,131401304367238),(759,1769950938648330244),(760,13960249477),(761,1842008532686258180),(762,1787965337157812228),(763,4612100396326377136148),(764,126033542186047456325828627),(765,1823994134176776196),(766,1819512527466643500),(767,7748447747163028619411),(768,15385147558008749203476),(769,1121526064957112516),(770,11806479192865823432736),(771,3547445),(775,1751958533056086060),(776,1769972931565568044),(778,3350805),(779,9335178538109449806012),(780,119989023840511190087385094),(781,3186971),(784,3350817),(786,136349442162820),(787,3350821),(790,277330608654923736974124138512),(792,1783483730447679532),(793,14794766178158820032578),(794,1842030525603495980),(795,262470492037476332793191841836),(796,14942340130748496445506),(797,421967749342159461738097653846165642330116),(798,13134568226422474448964),(800,14093884496544566927454),(801,11400650838089163833364),(803,135805055565988),(804,4686035998006323879974),(805,69218124462923470450475144),(807,3137847),(810,3547447),(811,8276094662233603991441755060322336),(814,20605184120177088693891282883716882498),(815,3547457),(816,555401969594952438438998576675246869856304),(817,15385147574503235821645),(818,262473514794756239832709087236),(819,1396172513696170031),(820,3318087),(822,906265805156997957200971833397),(824,124826092304153396034289690),(825,101167217647749),(826,14610298737421724516418),(827,1878068121400131634),(828,1896082519909613618),(829,1945622115810689074),(830,12544348973408069525524),(831,14757962780698666025018),(832,1148555359436914863),(835,16711491605),(836,15101255815),(838,37783101318059662709923844),(840,1121523316177813670),(842,990895283725566097),(844,3449189),(846,140754468741342),(847,92368775725188),(848,1153027619828400290),(849,7708197100478707265419444872511524),(850,129757741392005),(854,140752589652175),(855,267426484283635825972804730948),(857,864771401797632064),(858,1134987379439861884),(860,126034501659974905484714052),(861,3137877),(862,3481957),(864,3383655),(866,3449191),(867,3481959),(868,1507461),(870,1396172512689307655),(877,3481969),(879,1661881595122647120),(880,3023169),(881,1860053722890649650),(883,9187307310006181888052),(884,136354073264332),(885,188570405322774),(886,77380587633871626778149068),(887,8449437547607555735699),(888,1035926878865449012),(889,1589822351347458070),(890,4685896380921659506710),(891,140754200461543),(892,1878068121400131637),(895,1531305793096949842),(901,14020088513050473963580),(902,15384967400829514850324),(908,1112492474403037332),(910,9933299847),(911,9445881522749001416894),(912,3468402264857574031380),(913,153825243944818341567565991144043246395436),(915,3210030734989714432004),(917,13577312602188096593959),(918,13577880060690827116592),(919,2398355985747843350550),(920,1720444883154198590),(921,1384500),(922,123314603042287727034376258),(924,126035018191326966817792050),(925,4685765761686911189014),(926,4605276765716465124106420426129301742576713772),(927,19647332235247982129479712),(928,15089819494550180372486),(929,1540340480276619346),(930,16644219014),(931,126035018155287723565793317),(932,30830043577577798159613956),(933,11342626964),(934,1148553159339819206),(935,262463237744553761983627837444),(936,1747451633954234372),(937,14093884489945752133694),(939,29319808824936074953621524),(941,122060220301447),(942,119687567288493311217205314),(946,125909182636167),(953,32040297616812779986280454),(959,114361021636741),(960,37783433282889047305846804),(961,981896880765149317),(964,12987016787981905797152),(966,136905640345652),(967,1098979476296319109),(968,1116983974502907975),(969,12349259923),(970,12349259909),(971,12349235336),(972,136904701681848),(976,990909025943101573),(981,15385147560759206117436),(982,123709689569415),(983,101166412382341),(985,14429511775),(986,633901773896676362166604251298),(987,1098999269652856979),(989,9445881521099197178046),(990,14647106643978392584196),(991,14020097521898996146236),(992,15385134050510213890067),(993,208915598762076),(995,136349240836228),(996,15385156568508619440178),(997,135254360342663),(998,12618455734966553337938),(999,118211393142934),(1000,1108012517093875847),(1001,7708197100478707265419444872773700),(1002,4549814823296755220680847943430616209927749636),(1003,1148539962515439761),(1008,1711436584052072507),(1009,32154296157679423470242701413088021550129748590636),(1010,15089828501747421822980),(1013,127007552766087),(1022,3763487110841554223108),(1023,138555176591484),(1028,1711436585125814331),(1031,9298258017367942070468),(1033,135805055344773),(1035,465527215438950560121555613528082893783062),(1037,12544240887016878391373),(1040,1035945575193837702),(1044,12618036870511105556559),(1045,1148541614467727510),(1046,3416421),(1047,3383607),(1048,3416445),(1049,37782916796576829731733536),(1050,125909249728676),(1051,130857387319462),(1052,14093884496544566927422),(1053,12655038445049581412374),(1054,1148557009912430812),(1055,1540282755446358035),(1056,76473782476094126723580058),(1057,17114521810),(1058,3383679),(1059,3137917),(1060,113812809744520),(1061,6896247072506069346554818867683349),(1062,123709488226454),(1063,1098995421160833157),(1065,1515584),(1066,130305886814344),(1067,16443154556),(1068,1157562001754161216),(1069,11363649248705133256724),(1070,98964368785460),(1071,9002970490149545255045),(1072,1099005318040944804),(1073,3121473),(1074,77380661402821424854696098),(1075,141295700901952),(1076,17181909056),(1077,140754200043689),(1078,34156139369260889183625233),(1079,896305396356022406),(1080,210015244607582),(1081,25692699239116721896177684),(1082,140754200477909),(1083,140204713124024),(1084,1515701),(1085,1153061706366836926),(1086,9003042556543770403012),(1087,1445708813008764960),(1088,32704912707004907159116139902454500052306900434948),(1089,12654961887705280823366),(1090,3416405),(1092,13960265873),(1093,29319845709414273399390228),(1094,136905574113464),(1095,1711436585126027349),(1096,14020088513050473963612),(1097,6124994650490130194503),(1098,1720444885033402462),(1100,3449173),(1101,1535756613347213332),(1103,140754200223925),(1104,1515572),(1105,9445881522748867313852),(1106,29319919473864323226796064),(1107,940942028867007175288410374204),(1108,136354073264205),(1109,228702579736598),(1110,2398355985747843219478),(1111,14295867540),(1112,14020088505352482988085),(1113,139104932864184),(1114,10067542161),(1115,114362498449541),(1116,16980549716),(1117,114859316620739711664037924),(1118,1098981675520925843),(1119,968383332164452484),(1120,1148544913472086185),(1121,9445872513898734166197),(1122,119860593524904),(1123,14295416968),(1124,8043748802220791185540),(1125,32040223973969267557703701),(1126,14093884491596093440062),(1127,9371774734798144176254),(1128,3416373),(1129,14905446628856175214636),(1130,3136315825087020564500),(1131,1135026966690889852),(1132,2271899778577775274351287710793772),(1133,1135030815786934396),(1134,3514709),(1135,101166412488840),(1136,16711491734),(1137,11275509844),(1138,123709488152726),(1139,1396185707835703318),(1140,1396185707835727894),(1141,9408947493957323702462),(1142,139104865722574),(1144,2535581006341135292622127065735221),(1145,58337607600934473249865883),(1146,14905446628856040955950),(1147,7674624750317173063816),(1148,13289160873),(1149,12349513864),(1150,1153061707238989974),(1151,9445881522749001547966),(1152,3121463),(1153,12987070831177568526368),(1154,626464158362407491331882623112),(1155,1396185707835703334),(1156,1040445326530584712),(1157,13758505093),(1158,135254360342735),(1159,12349415557),(1160,1026937276561686660),(1161,76775054650753708889129102),(1162,15436906723),(1163,3449175),(1164,5172633492704075357890885084283049),(1165,9445881522749001547998),(1166,4686022485557972975654),(1167,13960265861),(1168,1026937277233332422),(1169,17614096554156082120668584884350394414),(1170,29319919527918515347783700),(1171,37783433305411993916112928),(1172,15385021453372368724036),(1173,169328817643556),(1174,136353267941531),(1175,1117023562760503398),(1176,12618144956902162448454),(1177,170428463489062),(1178,37781330218939061262090262),(1179,1932097572764876880),(1180,3514711),(1181,2810167),(1182,3210102802481169088534),(1183,1396185707835727910),(1184,5131994374424251488502492041379973),(1185,1711437685778513980),(1186,29319919527907518889558048),(1187,1117012568046706831),(1188,1540282755446382662),(1189,19647332235247982129446932),(1190,176475777441830),(1191,12349415447),(1192,999920074428154003),(1193,12618144956902162473030),(1194,14020088513050138124341),(1195,11363649248705133297709),(1196,139654017171535),(1198,101167217836180),(1200,515039277813558409672782889096),(1201,12349415559),(1203,140752589668559),(1204,17181712591),(1205,11341586453),(1206,140204444491960),(1207,8302021206160155213958),(1210,126035128835760413234176053),(1211,15385147558010427047996),(1213,140202498285778),(1214,76170776127303093832450181),(1216,1098995421160833117),(1217,1157564209166614592),(1218,13154451537),(1219,1076486769678467226),(1220,138555176722556),(1221,12349243537),(1222,120958896734355),(1223,1121513419298078868),(1224,29319919505397767626555414),(1225,92368775749764),(1226,1144031964371361887),(1227,1139536614974136489),(1228,1445708812874547232),(1229,136905708437673),(1230,11275526276),(1231,5071211541165059919798140304507026),(1232,136905708183736),(1234,16644235396),(1235,120960977436820),(1236,29319919527919614859411478),(1237,17181909161),(1238,30528513261094473681764357),(1239,12349259921),(1240,4685909891720541642774),(1241,111225344855152483302244369),(1242,950348591616041092),(1243,92369111359625),(1244,12349145223),(1245,12349218951),(1246,1116971880008917041),(1247,12349243527),(1248,140204444647649),(1249,16644505769),(1250,67102983902949884310978694),(1251,11275509894),(1252,1121526065091354820),(1253,1121527164602982497),(1254,127006881923183),(1255,6973648462321869226120),(1256,13134590746619634556964),(1257,4612122917624860639254),(1258,56830784619348350871507128983419502596),(1259,169328817643540),(1267,4686036006802551218229),(1273,15237582615368918777926),(1274,127008962683044),(1275,14765695109),(1276,123709958094993),(1277,10067517573),(1278,140203236540623),(1282,9445881514501254799550),(1286,101166412382356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570471,get4 s2570471 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570471 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1425c85811101 0x181c1948677122e 0x233438b870f0e22 0x11c40f9842506fe) (w 0x146a025c04b01b2 0xe82090c6d706d6 0x22141068585004a 0x127c497420791a2)) (q (w 0x16e40af82e109d6 0x28343d78624846f 0x101404282aa850b 0x4941af844f0622) (w 0x7b4154804d11e6 0x1ebc138864b03d2 0x16c43aa83b3050a 0x12943a0820a809b))) (q (q (w 0x18cc33f827f049e 0x23441948677061a 0x7cc053859506fe 0x1c92142c4710e66) (w 0xaa60eb81e10efe 0x9fc24f81f10a2d 0x88433382230776 0xa1432686930db2)) (q (w 0x7cc1bf8423083e 0x161c39c42ab8e66 0x93c31c851d073a 0xa84190845508a6) (w 0x1e0a190c885054a 0x1c941bb8941080a 0x1d540eb81e10552 0x1b6c32c83208553)))) (q (q (q (w 0x7cc1108651105e 0xa0440d86368643 0x22144ab832104fe 0x1cb2190c1f311a2) (w 0x9fc14085d103e2 0x193436c822104fa 0xaac40585670642 0xdfc20e8423083e)) (q (w 0x20942c487c50b2a 0x7c639981f3014e 0x1ccc0f982851155 0x4c40f082a4850b) (w 0xa040b084a68557 0x17cc31a82e301b2 0xe7c12783d70706 0xca44ab820b0972))) (q (q (w 0xdfc46888850cee 0x1ccc0f980a70b2a 0xfc4332432188e2 0x40430d86228693) (w 0x954127814d07d6 0xe7c00180d90bf2 0x2214103820b041a 0xe1bf81f311a2)) (q (w 0x1caa1c1c9cd1015 0x6f43a487130db6 0x17bc3148283127e 0x7c414d82208747) (w 0xef639981f3076a 0xdd412689a7001d 0xaa4232873b06de 0x4d406b89a50822))))) (q (q (q (q (w 0xe7a1eec0750162 0xfe644283a10cba 0xce41df875510dd 0xed43a582491016) (w 0x1934361822101ae 0xdfc1cb847907f2 0xa0c03a81f30f8a 0xb3a1dac4270852)) (q (w 0x8341d0839f004a 0x88432688d1110a 0x212012c1f306fe 0x119408d83750342) (w 0x104408780c513f2 0x2354126814702ea 0x21603a81f310e6 0xa8428e82550181))) (q (q (w 0xd941bc872503c2 0x57c04282c7060a 0x196c32686d9127e 0x36c06c874b040e) (w 0xf741da802501ae 0xdfc20e8429084e 0x7cc3e280a70b2a 0x1fdc14180750e66)) (q (w 0x17bc46682048183 0x1a140a58655108a 0xa0c1d088d50d1e 0x1f144c283a28237) (w 0xc343e4870e8343 0x81623881c9119a 0xefc49c82e11291 0x17cc10281a10ca6)))) (q (q (q (w 0x46c16382c9059a 0x1f141bf839708f2 0x36406d873303e6 0x1e4208dc2830dea) (w 0x252446685b902be 0x1934349870f127e 0x1d2c08d81a1840e 0x35c06d80d9026a)) (q (w 0x207414180c10dea 0xdfc3fb85d5104a 0x7cc42987c5014e 0x30603a87331386) (w 0x9e40c683e90d29 0x202c44288c1073a 0xdfc11082850c9a 0x7cc3aa87c5014e))) (q (q (w 0x22a208dc8250e66 0x4b431b8107011a 0x1f1413e827f0252 0x51c2d181b0826b) (w 0x93c03e8209023a 0x230431b8279031a 0x193440582c911a2 0x4d411082850236)) (q (w 0x7cc3aa87c5066a 0x107c211841d0e66 0x1c940ed81df03ae 0x270c42981f103c2) (w 0x3042128825103a 0xaa44d2411b814e 0x20740f880750236 0x10944e18853014e)))))) (q (q (q (q (q (w 0xce4405411b8182 0x31409a87c7050a 0x1c9408d80ef0176 0x7c40f081df03b6) (w 0x214c03a87c5072e 0x107c211841d1386 0x11e40608425103a 0x1b6433685148237)) (q (w 0x1abc35c84710c9a 0x1cd418684cd0592 0x26b209ac6d50916 0x1d042f981b1859a) (w 0x36c06c81350553 0x1f14399837f0236 0x107c21189c310a6 0x46e0608425103a))) (q (q (w 0x41c0eb87830f8d 0x6ac48282a5007a 0x4dc0e7872512a2 0xaac1f483f108a6) (w 0x24e432c839d0776 0x1934329882f110a 0x1d543e2837f0442 0x107c211841d00ea)) (q (w 0x1a2c36d851c8357 0x18c41ce84d503be 0x17d42458735061a 0xb3e05a80b30e82) (w 0x152c2e884750a0d 0xb3c01e87c71026 0x2ac0838103072a 0x9fc1408129025a)))) (q (q (q (w 0x80c1cb81ab04fa 0xdfc1d981f30f8a 0x162420f8423083a 0x155440e8425104a) (w 0x2d405980b1014e 0x25041bd41ab8e66 0xc042d184e1069e 0x269416d86a5060a)) (q (w 0x1ba21cac0750eaa 0x246414385a30b8e 0x14541dd84eb05c2 0x194432986db1272) (w 0x155440e85890eaa 0x4b40838946889f 0x113c110827d0252 0xda4193886d0e4a))) (q (q (w 0xb1c1cd8665063a 0x2c405a83950356 0x214c0f984510f8a 0x10741bf87331386) (w 0x209440e841f0846 0x200405380c1084a 0x1f8c11041ab8236 0x95412786550d52)) (q (w 0xe84439868f110a 0x41a4444f83e6 0xdfc4428003073e 0x65427589188693) (w 0xd54374831d09c2 0x4b417f810706ca 0x1f3413e82e10252 0x1a4c36c82210776))))) (q (q (q (q (w 0x113c16383490c9a 0x1d43e285950356 0x1ccc4e1885303e6 0x107c211841d06fe) (w 0x1094412881d0b12 0x200405385550182 0x93c16741958236 0x7cc10f84970e56)) (q (w 0x1b6c34786550e6a 0x1d04245839d0d16 0x9fc14082ce8357 0x25ac0ca41ab8356) (w 0x7ac0f3818c8693 0x87c392815f02ea 0x1f8c0f3c7550556 0x235412a824f028e))) (q (q (w 0x7ae0f987c510e6 0x1c940a887d70319 0x114e3aa82ab03ce 0x2240ef80970e49) (w 0x2443e3863706ca 0x6c165801d003e 0x18c200ec0870f8a 0x17cc2fa866103be)) (q (w 0x4b40838103003a 0x9f413f82810252 0x1aa436c81eb08a6 0xc32d864d0c1a) (w 0x36c06c83350692 0x46c400819501ae 0x108c20f8825103a 0x1d43e2841d084a)))) (q (q (q (w 0x270c42980c103e6 0x27ca00ec37f0e66 0x16e40de8685093e 0x7e1bf8043073a) (w 0x20b426e848d0541 0x1c3c0be81b50cbe 0x7240de87490e2e 0x24fc00f83f10916)) (q (w 0xa0c053859506fe 0x17bc31487410d9e 0x2cc05a89b101b6 0xfc42db40878e66) (w 0x24e438b839d12a6 0x19343298655110a 0x1aec1c0409186fe 0xa0c04880870e62))) (q (q (w 0x1ccc4d880db0e82 0x6f449d8930810f 0xc3402181c90b6e 0x86a021c73306fe) (w 0x21fc15540978dd6 0x2414496411b8262 0x23b403a87550b8a 0x11c40b0832482fb)) (q (w 0x1aa410f89570686 0x221432a86070b5e 0x5860f9868f0d0a 0x258208dc36b0235) (w 0xdc404683350aea 0x46c392817d089a 0x1d43aa809701ae 0x13ac23784ac832b))))))) (q (q (q (q (q (q (w 0x4d433f834d0cee 0x145a0dac1f30e6a 0xa7414f82090906 0xfac1c084fd1352) (w 0x202c2b381b50616 0x17d40b18045007e 0x60431a86310da2 0x88c4ab815f0c22)) (q (w 0x195430388850db6 0x86c34d86930d2e 0x1f14053859506fe 0x1ccc05a80b303e6) (w 0xfe140827f0b62 0x25244e881870a39 0x19142d786bd0db6 0x52426781df0c7e))) (q (q (w 0x17d4337863112ae 0xa0401f80db0e82 0x20742f5819504fe 0x7cc11a87c5014e) (w 0x270c42980c108a2 0x2d405980b1003a 0x127c0de403f8e66 0x16bc42289530b72)) (q (w 0x20740ca85ea8303 0x61e05881f308a2 0x8240cb87d50a39 0x17d4318825503be) (w 0x181c05a80b30e82 0x1b6c34988850d36 0x5f44e241978d2e 0x12b417585c10a02)))) (q (q (q (w 0x202c2b384750962 0x57c0cb803d02c6 0x86c34d86550446 0xa0413f827d0f8a) (w 0xa0c4128395103a 0x2c411a801d030e 0x214c0f9803f1002 0x270c06084510e66)) (q (w 0x1b6c295403d814e 0x20a41a581390a36 0xdfc39a867f059e 0x243a080a70b2a) (w 0x2cc2fa863103be 0xa1a004c733016a 0x1c94275817d089a 0xa9c28f81310946))) (q (q (w 0x1a1432f86c10ce2 0xfac1c081cf0d1e 0x2c41ca80090616 0x3fc10e84511002) (w 0x77c12a837f0c3a 0x2d405985f50c62 0x36c0cb894905c2 0xa0c412881d007a)) (q (w 0x8d40c3827f0502 0x7cc060803f014e 0x7439987c510a6 0x1b7c33040099386) (w 0x1424183830906d2 0x18c40ef80090736 0xf406d87410bea 0x61c13f8281103a))))) (q (q (q (q (w 0x1ccc05980b5007e 0x214c11a87c5014e 0x2600e80c11386 0x17bc49f86290301) (w 0x1a3c342814b0caa 0xa0c1bf83a111aa 0xf64d880d901b6 0x224a01fc161073d)) (q (w 0x4e610f894902be 0x202c190864d0d26 0x3143e380890672 0x35c06d87250176) (w 0xe5c04b811b032a 0x7cc03a87c5014e 0x2400e88530e66 0x8d42f585b1103a))) (q (q (w 0x11e406084511386 0x88c4ab877282fb 0x1a4c32a86070642 0x1ccc0f9821b0d36) (w 0x9540a5874e8303 0x65e0f9887311aa 0x196c03c8131054d 0x77c32288d10336)) (q (w 0x95442d8149099e 0x12242fa860b0c62 0x3640cb82c9059a 0x1e61bf87330302) (w 0x18d414e87351321 0x88c4ab820b008a 0xfac34d86550c0e 0x1e406d87210436)))) (q (q (q (w 0x1f140be827f0502 0x7439981f310a6 0x17ac2d8881d0012 0x30422889c3046a) (w 0x1a4c044813882fb 0x31400187c70c9a 0x35c06d87250176 0x1f1404b811b032a)) (q (w 0x195a044c1f300ea 0x95414e86350eae 0x9ec439413986fe 0x1aa44a482e10272) (w 0xdfc03a87c50d26 0x606140827f03e6 0x834000825501f1 0x60446880030416))) (q (q (w 0x5f4044827f0502 0x74004881d0bd6 0x214c0f980c108a2 0x29c39989c3046a) (w 0x10943fb40018f8a 0x16543d288670bc2 0x434e80a68013 0x22aa00ec7f7083a)) (q (w 0x10a4213828307f2 0x24f2044c1f306fe 0x12ca060c16305ca 0x30440588c104f2) (w 0xdfc1f4848b0e82 0x2c40f987550f8a 0x9fc140874e81f3 0x8844ab89d50a4a)))))) (q (q (q (q (q (w 0x195430385af0d82 0x3e41ce868f0d0a 0x29c0f984790f8a 0x2d4059837f0002) (w 0x13fc47640f98e66 0x159c13c891b0966 0x17d4060880b1182 0x2d407c82c90eba)) (q (w 0x1d543e280b10166 0x20940f9842308f2 0x107400080a7084a 0x207207cc37f0e66) (w 0x19542d783bb077a 0xe84439868f0d0a 0x1ccc21281f306fe 0x404051867a82fb))) (q (q (w 0x30413f85f50b0e 0x16541bf8471050a 0x28e39981f3014e 0x2344105872303e1) (w 0x9f40c782210c9a 0x159c40e871f10ca 0x187c051880b1182 0xb343ae86390c66)) (q (w 0x1f1407c817d0592 0x7cc20f84230eaa 0x40538425104a 0xa2a051c733083a) (w 0x3e63aa87a510a6 0xaa43e281351039 0x3e405180db01b2 0x1094211841f104a)))) (q (q (q (w 0x29c399837f003a 0x149c3fb401d8f8a 0x25a421986e88147 0x28e3fb80a30d3a) (w 0x23a207cc001014e 0x209410d869b0caa 0x7844d941018e66 0x9e420c84b2826b)) (q (w 0x1eec38f850109ee 0x17ec060880b0ace 0xdfc05880b3016a 0x7cc2c487550f8a) (w 0xe841eb874682fb 0x5f4390820b041a 0x22144ab85fd0c6a 0x9f413f82810c0e))) (q (q (w 0x86c04b869b0d26 0xdfc08085b103e6 0x405385950e66 0x1d54130410188f2) (w 0x29c08087a510a6 0x24da080c01d0002 0x1cc4098871506da 0xb241cd80430842)) (q (w 0x1d043418283010e 0x2cc05a85fb0c56 0xca438740878e66 0x5f61bf88cd040a) (w 0xe6c39a80910745 0xa0c05a80b307d6 0x24120cbc7330e82 0xf4c374419b8832))))) (q (q (q (q (w 0xb1c16489090086 0x7c49f41b58f8a 0x6d41ce809102c2 0x5f440581970336) (w 0x21c08d872500de 0x17ec2fa866f0c56 0x7cc14180db0e82 0xdfc05880b3016a)) (q (w 0x20943aa87c5014e 0xa0c025401f8e66 0x1d4c32783a2810f 0xfac245873509e6) (w 0x2462f982830e66 0x2441cf81610085 0x18ac335881d0096 0x17ec2fa85ef0be6))) (q (q (w 0x36c06c82c9059a 0x1ccc1bf803d0506 0x7e00f88250f8a 0x1a5c22b86c7068d) (w 0xc340fe88290d4e 0x13bc44188288087 0xfc41f5848b026e 0x8740b0409186fe)) (q (w 0x133432a81fd0c76 0x1abc3478685099e 0x17d40f9837f073a 0x1d0423880910cde) (w 0x4de05980b501b6 0x864046837111ed 0x1d540cd84f70dd2 0x6f613f88d2836b)))) (q (q (q (w 0x1c94436811b099e 0xb2402183d3036a 0xdfc2388091026e 0x2c406b8001014e) (w 0x207405a80b30bf6 0x1ccc3e280db0e82 0x140414a88fe8087 0x13fc48d41378ace)) (q (w 0x106420284f70dd2 0x4dc13c81b58966 0x10c40585670393 0x43aa80a700ea) (w 0x10e058801f08f2 0x1cd403c827f02c1 0x1aa41cf84570cce 0x11c419080910c9a))) (q (q (w 0x19ac2f985f503e6 0xdfc39981b10bde 0x1ebc0ae862480f3 0xce43e34091941a) (w 0x1d40b0c0bb018a 0x159c09b8279036a 0x36440e80791016 0x1f14053839701b6)) (q (w 0x16c423c80010eaa 0x98200fc043003e 0x7c021c7a510a6 0x29c00e80f90202) (w 0x9200ec0010eaa 0x165a00fc4270506 0x172c2e6853b0a0a 0x16a42708279052a)))))))) (q (q (q (q (q (q (q (w 0x16242aa87550b4a 0xb6c4248300804b 0x101437489a500d2 0x7440080250832) (w 0x40538425104a 0x228a03cc0f9083a 0xcd413c818d09c6 0x1e4080c55511fa)) (q (w 0x29c20e8425104a 0x7440080010eaa 0x8dc4a4407981f2 0x1934349870f120e) (w 0xdfc50680b1040e 0x6d614181f30f8a 0xd94466819708ad 0x125c2ba86b10e2e))) (q (q (w 0x1f14053824d04f2 0x36c0f9801d0eaa 0x1c9403789b101b2 0x1ccc07c80790236) (w 0xdc42ba41978506 0x162c27186e9031a 0x65c2d485ab0b1a 0x15543aa80b10336)) (q (w 0x207408d872500de 0x29c000801d1002 0x68414180f900f2 0x1e400e87c5103a) (w 0x36c14181f306fe 0x3e439989b101b2 0x1c3c2c083d8832f 0xb1c07f88cd0356)))) (q (q (q (w 0xe6417f823f1016 0x5c41ae8357031a 0x26c04e824700fa 0x17d430e83710aea) (w 0x16c414c87c5016a 0x35c06d80d9036a 0x1bc1a083e91362 0x207408d8725011a)) (q (w 0xa0c03c8755003a 0x65c20c84050dd2 0x3e4399837f014e 0x115c1b4873c80df) (w 0x211435482550e62 0x1a3c3428885092e 0xfa440e806f073e 0xa0c06d80d9032e))) (q (q (w 0x1e400e87c51362 0xdfc39980f903e6 0x169427084f680df 0x962c48555004a) (w 0x25c13e88130b95 0x13dc08080d7134a 0x20942c480250832 0x1ccc03c81f300de)) (q (w 0x20040008755014e 0x1d540538043003a 0x14fc2d240018002 0x762aa84e105a6) (w 0x7a012c6870001 0x35c470401f8112 0x174c3fd801f0087 0x17743d88859004a))))) (q (q (q (q (w 0x1ccc05385950002 0x8ec4a786f4804b 0x1fec2ca88590506 0x401285dd0ba6) (w 0x233c2744025814e 0x1be11d80750d92 0x29c2e98025084a 0x31421640258002)) (q (w 0x37c07186b280f3 0x214c03c808989d2 0x86c34d865511d2 0x9405380010bbe) (w 0x411d894f0e66 0x195414b8176804b 0xe8446a868f028e 0x174c012806e80f3))) (q (q (w 0x2012c001014e 0xc3204ec0251356 0xb24335848b007e 0xf42f785f30bea) (w 0xa0c212837f0362 0xfe4d880d901b6 0x29e0558103133d 0x302012c02510d1)) (q (w 0x9c430b40ab81b6 0x3e644d839e8183 0x12ac0af82e11279 0xd8412340ff895a) (w 0x1a420b8c50306ba 0x7340e881d31226 0xd7438f417788ee 0xa220cbc5890b92)))) (q (q (q (w 0x5c40bb41a184ea 0x944c1886882e3 0x3062a680c0804b 0x5de21983df1081) (w 0x6ae012813b0f3d 0xee4251821d0b75 0x6d634986c30e1e 0xfa411686ff0e31)) (q (w 0x1be43c2826b1186 0xdfc21281b5110a 0x177c25e84bb097e 0x201c2b088190a6e) (w 0x3043f841b58ac6 0x1e7c0d58537036a 0x266c3b04025804a 0xe82060c13b0a9a))) (q (q (w 0x177c43441ab8902 0x73e25a87a2836b 0x214c3b088130111 0x1e7401281cf0f36) (w 0x9606081b50ac6 0x632044c0f102c1 0x168c08e408f811e 0xc624a848f0062)) (q (w 0x1d5415781a10565 0x31401840c184d6 0x1dda018c55505b6 0x9843bb40f18002) (w 0x58642980250eaa 0x24406b86f300b9 0x10943bb820308f2 0x17640e880b04e2)))))) (q (q (q (q (q (w 0x26920d0c0250eed 0x1d4228804d0062 0x17440084750342 0x584138880b10a6) (w 0x17840514031804a 0xc601280310fee 0x1654018886702c1 0x17611580c08063)) (q (w 0x1f1a029c0530961 0x32c05e80c182f2 0x283406b8228817b 0x1ddc1328801017a) (w 0x16541cb805d0bae 0x1e2c115880b0eaa 0x2312018c0250062 0x237a02ec4050832))) (q (q (w 0x140425640bd80ea 0xb6c0ab88608197 0x3c640880f082f3 0xd8a0d0c35905f9) (w 0x146422b84c907d2 0x1a5c2d786db0d4e 0x35c02641b58eaa 0x1c941b581b50772)) (q (w 0x75c0f681e503d2 0x20743aa837f0c96 0x1d42aa85e10fee 0x12d43bb88531002) (w 0x2440e84ed01e2 0x942ca816110ce 0x2f439440098062 0x2613880088063)))) (q (q (q (w 0x842026c4b51039 0x1a4c303870d0902 0x2dc06540bd8d36 0x1e9205bc567031a) (w 0x24c2004c0250012 0x20c37440258b6e 0x20e08c811d020e 0x211401240cb91da)) (q (w 0x8342f9863f0b5e 0x3640f9837f0362 0x9621282830dea 0x3c601c819d0921) (w 0x23120b0c2930819 0x6bc08a419d8b16 0x158415e81bf014e 0x26a0d7c54d0b12))) (q (q (w 0x137c3a741b586e2 0x9f4333820b0482 0x65c32a86070dc6 0x231434786850292) (w 0x101420c839f01f2 0x11c43b1877107d2 0x240f980ab0362 0x3bc09241bf86fe)) (q (w 0x29c47f81170a0e 0x9e419e8311052a 0x6fc2d485a50dda 0x1dec2c485610ae2) (w 0x1ca42a683b3072e 0x1db427d876f122a 0x13ec3b784b5010e 0x243b687630ee2))))) (q (q (q (q (w 0x10cc46240878eea 0x104434e85270d5a 0x21e04380ef8ed6 0x231413c8295032d) (w 0x1ca42028419035e 0x29c08b41258ac2 0x1694376833d0622 0x15342c48561024a)) (q (w 0x2654141817c824b 0xecc1cb81250ef6 0x7cc3b187710012 0x4963ba876d096a) (w 0x149c356819d0dd9 0x1d04092876b0822 0x1dbc48a81f30156 0x1d8c04380b10dee))) (q (q (w 0x7ba043c54d06fe 0x49604f809b038a 0x1c5c02586550745 0x13cc01287530902) (w 0x36c06c830706ce 0xa0c4d8803f007a 0x1dc4004837f0362 0x26543b687750ec6)) (q (w 0x12e3bd83b30ed6 0x5f606b88b50e35 0x65e14189b10236 0x1dec4ca804b0162) (w 0x17742e987750ed6 0x12e00483b3010e 0x138419982dd0a69 0x9fc491401d803a)))) (q (q (q (w 0xa94153826d0502 0x67622288c4810f 0x6be2a683730ef5 0x36c46680030e1d) (w 0x1bdc3b782831362 0x109423c854d0eea 0x23120dfc0050012 0x14ec00e896902ee)) (q (w 0x6fc3b5856f0a6e 0x6bc025854d06fe 0x10940cb8774803b 0x3bc0bbc0b10012) (w 0x272a00ec1af003a 0x1c3c46640ef82e2 0x36c07782070ede 0xa0c4d880d701b2))) (q (q (w 0xdfc1d9877503e6 0x17742d884790532 0x1dac0028009084a 0x17743b581770bba) (w 0x1d7c02581af003a 0x12cc09b8278803b 0x3be0fa86368097 0x10641bb807f067d)) (q (w 0x28a03fc4e105a6 0x2292051c7f70baa 0x1c94126836b0262 0x23b4270807f0b5a) (w 0x162420e844d09ee 0x743bb41378aaa 0x5de2a786f682e3 0x53a0c4c4b50311))))))) (q (q (q (q (q (q (w 0xe143ab41438286 0x1ce039819a829f 0x8520cbc2b90b6d 0x2ec158419b800a) (w 0x65e4388196835f 0x6fe2a685dd0ded 0x71613b80c70e31 0x743bd823310ed)) (q (w 0x35c4d7871a839f 0x1dac21289b10236 0xa0c3ba85a70bba 0x73c00e80090466) (w 0x17cc0cb8948803b 0x36c06c85af108a 0xa0c15086f50cb2 0x65e11d801c8237))) (q (q (w 0x740cb887700dd 0x1204183802480df 0x1094002803f007a 0x26c2012c9b101b6) (w 0x83201ec0090086 0x181c44282070356 0xdea01fc69b0d26 0xd3c27082f31376)) (q (w 0xb1c18083050c06 0x27425a80790fda 0x1fc43f787f500ea 0x15dc2b985dd0a72) (w 0xecc01e823b111a 0x1bc004854d06fe 0x10c1dc403d803a 0x1bc42dc8711122e)))) (q (q (q (w 0x8ec42e84d3084a 0x16540378283007a 0xf600e800906fe 0x8c42a681c51335) (w 0x1dea01ec01d007a 0x41c05340439382 0x1e6051882480df 0xa04468885b0bf9)) (q (w 0x12c0ca827f0302 0xedc173834111da 0x209440e84990eaa 0xe5c23c8089004a) (w 0x20440b88001007e 0x17bc33585fb03e6 0x6c43e280db01b2 0xdfc01e878b0012))) (q (q (w 0x4c403b832a814f 0xe7c445818f0d16 0x1cd416484cd031a 0x1d7446083350916) (w 0x29c20e8423083e 0x12242f985f50c16 0x1d543e280db01b2 0x209440e837f0362)) (q (w 0x5c4000878b004a 0x1de004803d1022 0x16bc05e86a70271 0x25c1dc827f0502) (w 0x6b2053c1f306fe 0x9e424080f907d2 0x108c20f88c1089e 0x1dc05380bd883a))))) (q (q (q (q (w 0x1f141cb80910112 0x11e41bf81f30eaa 0x94412881d0b12 0x20440b880010f16) (w 0x4e6004803d0fee 0x269405380c50179 0x1d543e2813901ae 0x162423c837f03e6)) (q (w 0x1e2c0128825103a 0x1fdc40881710002 0x2da05ec009007a 0x168420e8083066a) (w 0x22403b804b014e 0x1d543e283970122 0x27f4476881d08f2 0x9441280bd0a62))) (q (q (w 0x1fdc40881710002 0x12e01e878b0012 0x31404085010a1d 0x12c06b89a501fe) (w 0x27f4476897b0dd2 0x159c05e85310a66 0x43aa8025104a 0x1fdc0f9881102e2)) (q (w 0xf41bf878b0012 0x94026880a804b 0xf440881710002 0x57c24d8382804b) (w 0x24c449f85b905c2 0xc01f864d0e1e 0xa0c0f987c506fe 0x26c406c80db084a)))) (q (q (q (w 0xf400488110002 0x138419b848e8097 0x23b408c404d8aaa 0xf1c4d284ff018a) (w 0x99c02684f7066a 0x159c4cb806f016e 0x16242aa875508ea 0xa740a78086809b)) (q (w 0x181c0f3820b0536 0x13dc3478147066a 0xfa420c839f01f2 0xdfc0f988110f8a) (w 0x26f203bc009007a 0x1fe27b813700fe 0x204c4cb808f0f8d 0x141c2e880818a72))) (q (q (w 0xcd4229827d025a 0x16243aa8077035e 0x1aa4326865b00ea 0x2ac00186931052) (w 0x13440587c503e6 0x207403f83970766 0x20040b8804b104a 0x1e2c3fb837f004a)) (q (w 0xeea03bc03d0012 0x1dc06b82230936 0x1f14001864d0d26 0x2094026880b0156) (w 0x1fdc01288010096 0xecc0b888110002 0x1e2c00481f3072e 0xefa001c37f007a)))))) (q (q (q (q (q (w 0x3643a5803f0e86 0xed404b80d701b6 0xe5c2ca8075103a 0x20440b880010f8a) (w 0x1e2c0f9800308a2 0x24141847906fe 0x114401e8079007a 0xd5423b40258006)) (q (w 0x1640b383030732 0x1d2c3a282f102d6 0x1d44008179134a 0xb1c0288300807f) (w 0x10740878085024e 0x1c3c49f88cd02be 0x1d1403a82830c9a 0x7c37a404b8e96))) (q (q (w 0x81c025401f8506 0x155401f880b0156 0x207400f80d901ae 0xdfc0f980251002) (w 0xc228882502e2 0x20443e2878b0012 0x1144051803d0b2a 0x1dda001c03d0006)) (q (w 0x22f4060401f807a 0x962ac827701a2 0xfe22684ff050d 0xf40018879045d) (w 0x10ec4b34003803e 0xf616d8300803f 0x4c41b589990555 0x1f404681b48097)))) (q (q (q (w 0x743bb40518196 0xfe175803e803b 0x46c32d82c91251 0xa0c212837f0542) (w 0x13e4054866680b3 0x25641cc40778506 0x24c40af82e10ffa 0x1c4432a89171266)) (q (w 0x6cc27a85b90e2e 0x125a03cc4250b62 0x233403b871711ea 0x2c4216801c80ef) (w 0x18c15f40858006 0x151c377815505b6 0x159c3aa81c880c7 0xa9c12681ac810f))) (q (q (w 0x78422d86b10cbe 0x1cc392813106d6 0x1ce40e87550832 0x32c47684e706c5) (w 0x1a042e8827909fe 0x65413e807309ee 0x162440e8755003a 0x240f980870ace)) (q (w 0x1ce00180b1010a 0x23b4065825d06c5 0xaaa044c75504f2 0x1c9413e815f129a) (w 0xbac14385d10732 0x1074340808909fe 0xc00480b100e6 0x159c2c48085103a))))) (q (q (q (q (w 0x20c08280b680e7 0x167c2d089fd0232 0x13404380730a62 0x743aa80b1072e) (w 0x214001878b0766 0xb6c2a18300809b 0x4044d280e31026 0x1ce2c480750eaa)) (q (w 0x144245804b0e49 0x61c13c818d0846 0x2044058827d052a 0x1d414c87550f8a) (w 0x240428003003a 0x16d4081808080a3 0xcd40288129025a 0x200403f8073072a))) (q (q (w 0x202c05584b50e82 0xdfc1d98589009a 0x43aa87c50162 0x7400481f31022) (w 0x2074001878b0fee 0x160c0e3404d810a 0x12dc47a891d00b2 0xdfc24c80790e92)) (q (w 0x17ec141842503e6 0x1da028c9b101b6 0x1b2c028880b096a 0xa0c06d87410bf6) (w 0x13441284251362 0x243e281f3103a 0x1fdc408801d0002 0xc3c580b50166)))) (q (q (q (w 0x20dc10b404d810a 0x9dc01281690a02 0x1d5403185590286 0x18c40084b51016) (w 0xe5c026881d10f2 0x43aa80030162 0x60428811003a 0xa0c37a841d07b9)) (q (w 0x28c40e80d7104a 0x114400480b10e96 0x214001801d0002 0x21e4004c0850f16) (w 0x9dc20881e2804b 0x400e80030162 0x23a2000c0250012 0x34c08e400381ae))) (q (q (w 0x234096400980f6 0x960e1818c803b 0xa9a026c0c31319 0x14612a82110322) (w 0x16615c82bb076d 0xe341c5831b0581 0xbac17882d905a2 0x18e1818305075a)) (q (w 0x12c43e881410585 0xb417b8545071a 0x158c03183ad0756 0x20ec327828e80c7) (w 0x1ce212828311d2 0x26a03bc109002d 0x2e2016c033005a 0x1e600284890c26))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a03fc387107d 0xdbc231408183c2 0x2161ba84628107 0x672043c31b0585) (w 0xe344da4089889a 0x2464fb83ad01ea 0xeac07180df057d 0x32404bc9f70122)) (q (w 0x32420b80968137 0x32404840a38aae 0x155c394809a8123 0x1fc03c409b882e) (w 0xa8c0ef81bc814f 0x1fc3f240a9854e 0xb8c146405980b2 0x3241d5407f89de))) (q (q (w 0xddc1b888c4816f 0x30616b8304817b 0x2a2065c0d90f79 0x18aa054c63911ea) (w 0x51441a40d18cd2 0xe2c4bd40f9827e 0x17ec06586cc81ff 0x40613f81bd0c62)) (q (w 0x1dea03cc0a100f1 0x93c10441098506 0x1d24314814b0c22 0x88406d895702ca) (w 0x1954303893309be 0x14cc1e4411b83e6 0x15ec0f9850c826f 0x14dc29e824a8273)))) (q (q (q (w 0x5063708518827f 0xf220a1c3fd08cd 0x69c01c414585d2 0x43b440398922) (w 0x51621a81448297 0xf220a5c14b0ecd 0x155424a86470a8a 0x9e21a8026829f)) (q (w 0x3fa09bc52d026d 0x9441e540ff8806 0x6f4397415584b2 0x1ac06f801882bf) (w 0x3f407b89bf00e2 0x7640ed862c8033 0x59e11d869e82cb 0x10405080210e91))) (q (q (w 0x1d540b380308143 0x3600a800d0022 0x1672008c2570541 0xb1c24183ab07d2) (w 0xc620783e4802b 0x7cc05980b501b9 0x3dc3a5823c81bb 0x5ae059861882cf)) (q (w 0x119a0b8c5330449 0x3944724179865e 0x61e1f7859a8303 0x11da0cac1f31269) (w 0x65e25884ab039a 0x3416082bf11f1 0x158c0b6419d8d3e 0x6ae21a80ac834f))))) (q (q (q (q (w 0x203a056c42f0159 0x6720d6c2fb10fa 0x1eb400b81b1801e 0x17642bc41b386ea) (w 0x70e1758920836b 0x83c29185290f01 0x20c445d41c58c86 0xb5c21c41c791a2)) (q (w 0x95c39f41c98222 0x14e029816c839b 0x4720e7c38b075d 0x218208bc1170402) (w 0x100c1d641d38a9e 0xc141ba839283b3 0x1de20f1c2db0d4a 0x3ec07b80bf00be))) (q (q (w 0x1ad407181e79166 0x2fe45980cd017e 0x79c06f805f01f9 0x22cc3bc88b3017e) (w 0x2fe07083ce80bf 0x79e46482e9001d 0x65c18783530385 0xa0c18b41978956)) (q (w 0x1d445086e68387 0x31407a41eb8ebe 0xdc41ad825283df 0x17742b741f180d6) (w 0x18405d819c83eb 0x7f607d879501ee 0x80626584b50c79 0x4aa102c5510ded)))) (q (q (q (w 0x3941e14207820e 0x83e4c385d0841b 0x26d2106c5650419 0x10541d4421180d6) (w 0x33442f421585a2 0x87606687a08433 0x8562a883890429 0xde1d4803707cd)) (q (w 0x172c3da81d11235 0x20c445341d18b12 0x39407d421f905a 0x90c0cf8024844b) (w 0x1f6400087e6804b 0x8ae2f8815a8453 0x16740db83230c6d 0x64c3f082a70546))) (q (q (w 0xb9c06881ba8327 0x85c0ff819c81a3 0x566109855d02b2 0x72a0ddc1050255) (w 0x110c10642138aca 0x2162038084841b 0x2fa056c38f0159 0x279c11340bf8722)) (q (w 0x18e2a88062842f 0x592022c04501a1 0x1b40f140d182fe 0x34606881dc80db) (w 0x3720b2c563032d 0x1f0c0c940dd800a 0x71c26482dc82ff 0x20c4163839b1162)))))) (q (q (q (q (q (w 0x69408e419384ae 0x232a08ec541022e 0x65e1ce839f0f86 0x7761ff843308d1) (w 0x78e08381030361 0x89e2be83d50b35 0x7cc12d81bd1289 0x8c39385fb04ae)) (q (w 0x36c06c8885073a 0x240c49289a90d52 0x1eda011c3f306fe 0x8cc2b840d98186) (w 0xde41ef896e845b 0x103c46b422f91b6 0x8de21687788463 0x205404e84b5103d))) (q (q (w 0x15443ed854f1006 0x1ad401a816e813b 0x3b405283bf00aa 0x15442a78989006b) (w 0x29611b84990ef2 0x3b63d3885910d5 0x1d40ae87970d69 0x26242a78857121e)) (q (w 0x2963bc80a5101a 0x2743bc415d82e2 0x59204ec15d0fd2 0x25b4076882707c2) (w 0x1e342a7853108a2 0x1fa42a887db06fe 0x11b40ee823081db 0x15b42728969045e)))) (q (q (q (w 0x57404e880d01da 0x253a04ec779014a 0x2763bc809d1312 0x9a2052c4e90ef1) (w 0x1b603a806d0f2e 0x17c03680350859 0x2743bc80a5111a 0x1ac0f740359312)) (q (w 0xbec199892080bf 0x1b620589f680d7 0x40204ec1070789 0x41c10740a58cce) (w 0x1ffc3bc40ed8b1e 0x1e3a0aec8230203 0x17fa0b7c2190a92 0x5ba0b8c38d0206))) (q (q (w 0xe4441541dd8abe 0x1540ce41ef81c2 0x15607d86c90f2e 0x46608c833b0229) (w 0x83e177807110dd 0x86618783150835 0x203c0d483310455 0x752115c1d31392)) (q (w 0x16242f641d58a02 0x8c6140860e845f 0x33a0f5c1eb0f15 0x6ac00940cf82de) (w 0x163c2e540ad815a 0x76c46c416f8ace 0x1844dc41ab8c6e 0x34e069884e846f))))) (q (q (q (q (w 0x67211ec5310091 0x10cc04e423f8d12 0x29e01080a6813b 0x672120c32709b5) (w 0x91e02f80f500c2 0x1f02074c0e91099 0xa4189424b83ee 0x4443189548053)) (q (w 0x5060a082a6849f 0x1fe212ac52312a9 0x10c40b74259806a 0x27dc06c819c82df) (w 0x8f611e888c81b3 0x82a12ec5531119 0x20c4351425584aa 0x15aa130c4cb105a))) (q (q (w 0xffc00742658a8a 0x1541df4267881e 0x8ec03a83e30f32 0x19f40ae4055872e) (w 0x1543bd42698002 0x1541e087dc80ab 0xb0a02ac77b0ac6 0x16e07a89fb00b6)) (q (w 0x45e08b808d139d 0x132c41688310fa5 0x9b612b89d684d7 0x1f8426584d10355) (w 0x32a0d5c1df0b3a 0x734456894b0042 0x73612b81f3000a 0x6f406d80210bf5)))) (q (q (q (w 0x7ec104820b12ae 0x195430389330446 0x4ba0fdc1f3000a 0x37c3c9427180de) (w 0x8ec4878963033a 0x9de141813884eb 0x3720b5c16b0eb9 0x212c33e40dd8082)) (q (w 0x1c3c12b88851362 0xdfc00284a10b32 0x12041ce427987e6 0x1c0c30388990412) (w 0x95c26588b10e12 0x19542d7819a84f7 0x23a20cdc7090dfa 0x107406b85b90c9e))) (q (q (w 0xa0614183c9079e 0x1c2432a80dd11d1 0x95c14186491286 0xa1613a876a81bb) (w 0x48e14c88530246 0xa0e02a82830ec1 0x28120bcc17908d5 0x154c116428789fe)) (q (w 0x10fc0bc88c4845b 0x9f42ec816f050e 0x48c13a82830ed6 0x5e613a877482df) (w 0x1c2432a800301ed 0x4e4058857b0e16 0x9740f5876d04ae 0x6fc12c81790f32))))))) (q (q (q (q (q (q (w 0xe13a816f050a 0x153c23a811d0921 0x1efc26483e90eda 0x95c2bd89550b36) (w 0x47612c823303d6 0x24fc104826f0141 0x1954303884511d2 0x2c408e87090dfa)) (q (w 0x7ac0f982570272 0x12642bd80030466 0x6fc12c8179000a 0x9d4091816f050a) (w 0x119c133869e8007 0x10dc0f7875b004e 0x46c10587690162 0x1c2404081db0c0e))) (q (q (w 0x7cc002870b049e 0x9e265877104ae 0x82c0ed80410981 0x131449982210412) (w 0x197c32a86070542 0x1612b81f3000a 0x1c2445883e90369 0x132c013857f000a)) (q (w 0x5dc24c87710eda 0x158c2ec822d03d6 0x9640bc800300aa 0xa1413a816f037e) (w 0xe13a81230ec2 0x153c2b181cb0455 0x9d43b0400588ea 0x8e413a823c804f)))) (q (q (q (w 0x28607287ce8083 0x9d42b1813b0ef1 0x9d43b4411b804e 0x1d9c0cc8768823b) (w 0x7ac02a816505c2 0x15dc0e585310bb6 0x158c24c89a1111a 0x1e64020800304ea)) (q (w 0x9e013811b0472 0x10602485310ded 0x98208dc38b03b1 0x20c4265821f002a) (w 0x4940d180f0802b 0x11d403881cb013e 0xa6413a85630a9e 0x9d43b64071804e))) (q (q (w 0xe2038c07101e3 0x153c2b181cb027a 0x1c43b6827508ea 0x1faa01cc59504ea) (w 0x37c09740718fa2 0x16f42e1806f057e 0x74c4fa85e90b82 0x9c14c800d08a2)) (q (w 0x1bdc00189cb08ea 0x1be2b181cb0a9e 0x42c22285c3025d 0xb4c25084af00aa) (w 0x6a431f89c9108a 0x51c0ad80df0412 0x173c03782eb0582 0x7cc12b807102da))))) (q (q (q (q (w 0x158c37b81cb03d6 0x1654013800d04ea 0xc4e584750a9e 0x15416d85f080ab) (w 0xe613a80390eda 0x16f42e1804f04e1 0x1a440d380530b82 0x72c16b82f50bd2)) (q (w 0x11d44e580050dee 0x158c01c80f10a9e 0xa64001845104ea 0x9d43b48595004e) (w 0x2c44368018800b 0xfcc1bf85f704f6 0x95c3ba84cb0ece 0x154c2a881eb03e6))) (q (q (w 0x9c0018275111a 0x5f201cc11d000a 0x2d4059819b10da 0x17dc458827b0162) (w 0x9d424c83f306fe 0x95c0f9811d0006 0x14e01380050996 0x1054201803f1189)) (q (w 0x15609880970e36 0x15c45885451301 0x50432d84eb1062 0xc0f0836b054e) (w 0x15e2a8802704ae 0x242c16c81cf001d 0x22d407180df0d3e 0x15402b871b007e)))) (q (q (q (w 0x9c006800304ea 0x17a42a8823303d6 0xa640018451040a 0x1d9c0648595004e) (w 0x1413a84cb00a6 0x1dd401c823303d6 0x1d342f4400584ea 0x12417680410a8a)) (q (w 0xc22882750ac6 0x142ca80270532 0x9e1328048800b 0x74201cc0050201) (w 0xd4c0b9403f8ba6 0x151416880630026 0x2dc064811b01b2 0x154400184170826))) (q (q (w 0xe00282750ef2 0xc0a580e5004d 0x21a001c03904ea 0x4c0d84005801e) (w 0x103c27883ff001f 0x3e00b800e804f 0xfdc16485931121 0x1600980048073)) (q (w 0x4e2028419001d 0x9a020c25704ed 0x7e2ec81b5003e 0x12626188470f7d) (w 0x7aa029c21703d5 0x17740a1405591f6 0xc421e800e80af 0x1be2a681f480c7)))))) (q (q (q (q (q (w 0x15c0428083001d 0xf3202bc5dd0812 0xe3c140407181ca 0xfcc1ce40838aca) (w 0x10c3b5408586fe 0x25e00f876a810f 0x72205bc27f0461 0x8440e588210016)) (q (w 0xb5c001898f0a76 0x1d9c39480c908c2 0xdc1d6400b8766 0xde2c584010aae) (w 0x3dc05d82370339 0x36642986c9133a 0x169c0f540df8532 0xd9c211845681e3))) (q (q (w 0x42e06488ae8203 0x28200ec44d0039 0x13434f40a185d2 0x89c0bf40098012) (w 0x1dbc0018776809b 0x35606a81ea823b 0x1dba091c76104ae 0x1dd42f384ed0006)) (q (w 0x227c02941258ef6 0xc3b785b10bd2 0x1dd422880df0ec2 0x1e5434f40538ef2) (w 0x210c1c880e507a2 0x17dc0588246825f 0xe4409788a104ae 0x14c3bd80e51086)))) (q (q (q (w 0x1d9c1f980df0ec2 0x22d2029c2150ef2 0xbcc16a812f933a 0x1c6c18780030e3a) (w 0x14c06f87610262 0x7ac450895c8273 0x8c055816a8277 0x95c2fb837f03e6)) (q (w 0x1dc43b1813b0047 0x1dbc18e80df0ec2 0x1d9c3bc83f30006 0x4e402987690216) (w 0x1dc43b1802280a7 0x37c3b080030ede 0x31c0f5402387e6 0x4ee12b85f68273))) (q (q (w 0x2c4063c0c703d6 0x42c3b383f300a6 0x14e06f87610ef2 0x1d843bc83f3018d) (w 0x31e47180b101be 0x4f610680a11189 0x5061b484d11065 0x231209ec0530279)) (q (w 0x16fc43a41438892 0x1c6c09889a882b7 0x2674069806706fa 0x1da406f876101ae) (w 0xd5c1f48551083a 0x184181406786a2 0x7aa069c35106ae 0x152c25a88f103fe))))) (q (q (q (q (w 0x1d842b0815b0eea 0x1dbc238855101be 0x95c2cc415b8006 0x56c3bd817103d6) (w 0xb1c1d280d30d3e 0x2454033891f05f6 0xc3bc82c50eda 0x1da406380df0ec2)) (q (w 0xd441ab83e9027a 0x19e02983db118a 0x22844df80cf01f9 0x33e0f585510e52) (w 0x22842b4853b0ae5 0x92a069c1eb0aa2 0x18dc0a6857f08e2 0x2e40fb82090322))) (q (q (w 0x2e618686150c4e 0x1d8c05c80211255 0x95c001876f0ee2 0x82a05cc0df0ec2) (w 0x6dc05c805101de 0x197c30382a3054e 0xee41fa869b0d26 0x1dc43b189d31352)) (q (w 0x14606f876104ae 0x35c2a887290121 0xd041cb841d00a2 0x1da42a883ad06fa) (w 0xb44ce805a80a3 0xd4402881310e36 0xe2c1c688c506be 0x19c06983ab075a)))) (q (q (q (w 0x1d843bc87290aa2 0x4f4063805301be 0x22413c877a805b 0xb43b380df0ec2) (w 0x4f43b480530ef2 0x77c4048636805b 0x1af415381b90e0a 0x5431e865b0d86)) (q (w 0xd043ba84b50996 0xb1c16b88c50eda 0x1dc43b183ab0236 0x1dbc02980df0ec2) (w 0xfb41f480c70006 0xfcc3b3855107ea 0x95c06940158ef2 0x1d9c1f480df0ec2))) (q (q (w 0x563bc801507e6 0x45a028c2450131 0x24462821d0066 0x1c741d5811b0d3e) (w 0x33c38d8203035e 0x1d9c2a880150262 0x37c3b083e907e6 0x1de4063802d00a6)) (q (w 0x8740198050802b 0xeac00482030d3e 0xb438e80cf035e 0x37c3b081310e36) (w 0x26dc04c4009818e 0x1f4089819f024e 0x14605e82528067 0xcc08a81030d3e)))))))) (q (q (q (q (q (w 0x2438e831500fa 0x1c6c063802d011a 0x2606f87610262 0x58400e80511339) (w 0x95c2cc877b0012 0x23418a80150e52 0x1c6c3bc813d0ed2 0x2606f87610262)) (q (w 0x228407b86731339 0x1c6c063800903d6 0x2606f87610262 0x4c438d871d0d3d) (w 0x6bc02880df0ec2 0xc5404680090432 0x1c6c063802d08a2 0x2606f87610262))) (q (q (w 0x7609580250131 0x9e43bd856101d9 0xc394818d0486 0x1a012c0df0ec2) (w 0xa840d580ab0cce 0x148c2b080ed04fa 0x115c3f0859b132a 0x1a4c35487071052)) (q (w 0x25dc46e865b0c9a 0x27c1638365010a 0x63c0d2819f0076 0x7ac09d80b3004a) (w 0x93400e808b04c6 0x6c032807b022a 0x1dbc39487710ec6 0x1c6c06f87610006)))) (q (q (q (w 0x1da41bf810707a6 0x1c6c3b38007825e 0x37c3b088c50262 0x962a8811a803b) (w 0x1de400488c5003a 0xb409e80c700a6 0x2540034009802a 0x3b2003c0250ece)) (q (w 0x1dd42b0804b04fa 0x1c38d82790ef6 0x1d9c06f87610006 0x1e4628769004a) (w 0x8a00ec87912b9 0x740f582570282 0x1da406f87610eea 0x31c09e80150012))) (q (q (w 0x228400c401d8ef2 0x12d445881350033 0x2c3b687750996 0x1aa435588310db6) (w 0x1d84001876f08b2 0x95c00c402381be 0x132c25a814110da 0x1dbc005876d0eea)) (q (w 0x2e06f87610006 0x3f407b81dd1339 0x1dd200cc1eb1142 0x18e40e681bd04e6) (w 0x8c005841f0eba 0x37c3b087710ec6 0x1d9c00c83410ed2 0x540048053000e))))) (q (q (q (w 0x740638779005a 0x72c0f54007827a 0x2e05781ea8013 0x59a00ac2030305) (w 0x84c0f5401d8406 0x960ac81ea8047 0x159c2e8822f0b99 0xce1b781b2805b)) (q (w 0x11ec31b82c904d5 0xee2658831111e 0x12e468883104a9 0x8fa028c3750631) (w 0x5a029c0c313ee 0xb640ce8077085e 0x2b40a2852f0756 0xe2402983ad0a5a))) (q (q (w 0x3a400b405180a2 0x5e028840707f6 0xe9c17e80470051 0xebc16c823e8053) (w 0x79c21a81370052 0xe24006800f0066 0x5c028840707f6 0xa6000815c802f)) (q (w 0xce03080e701e9 0x11e1f980dd0275 0x1eaa028c0b70ea1 0xfcc09d82570326) (w 0x16e064811080a7 0x118407c82110181 0xc3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,2040039),(2,981900731069595794),(3,138555176583265),(4,16712122420),(5,14429610036),(6,163),(7,14631420108),(8,11806479192865823432752),(9,16980353230),(10,1135012671898640437),(11,15101255893),(12,117109263859764),(14,1116998270771691573),(15,17114800353),(17,16711868468),(18,8449455563653923258420),(19,15101305038),(20,8322211925),(22,631424382218050680967256342718),(23,120958896783493),(24,15101313229),(25,14429618311),(26,138555177050236),(27,626464763342024317485643481222),(28,37783433377473435775156301),(29,4649875533854591027643909413584288548213080108),(30,125907370049669),(31,631425893781221133864861925538),(32,4686036006802416902164),(33,1121530462734712958),(34,459410047710519335),(35,38388006895679352244543541),(36,38388006967746293205286972),(37,126035128867268016761905172),(38,517282369375194297971451155817807286337568),(40,32040223861371028388487172),(41,126038965866614135877804085),(42,12349145140),(43,1139547610023706837),(44,15090976935049859096580),(45,15369674962),(46,139103053660328),(47,1228933),(48,125908377297104),(49,123709958095066),(53,1026942225304125638),(54,15101239429),(55,139104933036257),(56,135254830145746),(57,4685909891719199367190),(60,378315014492176388),(63,108203030288100962368938063),(64,756683909819277361),(65,616560336185735012094776451125),(66,12544348973408069525572),(67,1121530458909163616),(71,837764099563708551),(75,140204444024928),(77,16980287656),(78,137454054760658),(80,1761487),(81,16980287650),(82,421967749342211455522532582618571519180804),(83,103366625956796001385881606),(84,435580207154399965940830382033066099327008),(94,119860794556561),(95,135254360244371),(101,1787976885251268612),(104,18611342099260499994968268333807779889),(106,14295408692),(108,1376320),(111,1581224),(117,1117010918779699332),(120,17181909044),(124,15369674915),(127,17114554581),(128,12987016787981905879119),(132,139649251549247),(133,1745101),(135,1117016417545445525),(140,112712559575188),(142,1376358),(144,124523528879920603478753297),(145,7859177758897701101629),(146,9482770506743413014639),(156,1220660),(157,4612100396326712680468),(158,1135044009724805217),(159,135802438254779),(161,1004422578101125288),(165,139102583947432),(167,76473007699328382340202660),(169,1720444885033271358),(170,21104029996757999467943174895263260718),(175,1000287590675154022842518306838),(176,140200551743650),(189,38388006967742993730805780),(192,15101255878),(194,38388006967746293205024828),(195,14020088513048997437500),(196,108505778346419773397311553),(197,29319919527907518755242016),(198,102266259734690),(202,4611978786491584479254),(203,63145226128563981892316692146670911564),(206,9798992004),(208,1076474674043977864),(214,9298258017367942021316),(221,122058542899342),(224,29319919527918515348176916),(225,38388006967746290789089328),(226,37782326446705681499455508),(227,15385147558008749203492),(234,77077544251975361669415054),(241,113263389139078),(243,981902929958592674),(248,113812608000133),(252,1860055372158091323),(253,1072088114281993257530836820006),(254,1507478),(256,13134644792563942072388),(259,122060489080974),(263,968383332164485265),(264,116009349562505),(267,4686036006804967137333),(269,1540282755446382614),(274,14429913224),(276,139104865665236),(288,4132561619850535206916),(292,13208440776058035019846),(301,15385147558008279416877),(303,106115557081250),(308,1531277205459083284),(310,1387177409069359124),(313,4612194975767178092576),(314,2039977),(316,4686035998007800537153),(324,106115691282594),(341,11806425167262682431505),(346,1878069770868924493),(347,139102516822221),(353,950348591616016516),(367,13208377720715449483311),(390,15053020595190753755202),(406,13758939272),(410,140202632241302),(472,1130537661654278292),(533,107598567378292548068548676),(542,15101296847),(560,15369674899),(585,129757741613220),(592,14093884498192760496193),(596,123709823836368),(611,1148555905367113890),(635,140204377366732),(648,140754200477925),(649,120960574455877),(656,309514329740872988338164072470),(712,314474553079800153585719427120),(727,3383639),(742,1153061708313116862),(743,131401304367238),(768,15385147558008749203476),(769,1121526064957112516),(770,11806479192865823432736),(771,3547445),(784,3350817),(792,1783483730447679532),(795,262470492037476332793191841836),(796,14942340130748496445506),(800,14093884496544566927454),(810,3547447),(815,3547457),(817,15385147574503235821645),(826,14610298737421724516418),(828,1896082519909613618),(836,15101255815),(838,37783101318059662709923844),(844,3449189),(847,92368775725188),(848,1153027619828400290),(864,3383655),(868,1507461),(884,136354073264332),(886,77380587633871626778149068),(912,3468402264857574031380),(917,13577312602188096593959),(922,123314603042287727034376258),(930,16644219014),(946,125909182636167),(964,12987016787981905797152),(970,12349259909),(985,14429511775),(991,14020097521898996146236),(997,135254360342663),(1022,3763487110841554223108),(1035,465527215438950560121555613528082893783062),(1046,3416421),(1048,3416445),(1049,37782916796576829731733536),(1052,14093884496544566927422),(1054,1148557009912430812),(1062,123709488226454),(1065,1515584),(1066,130305886814344),(1073,3121473),(1074,77380661402821424854696098),(1085,1153061706366836926),(1090,3416405),(1092,13960265873),(1098,1720444885033402462),(1100,3449173),(1104,1515572),(1112,14020088505352482988085),(1114,10067542161),(1115,114362498449541),(1116,16980549716),(1119,968383332164452484),(1122,119860593524904),(1123,14295416968),(1126,14093884491596093440062),(1128,3416373),(1134,3514709),(1139,1396185707835703318),(1140,1396185707835727894),(1141,9408947493957323702462),(1152,3121463),(1153,12987070831177568526368),(1158,135254360342735),(1160,1026937276561686660),(1163,3449175),(1166,4686022485557972975654),(1171,37783433305411993916112928),(1173,169328817643556),(1180,3514711),(1185,1711437685778513980),(1188,1540282755446382662),(1195,11363649248705133297709),(1210,126035128835760413234176053),(1211,15385147558010427047996),(1214,76170776127303093832450181),(1221,12349243537),(1225,92368775749764),(1234,16644235396),(1247,12349243527),(1248,140204444647649),(1251,11275509894),(1259,169328817643540),(1276,123709958094993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570471 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc04198834f0009 0x151416b855b091e 0x118407c82110716 0x23aa002c05b00c2) (w 0x110c0a1405b8a72 0x3c01b83c880c3 0xadc48687cb00c2 0x1ddc2b283890e52)) (q (w 0x4f400b876a801f 0x62007c777001e 0xc3b7821701aa 0x1dd43bb80df0ec2) (w 0x1ddc2a88042802f 0x15c01a4017802e 0x1a00bc777002e 0x1ddc00b876b0136))) (q (q (w 0x662b0803e802f 0x245c4eb80a70411 0x1c5c38881630c0e 0x4242bd8153123a) (w 0x3c3b483970ef6 0xc3b78017083a 0x1ddc06f876104ae 0x25c0f9809b0ef2)) (q (w 0x1ddc04d800701e2 0x8040918512801f 0x20b43ba845f0092 0x37c09288950e1e) (w 0x1dac00785d90ef6 0x1de400b841d000e 0x1ddc001876f0136 0x3c002876c801f)))) (q (q (q (w 0x4e44c58080801f 0x5e10b81c31142 0x228409c89bf0049 0x5c012c24d04ae) (w 0x222200bc0df0ec2 0x35c1078083017a 0x195415588e90e36 0x42446687170cbe)) (q (w 0x1594037876b0046 0x1da406f87610eee 0x13b400b80290ef2 0x16c400787670e52) (w 0x138446240178eea 0x52c41e84470882 0x1ddc2a780070032 0x5c3bd800f0e52))) (q (q (w 0x15842ec85108047 0x8c3b58777006b 0x5e08e80170ef6 0x5c20e854500e1) (w 0x1c2011c7770aca 0x1ddc2b28017083a 0x6b4015814e806f 0xf616d854f007a)) (q (w 0x12540f3802b10a9 0xb0c16d8603007a 0xdc1c8838f0f66 0x1ca43bb854f0046) (w 0x1daa011c017083a 0x52c3bb8007006a 0x1dd2015c00f0046 0x1d9c0148009042e))))) (q (q (q (q (w 0x37c3b080030ede 0xac3bd800f0eee 0x18a004c0230ed2 0x2429b853b013a) (w 0x1ddc003876b083a 0x5c011800f0296 0x5e13c80288013 0x4e400580330d3d)) (q (w 0x1de2005c0e500be 0x284005804700ba 0x1d9c00b87690012 0x95c026400b801e) (w 0x15842884023868a 0x1dec3bb80070ba6 0x250a005c0d90016 0x19043878831004a))) (q (q (w 0x37c3b0800907d2 0x21c2bd80030ede 0xa400587770a9e 0x65a012c00f0ece) (w 0xdfc44288310cc6 0x42441c402b8052 0xfa423c802b0e1e 0x270406f87610012)) (q (w 0xc3b780290af6 0x21c0128429084e 0x3c3b387770a9e 0x963ba800b0ed6) (w 0x2420783ff1189 0x22da015c00b0ed6 0x2134070869f05b6 0xffc01581e706de)))) (q (q (q (w 0x943b48765081e 0x1ca4004800b0ed6 0x79c1b7806a8013 0x1ca420783ff118a) (w 0x12a2005c009001e 0x39407a818105f2 0x2e344800b138e 0x3c05f89931221)) (q (w 0x112c00c40258012 0x66003854d0e52 0x482012c5650049 0x92438d80810d82) (w 0x1dac39482e1041e 0x243b684b50016 0x39402f802509da 0x37c3b080030ede))) (q (q (w 0x1ddc00c877b0eea 0x1dda00cc00b0ed6 0x2840098007800e 0x2e00c800b0ed6) (w 0x243b684b50239 0x94401d40138eea 0x1fc38781db03be 0x13b444a85910092)) (q (w 0x6601484cb0312 0x42416f81550309 0x15ec0c480190072 0x1dd4009801f0ef6) (w 0x37c3b7876108e2 0x1d8c3b887770006 0xdfc01480090eda 0x3c3b3800b0ed2)))))) (q (q (q (q (q (w 0x24003876a8013 0x1e007800b0296 0x8d4003400983ca 0x3e0a880068017) (w 0x1a009c57d030d 0x214014401982d2 0x9613a8006803f 0x1a015c02100f1)) (q (w 0x240c014403382ea 0xe001802c806b 0x57a016c2570095 0x8ec003403783e6) (w 0xee0f480068073 0x1a01ec1ed000d 0x1a4003403f80ea 0x1e0ab80068087))) (q (q (w 0xe14a85010005 0x3d2023c3f31161 0xb6c4be4049807e 0x32c01b4007800e) (w 0x15f426886750c72 0xde12b859b0b3a 0x672019c1d70065 0x4b40818105011e)) (q (w 0x524243404b8252 0xfc112404d89b2 0x86010805080af 0x10aa028c0e30b9d) (w 0x10c003405d8592 0xfc4508054800f 0x15601e82ac8087 0x11a030c3f50f11)))) (q (q (q (w 0xab2031c25b0482 0xe402b400b8016 0x196006818c8073 0x1a82033c00d0511) (w 0x342634069801a 0x1be006825e80d7 0x28a038c00d10c9 0x340b04075801a)) (q (w 0x1e600688be80ef 0x15a006c00d0095 0x19c157404b90a6 0x1e419680ea80af) (w 0x39400e805f0176 0x760258299007e 0x434006803b0015 0x1a401d8056801b))) (q (q (w 0x71c01082a28097 0x1ac4354865f0c02 0x8612b827308ba 0xec200ec0390039) (w 0x63c03840398a5e 0x107421180030c6e 0xab2001c56708a2 0x3344d2405780de)) (q (w 0x214c02fc0fb01fa 0x744118229007e 0x12c004806e80cf 0x640ea404b80d2) (w 0xec03240198012 0x47c082801900ae 0x1e5400640198522 0x3601f80f30252))))) (q (q (q (q (w 0xb7c02e804d0c6d 0x1b0425a847103f2 0x173c02d84aa809b 0xd944198133012a) (w 0x6431082ff0256 0xb24405830d0ace 0xe74170804d058e 0x16bc44c86990776)) (q (w 0x132c2ce86fd0e06 0x38c06280071002 0x107c211800d134a 0xdfc40887c5083a) (w 0x179414883f30fce 0x1f642ca84510096 0x214c40e803f00be 0x6600e87a500ce))) (q (q (w 0x4c2ce81010d19 0x16bc41889770d4e 0x1c8410d80b50d26 0xfcc00e87e70032) (w 0x207401f805f0fb2 0x1f6200cc06710a6 0x1f9c014805780be 0x13da02dc03f003a)) (q (w 0xa44006849305a6 0x167426484cb1002 0x209446e81470e0e 0x2c40bd8269038a) (w 0x17c3ec83f301e6 0xfc06b801d0fce 0x1e94429881d00b6 0x1440dd400d8032)))) (q (q (q (w 0x19409f83350ba2 0xf4004803b00d6 0xa441268853055a 0x109441280198f4a) (w 0x3400e87e7083a 0x1794429804a807b 0x19c2ca87a508a2 0x41405881188097)) (q (w 0xfcc032836b0382 0x2401d872506fe 0x2c02a805709ee 0x934429803f0032) (w 0xf400e87e7103a 0x12c148800d00ce 0xe437640098f4a 0x1420b80c90216))) (q (q (w 0x2414c84510bd6 0xa441188b90452 0xaa002c01d0fce 0x1cc136820901b6) (w 0x128438b80170c0e 0x240f9800504ae 0x1600e87e7104a 0x682005c0610151)) (q (w 0xb6413e85cd10f6 0x1ba406b89a5032a 0x12441185ed09ee 0x32403a810b01fe) (w 0x1414c8451007e 0xb640f8400d8012 0x3fc02486e9134a 0x4c439280c90216))))))) (q (q (q (q (q (w 0x360028009001a 0x95c1538863006d 0x14c32d80a8802f 0x107c400802106d2) (w 0x9cc211801703b6 0xa41f9813b016a 0x743f3800d0fb2 0x6600487c51022)) (q (w 0x25d432d86a90015 0x108c00b81db0032 0x2d440887c5083e 0xa41f982730276) (w 0x743f3800d0fb2 0x32c318400b8012 0x62c290857f03b6 0x1f140058273124e))) (q (q (w 0x4ec05a82571022 0x1f9c01483f30012 0x2e00687d9003a 0x1c0c18f8899003d) (w 0x117413f802301a2 0x196c3548605054e 0x107c014825707e6 0x25d403140178846)) (q (w 0x2d412b883112ee 0xd200cc3f30276 0x2c00c86a9002e 0x240f988110f8a) (w 0x1f9c00687d90052 0x269445a400b803a 0x1cac0014017800e 0x11fc240880b03f2)))) (q (q (q (w 0x24ac1ce804d0592 0x181c0fd88990d32 0x11c38486fd0e06 0x1f144ba84cb0db2) (w 0x95c1bf80051022 0x20743ec802907e6 0x2414c84510bda 0x108c20f800d0452)) (q (w 0x2c22a801d0fce 0xc00b88008007 0xa41f9813b0162 0x4c439287e70fb2) (w 0x3411480090016 0x2c400b4003803a 0x1f6401483f30276 0x2c09887250fce))) (q (q (w 0x7400682290012 0x12742be8678800b 0x1640fd87fd0e6a 0x115c384870301b6) (w 0x11c10d89490202 0x25d426586930d52 0x2cc12b837f03e6 0xa41f9813b016a)) (q (w 0x2c00288008017 0x20443e2881d0006 0x743f3800d0fb2 0x1b244d240038012) (w 0x231a002c85303fa 0x7840084009934a 0x1f6403680088017 0x1a004c0030fee))))) (q (q (q (q (w 0x3c0194007818a 0x9f403b804f0022 0x10fc0878129024e 0x234432d8041104a) (w 0x124058874504da 0x1fdc40e8007134a 0x2401480010006 0x743f38005007e)) (q (w 0x9f40058724800f 0x43c1f4812913f2 0x196c384843f1162 0x1040168607104a) (w 0x1fdc02480b104da 0x2404473400b8006 0xfbc40b400d8f7e 0xb409d869307ee))) (q (q (w 0x205a007c02906fe 0x20c415a89390026 0xa41bf864d0ca6 0xbc00a80928023) (w 0x27e437481e3040e 0xc3fb8031087a 0xeec05280448027 0x1bf430385af12ae)) (q (w 0x9c45883410e12 0x88413e801307d2 0x3c05980110446 0x41bf88110f8a) (w 0x10fc4d2801b01c6 0x2c06b800d104a 0x1c40082990996 0xfc004802904ae)))) (q (w 0x1440e801d0fce 0x9400187f703e6 0x86 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h108 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4145 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1282 u91 91),Z2361,Z3331⟩,⟨(R u78 Z291 78),(R u27 Z1558 27),Z2557,Z3689⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2850,Z3875⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u57 Z3117 57),Z4041⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4164 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2385,Z3475⟩,⟨(R u1 Z408 1),(R (R Z1628 u28 28) u64 64),(R Z2615 u59 59),Z3746⟩,⟨(R u79 Z762 79),(R u37 Z1907 37),(R u57 Z2924 57),Z3908⟩,⟨(R u85 Z1105 85),(R (R Z2141 u44 44) u58 58),Z3197,Z4074⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1456 21),Z2420,Z3564⟩,⟨(R u78 Z491 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u121 Z2940 121),Z3999⟩,⟨(R u85 Z1156 85),Z2207,Z3245,(R Z4095 u120 120)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1530,Z2475,Z3620⟩,⟨(R u76 Z542 76),Z1765,Z2796,Z3832⟩,⟨(R u27 Z954 27),(R u101 Z2000 101),(R u121 Z3026 121),(R Z4019 u20 20)⟩,⟨Z1202,(R u101 Z2313 101),Z3306,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1310 u28 28) u58 58),Z2367,Z3341⟩,⟨(R u79 Z331 79),(R u79 Z1582 79),(R Z2565 u58 58),Z3710⟩,⟨(R u78 Z651 78),(R u37 Z1875 37),(R Z2856 u120 120),Z3879⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),(R u121 Z3132 121),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),Z1431,Z2399,Z3500⟩,⟨(R u65 Z443 65),Z1641,Z2639,Z3759⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1913 37),(R u57 Z2928 57),(R Z3982 u20 20)⟩,⟨(R u85 Z1109 85),(R Z2164 u108 108),Z3207,Z4078⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),(R u79 Z2426 79),Z3570⟩,⟨(R u78 (R u76 Z498 76) 78),Z1729,Z2753,Z3791⟩,⟨Z901,(R u37 Z1969 37),(R u121 Z2944 121),Z4003⟩,⟨(R u85 Z1166 85),(R Z2217 u108 108),Z3259,Z4099⟩⟩,⟨⟨(R u76 Z181 76),(R u78 Z1538 78),(R Z2485 u80 80),Z3639⟩,⟨(R u79 Z551 79),(R u100 Z1796 100),(R Z2803 u120 120),Z3839⟩,⟨Z969,Z2025,(R u121 Z3037 121),(R Z4024 u20 20)⟩,⟨Z1219,Z2329,(R Z3314 u120 120),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4156 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1314 u28 28) u58 58),(R u78 Z2371 78),Z3410⟩,⟨(R u79 Z344 79),(R u79 Z1589 79),(R Z2589 u116 116),Z3716⟩,⟨(R u78 Z705 78),(R u101 Z1891 101),Z2869,Z3883⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z3144 121),Z4065⟩⟩,⟨⟨(R u65 Z67 65),Z1435,Z2411,Z3521⟩,⟨Z459,(R Z1657 u80 80),(R Z2644 u116 116),Z3764⟩,⟨Z797,(R u101 Z1934 101),(R u121 Z2932 121),Z3988⟩,⟨Z1128,(R Z2169 u108 108),Z3211,Z4085⟩⟩,⟨⟨(R u65 Z127 65),Z1504,Z2435,Z3577⟩,⟨(R u78 Z502 78),(R u100 Z1749 100),Z2767,Z3820⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z2975 121),(R Z4010 u120 120)⟩,⟨(R u85 Z1170 85),(R Z2221 u108 108),Z3263,Z4114⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u78 Z1542 78),(R u57 Z2490 57),Z3661⟩,⟨(R u76 Z605 76),(R u100 Z1801 100),Z2813,Z3861⟩,⟨Z1020,(R u100 Z2044 100),(R Z3101 u108 108),(R Z4028 u20 20)⟩,⟨Z1235,Z2340,Z3318,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1338,(R u78 Z2375 78),Z3427⟩,⟨(R Z400 u80 80),Z1606,Z2594,Z3722⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1901 101),(R Z2883 u64 64),Z3899⟩,⟨(R u21 Z1085 21),Z2122,(R (R Z3180 u58 58) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1439 76),(R u79 Z2415 79),Z3531⟩,⟨(R (R Z481 u12 12) u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),(R u121 Z2936 121),Z3992⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4089⟩⟩,⟨⟨Z139,Z1515,(R (R Z2458 u44 44) u64 64),Z3614⟩,⟨(R u27 Z528 27),(R u100 Z1753 100),Z2771,Z3827⟩,⟨Z929,(R u101 Z1996 101),(R u121 Z2979 121),Z4014⟩,⟨Z1190,Z2299,Z3296,(R Z4121 u60 60)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u78 Z1546 78),Z2541,Z3668⟩,⟨(R (R u76 Z615 76) u108 108),(R u100 Z1851 100),Z2824,Z3871⟩,⟨(R Z1040 u116 116),(R u100 Z2055 100),Z3105,(R Z4032 u20 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2353 u14 14),Z3323,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4146,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1288,(R u78 Z2362 78),Z3333⟩,⟨(R u78 Z293 78),(R u27 Z1560 27),Z2560,Z3696⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2851,Z3876⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u57 Z3118 57),Z4043⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4165 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2387,Z3488⟩,⟨Z429,(R (R Z1629 u28 28) u64 64),(R Z2616 u59 59),Z3752⟩,⟨(R u79 Z763 79),(R u37 Z1908 37),(R u57 Z2925 57),Z3913⟩,⟨(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3198,(R Z4075 u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),(R u79 Z2421 79),Z3566⟩,⟨(R u78 Z492 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),(R u121 Z2941 121),Z4000⟩,⟨(R u85 Z1157 85),Z2209,Z3246,(R Z4096 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),(R u78 Z1532 78),(R Z2482 u108 108),Z3632⟩,⟨(R u79 (R u76 Z543 76) 79),Z1782,Z2797,Z3833⟩,⟨(R u27 Z956 27),Z2009,(R u121 Z3027 121),(R Z4020 u20 20)⟩,⟨(R Z1205 u20 20),(R u101 Z2316 101),Z3309,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4151 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2368 78),Z3372⟩,⟨(R u79 Z334 79),Z1583,(R Z2566 u58 58),Z3712⟩,⟨(R u79 Z657 79),(R u37 Z1879 37),Z2862,Z3880⟩,⟨(R u85 Z1073 85),(R u121 Z2096 121),(R u121 Z3137 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1432 76),(R Z2406 u15 15),Z3505⟩,⟨(R u65 Z449 65),Z1647,(R Z2641 u116 116),Z3761⟩,⟨(R (R u79 Z774 79) u80 80),Z1931,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩,⟨(R u85 Z1110 85),(R Z2165 u108 108),Z3208,Z4081⟩⟩,⟨⟨(R u65 Z118 65),Z1496,(R u79 Z2427 79),Z3572⟩,⟨(R u76 Z499 76),Z1730,Z2764,Z3800⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z2945 121),Z4006⟩,⟨(R u85 Z1167 85),(R Z2218 u108 108),Z3260,Z4100⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1539,(R (R Z2486 u80 80) u108 108),Z3644⟩,⟨(R u79 Z556 79),(R u100 Z1797 100),Z2806,Z3840⟩,⟨Z972,Z2031,(R u121 Z3039 121),(R Z4025 u20 20)⟩,⟨Z1220,Z2330,(R Z3315 u120 120),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4157 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1335,Z2372,Z3412⟩,⟨(R Z349 u69 69),(R u79 Z1595 79),(R Z2590 u116 116),Z3718⟩,⟨(R u78 Z707 78),(R u101 Z1894 101),Z2875,Z3884⟩,⟨(R u21 Z1078 21),(R u121 Z2109 121),Z3155,Z4066⟩⟩,⟨⟨(R u65 Z68 65),(R u76 Z1436 76),(R u79 Z2412 79),Z3522⟩,⟨Z469,(R Z1658 u80 80),(R Z2645 u116 116),Z3773⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R u101 Z1936 101),(R u121 Z2933 121),Z3989⟩,⟨Z1129,Z2170,(R (R Z3232 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z128 65),Z1507,Z2439,Z3578⟩,⟨(R u78 Z503 78),(R u100 Z1750 100),Z2768,Z3823⟩,⟨Z923,(R u101 Z1987 101),(R u121 Z2976 121),(R Z4011 u60 60)⟩,⟨(R u85 Z1171 85),Z2276,Z3291,Z4116⟩⟩,⟨⟨(R u100 Z186 100),(R u78 Z1543 78),Z2511,Z3663⟩,⟨(R (R u76 Z612 76) u80 80),Z1817,Z2814,Z3866⟩,⟨Z1021,Z2046,(R (R Z3102 u108 108) u116 116),(R Z4029 u20 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2341,Z3319,Z4136⟩⟩⟩,⟨⟨⟨⟨Z35,Z4161,Z35,Z35⟩,Z1340,Z2376,Z3441⟩,⟨(R Z401 u80 80),Z1608,Z2604,Z3724⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),(R Z3900 u20 20)⟩,⟨Z1102,Z2135,(R (R Z3181 u58 58) u64 64),Z4071⟩⟩,⟨⟨Z87,(R u76 Z1440 76),Z2416,Z3545⟩,⟨(R u78 (R u76 Z486 76) 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),(R u121 Z2937 121),Z3995⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),(R Z3237 u59 59),Z4091⟩⟩,⟨⟨(R u76 Z172 76),Z1518,(R (R Z2460 u44 44) u64 64),Z3615⟩,⟨(R u27 Z532 27),(R u100 Z1754 100),Z2776,Z3829⟩,⟨Z930,(R u101 Z1997 101),(R u121 Z2980 121),Z4015⟩,⟨Z1191,(R u101 Z2304 101),Z3297,Z4122⟩⟩,⟨⟨(R u78 Z284 78),Z1548,Z2547,Z3670⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2829,Z3872⟩,⟨(R Z1041 u116 116),(R Z2061 u120 120),(R u57 Z3106 57),(R Z4033 u20 20)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2356,Z3325,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4147,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1294,(R u78 Z2365 78),Z3337⟩,⟨(R Z296 u69 69),(R u27 Z1566 27),(R Z2562 u58 58),Z3707⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2852,Z3877⟩,⟨(R u85 Z1064 85),(R u57 Z2076 57),(R u57 Z3124 57),Z4044⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2388,Z3491⟩,⟨(R u65 Z434 65),(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59),Z3756⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1910 37),(R u57 Z2926 57),(R Z3915 u60 60)⟩,⟨(R u85 Z1107 85),Z2148,Z3205,(R Z4076 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R u79 Z2424 79),Z3568⟩,⟨(R u78 (R u76 Z496 76) 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3787⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),(R u121 Z2942 121),Z4001⟩,⟨(R u85 Z1158 85),Z2211,Z3247,(R Z4097 u60 60)⟩⟩,⟨⟨(R u76 Z178 76),Z1533,(R (R Z2483 u80 80) u108 108),Z3635⟩,⟨(R u79 (R u76 Z545 76) 79),Z1785,Z2798,Z3835⟩,⟨(R Z959 u20 20),Z2011,(R u121 Z3028 121),(R Z4021 u20 20)⟩,⟨Z1213,(R u101 Z2317 101),(R Z3311 u120 120),(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1312 u28 28) u58 58),Z2369,Z3393⟩,⟨(R u79 Z335 79),(R u79 Z1587 79),(R Z2567 u58 58),Z3713⟩,⟨(R u78 Z703 78),(R u37 (R Z1888 u5 5) 37),Z2863,Z3881⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),(R u121 Z3138 121),Z4048⟩⟩,⟨⟨(R u65 Z65 65),Z1433,(R Z2408 u15 15),Z3517⟩,⟨(R u65 Z450 65),(R Z1653 u80 80),(R Z2642 u116 116),Z3762⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1932 101),(R u121 Z2930 121),Z3984⟩,⟨(R u85 Z1111 85),(R Z2166 u108 108),Z3209,Z4083⟩⟩,⟨⟨(R u65 Z125 65),Z1500,(R u79 Z2428 79),Z3574⟩,⟨(R u76 Z500 76),Z1732,Z2765,Z3816⟩,⟨(R Z906 u20 20),Z1983,(R u121 Z2973 121),Z4008⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),Z3261,Z4101⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1540 78),(R (R Z2487 u80 80) u108 108),Z3649⟩,⟨(R u76 Z593 76),(R u100 Z1799 100),Z2811,Z3841⟩,⟨(R Z983 u91 91),(R Z2034 u36 36),Z3091,(R Z4026 u20 20)⟩,⟨Z1225,Z2332,(R Z3316 u120 120),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1336,(R u78 Z2373 78),Z3420⟩,⟨Z353,(R u79 Z1599 79),(R Z2591 u116 116),Z3719⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1895 101),(R Z2880 u64 64),Z3885⟩,⟨(R u21 Z1080 21),Z2112,Z3158,Z4068⟩⟩,⟨⟨(R u65 Z69 65),(R u76 Z1437 76),Z2413,Z3524⟩,⟨Z479,Z1659,Z2648,Z3774⟩,⟨Z830,(R u101 Z1937 101),(R u121 Z2934 121),Z3990⟩,⟨(R u21 Z1130 21),Z2188,(R (R Z3233 u59 59) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z129 65),Z1511,Z2444,Z3579⟩,⟨(R u78 Z504 78),(R u100 Z1751 100),Z2769,Z3825⟩,⟨Z924,(R u101 Z1988 101),(R u121 Z2977 121),(R Z4012 u60 60)⟩,⟨Z1180,(R u37 Z2278 37),Z3293,Z4119⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1544,(R u121 Z2516 121),Z3665⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u100 Z1845 100),Z2815,Z3868⟩,⟨(R Z1038 u116 116),(R u100 Z2048 100),(R (R Z3103 u108 108) u116 116),(R (R Z4030 u20 20) u120 120)⟩,⟨(R u57 Z1242 57),Z2343,Z3321,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4162 u60 60) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1358 27),Z2382,Z3445⟩,⟨(R Z404 u80 80),Z1609,Z2610,Z3733⟩,⟨(R (R u78 Z723 78) u80 80),Z1905,(R Z2885 u64 64),Z3904⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4072⟩⟩,⟨⟨Z88,(R Z1442 u91 91),(R u79 Z2417 79),Z3547⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),(R u121 Z2938 121),Z3997⟩,⟨(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3239,Z4092⟩⟩,⟨⟨(R u100 Z174 100),Z1527,(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨(R (R Z534 u12 12) u15 15),Z1757,Z2777,Z3830⟩,⟨Z934,(R u101 Z1998 101),(R u121 Z2981 121),Z4016⟩,⟨Z1196,(R u101 Z2310 101),Z3302,Z4123⟩⟩,⟨⟨(R u78 Z287 78),Z1553,Z2548,Z3675⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R u100 Z1866 100) u108 108),Z2832,Z3873⟩,⟨(R u21 Z1044 21),Z2064,(R u57 Z3111 57),Z4036⟩,⟨(R u121 Z1268 121),Z2358,Z3327,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1305,Z2366,Z3339⟩,⟨Z300,(R u27 Z1571 27),(R Z2563 u58 58),Z3708⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1873 37),(R Z2855 u120 120),Z3878⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),Z3129,Z4045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u27 Z1367 27) u59 59),Z2394,Z3496⟩,⟨(R u65 Z437 65),(R (R Z1632 u28 28) u64 64),Z2636,Z3758⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1911 37),(R u57 Z2927 57),(R Z3981 u20 20)⟩,⟨(R u85 Z1108 85),Z2161,Z3206,Z4077⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1487 85),Z2425,Z3569⟩,⟨(R u78 (R u76 Z497 76) 78),Z1712,(R u101 (R u85 Z2746 85) 101),Z3789⟩,⟨Z883,(R u37 Z1961 37),(R u121 Z2943 121),Z4002⟩,⟨(R u85 Z1159 85),Z2214,Z3258,(R Z4098 u60 60)⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1536 78),(R (R Z2484 u80 80) u108 108),Z3637⟩,⟨(R u76 Z547 76),(R Z1788 u36 36),(R Z2802 u120 120),Z3837⟩,⟨Z968,Z2019,(R u121 Z3036 121),(R Z4023 u20 20)⟩,⟨Z1214,Z2325,(R Z3312 u120 120),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4155 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1313 u58 58),(R u78 Z2370 78),Z3403⟩,⟨(R u79 Z343 79),Z1588,(R Z2588 u116 116),Z3715⟩,⟨(R u78 Z704 78),(R u101 Z1889 101),Z2865,Z3882⟩,⟨Z1076,(R u121 Z2102 121),(R u121 Z3143 121),Z4049⟩⟩,⟨⟨(R u65 Z66 65),(R u76 Z1434 76),Z2409,Z3519⟩,⟨Z455,(R Z1655 u80 80),(R Z2643 u116 116),Z3763⟩,⟨(R u79 Z776 79),(R u101 Z1933 101),(R u121 Z2931 121),Z3987⟩,⟨(R u85 Z1112 85),(R Z2167 u108 108),Z3210,Z4084⟩⟩,⟨⟨(R u65 Z126 65),Z1501,Z2429,Z3575⟩,⟨(R u76 Z501 76),(R Z1735 u36 36),Z2766,Z3817⟩,⟨Z920,(R u101 Z1985 101),(R u121 Z2974 121),(R Z4009 u120 120)⟩,⟨(R u85 Z1169 85),(R Z2220 u108 108),Z3262,Z4102⟩⟩,⟨⟨(R u76 Z184 76),Z1541,Z2488,Z3651⟩,⟨(R u76 Z594 76),(R u100 Z1800 100),Z2812,Z3854⟩,⟨(R Z988 u91 91),(R u100 Z2042 100),(R (R Z3099 u108 108) u116 116),(R Z4027 u20 20)⟩,⟨(R Z1230 u120 120),Z2335,Z3317,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1337,(R u78 Z2374 78),Z3425⟩,⟨Z376,(R Z1601 u91 91),(R Z2593 u116 116),Z3721⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1896 101),(R Z2881 u64 64),Z3886⟩,⟨(R u21 Z1083 21),Z2117,(R (R Z3179 u58 58) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z70 65),Z1438,Z2414,Z3525⟩,⟨(R (R Z480 u12 12) u14 14),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2671 u20 20) u36 36) u60 60),Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),(R u121 Z2935 121),Z3991⟩,⟨(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z130 65),Z1513,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z512,(R u100 Z1752 100),Z2770,Z3826⟩,⟨Z925,(R u101 Z1995 101),(R u121 Z2978 121),Z4013⟩,⟨Z1182,(R u37 Z2284 37),Z3294,(R Z4120 u120 120)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),(R u78 Z1545 78),Z2537,Z3666⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R u100 Z1848 100),Z2823,Z3870⟩,⟨(R Z1039 u116 116),(R u100 Z2050 100),(R (R Z3104 u108 108) u116 116),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u57 Z1245 57),Z2346,Z3322,(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4163 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2383,Z3446⟩,⟨(R Z405 u80 80),Z1614,Z2613,Z3735⟩,⟨(R u79 Z761 79),(R u37 Z1906 37),(R u57 Z2923 57),Z3905⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),Z3196,Z4073⟩⟩,⟨⟨(R u1 Z100 1),Z1447,(R u79 Z2418 79),Z3563⟩,⟨(R u76 Z489 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨(R u85 (R u65 Z862 65) 85),Z1957,(R u121 Z2939 121),Z3998⟩,⟨(R u21 Z1144 21),(R Z2196 u59 59),Z3240,Z4094⟩⟩,⟨⟨(R u76 Z175 76),(R u78 Z1529 78),Z2464,Z3619⟩,⟨(R u79 (R u76 Z539 76) 79),Z1763,Z2778,Z3831⟩,⟨Z936,(R u101 Z1999 101),(R u121 Z2982 121),(R Z4017 u20 20)⟩,⟨Z1197,(R u101 Z2311 101),Z3303,Z4125⟩⟩,⟨⟨(R u78 Z288 78),(R u27 Z1554 27),Z2551,Z3684⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u100 Z1867 100) u116 116),Z2849,Z3874⟩,⟨(R u21 Z1052 21),(R u57 Z2067 57),(R u57 Z3112 57),Z4037⟩,⟨(R u121 Z1271 121),(R u78 Z2359 78),Z3328,(R Z4144 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
