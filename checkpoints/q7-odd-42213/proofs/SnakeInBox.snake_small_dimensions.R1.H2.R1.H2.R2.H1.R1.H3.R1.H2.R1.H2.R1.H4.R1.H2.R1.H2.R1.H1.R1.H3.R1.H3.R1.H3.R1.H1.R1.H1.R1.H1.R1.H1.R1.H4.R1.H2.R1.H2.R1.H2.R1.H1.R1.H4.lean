import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 6308945990) (lf 17114816699)) (node (lf 11611021453) (lf 16980091067) (lf 16980353229) (lf 3293473)) (node (lf 262152) (lf 56630687948871) (lf 129757741859012) (lf 3342701)) (node (lf 96218610196615) (lf 6375989319) (lf 69826438291535) (lf 12080513076))) (node (node (lf 2483101701) (lf 3557187603) (lf 16711885015) (lf 1153060609606910140)) (node (lf 44533509529617) (lf 1432213954964701230) (lf 123710025162959) (lf 3326251)) (node (lf 14832607387) (lf 14564253833) (lf 495453140528185382) (lf 117657408552976)) (node (lf 876591) (lf 1712209) (lf 62129722499121) (lf 1925315))) (node (node (lf 7231862348606289805445) (lf 101716973625493) (lf 16846151899) (lf 9445881521099733975230)) (node (lf 10134659219) (lf 104466222612656) (lf 53332690051105) (lf 3227973)) (node (lf 122058542629006) (lf 1679555) (lf 909419) (lf 15033720928)) (node (lf 4094009381) (lf 5839167571) (lf 2023603) (lf 136353669906516))) (node (node (lf 13356032135) (lf 4228358203) (lf 12839492374438441812044) (lf 3195139)) (node (lf 10182981059645083369476) (lf 55531042086981) (lf 1859683) (lf 3277139)) (node (lf 10773348923200854310916) (lf 3984911095072614285324) (lf 68726792233005) (lf 15436415078)) (node (lf 7449485359) (lf 50583239802900) (lf 140754200477912) (lf 15033303136)))) (node (node (node (node (lf 1106053) (lf 16644923512) (lf 1106053) (lf 1106053)) (lf 1369121227842879504) (lf 135804250415255) (lf 68727732019293)) (node (lf 918828891648401540) (lf 1548469) (lf 69825498701915) (lf 3326245)) (node (lf 155037179789339) (lf 12027664488512300269574) (lf 129757741613220) (lf 3285391)) (node (lf 783718705347707014) (lf 4058707078566841466894) (lf 110621361574202983892762670) (lf 14227767363))) (node (node (lf 4630683653) (lf 12148170899) (lf 16711950553) (lf 2089087)) (node (lf 97316511015053) (lf 17114325167) (lf 15101321423) (lf 3326257)) (node (lf 120956615032972) (lf 118761216065732) (lf 1108016365720846502) (lf 9664552976)) (node (lf 1417379) (lf 62128917192781) (lf 508967238012370992) (lf 16644595832))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 1810525) (lf 141304359002361)) (node (lf 10403111059) (lf 140750240546992) (lf 53332622934048) (lf 3227975)) (node (lf 303139) (lf 1794255) (lf 1958123) (lf 1925283)) (node (lf 12685025453) (lf 5839151123) (lf 1859795) (lf 125358687682646))) (node (node (lf 1140924421) (lf 8254906427) (lf 139103053766869) (lf 3293443)) (node (lf 12147925125) (lf 11953940561512599404548) (lf 1876069) (lf 3277149)) (node (lf 125906229469349) (lf 14027432077) (lf 139104127590573) (lf 16644374648)) (node (lf 4228243471) (lf 121510599237781) (lf 140754200232120) (lf 126459138850916)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 13892722831) (lf 2072765) (lf 69825364451415) (lf 3260711)) (node (lf 12550627475) (lf 13893165191) (lf 61029942616103) (lf 3219847)) (node (lf 792726454291169416) (lf 14027448463) (lf 1144045712696983758) (lf 15033172035))) (node (node (lf 11074084997) (lf 29140480991253) (lf 8255152219) (lf 69826438225983)) (node (lf 97316510998665) (lf 12819341489) (lf 17114587355) (lf 3326269)) (node (lf 10403111055) (lf 118761216065672) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 1532079) (lf 12396716465226540220432) (lf 1007667) (lf 17047249022))) (node (node (lf 10134560903) (lf 507954) (lf 53332555767885) (lf 17249067233)) (node (lf 1220629) (lf 581699) (lf 141302345490641) (lf 3195211)) (node (lf 1351843) (lf 1053962173398220994) (lf 68727060930661) (lf 17046986878)) (node (lf 15906218149) (lf 14295916691) (lf 17114800375) (lf 14362214486))) (node (node (lf 11342520455) (lf 1548349) (lf 139103322218709) (lf 3227913)) (node (lf 954862087049461892) (lf 15369674949) (lf 59930430971973) (lf 3277151)) (node (lf 6641602578041397330052) (lf 15906611405) (lf 1067481769849749676) (lf 13087703092)) (node (lf 12819243183) (lf 972894631594852500) (lf 8389615675) (lf 136354743648356)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 797232803100295312) (lf 14564384981) (lf 68726725247036)) (node (lf 1187857) (lf 16980091053) (lf 12913288357382577635406) (lf 3195179)) (node (lf 12684845205) (lf 127007486173319) (lf 61029808136231) (lf 98965710602256)) (node (lf 385069) (lf 16040845519) (lf 62129856946281) (lf 15435874371))) (node (node (lf 13221601413) (lf 29140413874196) (lf 14967087323) (lf 69826371108926)) (node (lf 936845489248256136) (lf 12685090993) (lf 17114587343) (lf 3309887)) (node (lf 14966841487) (lf 745551) (lf 66528037642341) (lf 1335363)) (node (lf 1417261) (lf 14027432081) (lf 67076786634802) (lf 126458065109076))) (node (node (lf 11208351879) (lf 16711622837) (lf 12839366271999406669900) (lf 17249018081)) (node (lf 3556941829) (lf 1630403) (lf 1153045214564942040) (lf 3342667)) (node (lf 1351717) (lf 7315529805) (lf 68727060930605) (lf 14228455508)) (node (lf 1433647) (lf 1744981) (lf 17114783959) (lf 125359358771296))) (node (node (lf 11342585993) (lf 1423205656064114732) (lf 16980386013) (lf 3277077)) (node (lf 2214764553) (lf 117111747289221) (lf 486445941139456036) (lf 3228003)) (node (lf 3154436103) (lf 1695823) (lf 62129856897103) (lf 125356405981236)) (node (lf 16040452263) (lf 52232641470535) (lf 17114833147) (lf 15772467302))))) (node (node (node (node (node (lf 155653) (lf 917611) (lf 155653) (lf 155653)) (lf 1450033) (lf 122610110882003) (lf 16846119099)) (node (lf 13758505101) (lf 139100906021045) (lf 9298167940976811344076) (lf 3178789)) (node (lf 2147647496) (lf 47834057990151) (lf 129757741858980) (lf 3211631)) (node (lf 127005338443943) (lf 7449731143) (lf 69826438291503) (lf 136351522422836))) (node (node (lf 4630585349) (lf 483379) (lf 15101272277) (lf 1153060609606779068)) (node (lf 2951623176328392572936) (lf 1564859) (lf 140202833862871) (lf 3178801)) (node (lf 12684796045) (lf 14027366537) (lf 127008828350631) (lf 123154966773776)) (node (lf 876603) (lf 62128917192783) (lf 508967238281003088) (lf 917571))) (node (node (lf 1105927) (lf 846777897163571364) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 10403094675) (lf 1153025970829459632) (lf 53332689952801) (lf 3342661)) (node (lf 122058542596238) (lf 1794253) (lf 876643) (lf 15302156388)) (node (lf 7315234853) (lf 6107603027) (lf 2056419) (lf 138552693194836))) (node (node (lf 7305658333200028598407) (lf 4094124083) (lf 123709890978005) (lf 3227907)) (node (lf 12147925139) (lf 46734412128261) (lf 6913040483) (lf 3293523)) (node (lf 99517413531813) (lf 14027432133) (lf 110016824881924623630434348) (lf 1376363)) (node (lf 4228243495) (lf 46734747664404) (lf 140754200477880) (lf 136354475212896)))) (node (node (node (node (lf 1204357) (lf 16912449643) (lf 1204357) (lf 1204357)) (lf 1369155862660497452) (lf 9076798002144061571270) (lf 68727732019261)) (node (lf 9731956871) (lf 16980091061) (lf 53332690001999) (lf 3162407)) (node (lf 1269907) (lf 12027736546106338197510) (lf 1892455) (lf 3342703)) (node (lf 97318121824421) (lf 14027448519) (lf 140203773452495) (lf 14228676692))) (node (node (lf 4630814725) (lf 12550824083) (lf 1794139) (lf 69827243663455)) (node (lf 114908697059469) (lf 2089151) (lf 17114603743) (lf 3178813)) (node (lf 120958896783508) (lf 972891882010476680) (lf 1071983720075411622) (lf 15771762704)) (node (lf 1532077) (lf 53331750395921) (lf 508966138500743216) (lf 16912449603))) (node (node (lf 2617368583) (lf 846777897163456660) (lf 53332555817045) (lf 141304359002337)) (node (lf 12013723795) (lf 140750106329264) (lf 53332622835744) (lf 3293511)) (node (lf 319523) (lf 1925327) (lf 1925347) (lf 1335408)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 1859763) (lf 126458199326806))) (node (node (lf 1188959098322862084) (lf 4501284810151336230938) (lf 14832853205) (lf 3326211)) (node (lf 14295408773) (lf 14295867589) (lf 59930162520133) (lf 3293533)) (node (lf 125905424130181) (lf 14832738501) (lf 130307497500845) (lf 16912810108)) (node (lf 7449600047) (lf 121510330671253) (lf 2056315) (lf 15301697636)))) (node (node (node (node (lf 1335431) (lf 16643981424) (lf 1335431) (lf 1335431)) (lf 97318390276241) (lf 9076798002144061472918) (lf 68727664902204)) (node (lf 11745222791) (lf 12685058221) (lf 69825364418639) (lf 3309863)) (node (lf 14698111123) (lf 15503909063) (lf 57731273252903) (lf 3342715)) (node (lf 828755251310133384) (lf 14966972615) (lf 1144045712696983726) (lf 15033983072))) (node (node (lf 13221568645) (lf 33538661720085) (lf 6376087635) (lf 69827176546398)) (node (lf 792713258540826760) (lf 12819308721) (lf 140202699579599) (lf 3211583)) (node (lf 14966546583) (lf 118761216049288) (lf 62129454243941) (lf 139647641436176)) (node (lf 1925295) (lf 15101206735) (lf 811091) (lf 117661971955796))) (node (node (lf 11208302727) (lf 409638) (lf 68725987057749) (lf 141304224751841)) (node (lf 3556941843) (lf 680003) (lf 123709890961617) (lf 3244363)) (node (lf 1368227) (lf 1679437) (lf 62129722662989) (lf 12080971828)) (node (lf 15906349229) (lf 14698602707) (lf 16712130791) (lf 136353804124246))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 15101305045) (lf 3326217)) (node (lf 14429642899) (lf 14295801989) (lf 57731139018789) (lf 3318163)) (node (lf 8412490009117514285188) (lf 14832738445) (lf 1135037413930401964) (lf 116560312827956)) (node (lf 16040468655) (lf 990909030104334484) (lf 8523833435) (lf 138553766936676)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 136903762043093) (lf 141304224653501)) (node (lf 26940249612301) (lf 1564735) (lf 123710025195735) (lf 3244331)) (node (lf 14832328853) (lf 127008023044231) (lf 495453140528414790) (lf 9664225296)) (node (lf 483373) (lf 14966972559) (lf 62129856946257) (lf 15436636262))) (node (node (lf 11074183301) (lf 32988905898004) (lf 14832853203) (lf 141304358985951)) (node (lf 936845489248239752) (lf 17248526521) (lf 9371954918371161194702) (lf 3326271)) (node (lf 104463940632718) (lf 876623) (lf 1621361843598311524) (lf 1597603)) (node (lf 3288703013) (lf 15101206673) (lf 2056439) (lf 14227955796))) (node (node (lf 13355835527) (lf 136901614280873) (lf 12839492374438441861204) (lf 1157564759124410592)) (node (lf 5704425477) (lf 1728707) (lf 1153045214564942032) (lf 3293521)) (node (lf 55528894341157) (lf 6241755205) (lf 62129722466349) (lf 14362673238)) (node (lf 3288719399) (lf 51132995625029) (lf 16577781975) (lf 126458870415456))) (node (node (lf 1155085) (lf 1423205656064065580) (lf 139103053717709) (lf 3293467)) (node (lf 2147647496) (lf 125908377182341) (lf 468429893160960036) (lf 3228009)) (node (lf 6912598055) (lf 5436465223) (lf 62129856897071) (lf 126455917625396)) (node (lf 12819226767) (lf 51682885648454) (lf 16980599003) (lf 15435956326))))) (node (node (node (node (node (lf 155655) (lf 1925232) (lf 155655) (lf 155655)) (lf 62125695688721) (lf 122610110881991) (lf 9372081034554964132026)) (node (lf 13758472325) (lf 16980091067) (lf 1826911) (lf 3227941)) (node (lf 155035032051730) (lf 56630687883271) (lf 125909249589412) (lf 3244399)) (node (lf 127004935774343) (lf 7449862223) (lf 69826438094895) (lf 138550545711156))) (node (node (lf 2483134469) (lf 417811) (lf 136904298930389) (lf 1139548160517701820)) (node (lf 2951695233922430500872) (lf 17114325179) (lf 15101321431) (lf 3211569)) (node (lf 14832607373) (lf 14564237449) (lf 131407143297191) (lf 125353990062096)) (node (lf 10994736881380318609442) (lf 53331750412305) (lf 508967238281003056) (lf 1597552))) (node (node (lf 1006706695) (lf 846777897163571348) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 12013707411) (lf 140750240579768) (lf 53332555735073) (lf 3162439)) (node (lf 6509830161) (lf 1925325) (lf 1007723) (lf 15436374118)) (node (lf 7315365933) (lf 5704933395) (lf 2056403) (lf 139652204838996))) (node (node (lf 1122313) (lf 8254890043) (lf 139103322218715) (lf 3252619)) (node (lf 14295408787) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 125905692598437) (lf 14832771277) (lf 110016824868412175078228012) (lf 1925288)) (node (lf 3154436111) (lf 50583239688212) (lf 1153058410315055288) (lf 138553498501216)))) (node (node (node (node (lf 1335429) (lf 16913358972) (lf 1335429) (lf 1335429)) (lf 11879702697) (lf 8191327264458147414166) (lf 68727731888189)) (node (lf 113809185431687) (lf 1548461) (lf 69825498701911) (lf 3211559)) (node (lf 1532059) (lf 14430101703) (lf 57731273482279) (lf 3252619)) (node (lf 101716705222821) (lf 14966989007) (lf 140203773452463) (lf 14362001475))) (node (node (lf 9463472261) (lf 837768498751226002) (lf 6376104027) (lf 69827243663423)) (node (lf 114908697059465) (lf 17114325179) (lf 140202699612375) (lf 3277117)) (node (lf 120958896783500) (lf 114362498449544) (lf 1108012517094375590) (lf 9664593936)) (node (lf 1925293) (lf 62127843418129) (lf 1007715) (lf 16913031292))) (node (node (lf 4765048839) (lf 4228276263) (lf 68725987057755) (lf 17249067261)) (node (lf 12013756563) (lf 1597507) (lf 53332488618016) (lf 3342663)) (node (lf 417827) (lf 1794243) (lf 2056427) (lf 16644333688)) (node (lf 12684992677) (lf 14430150867) (lf 1728691) (lf 14362173526))) (node (node (lf 92918464454791) (lf 12819341499) (lf 16980353243) (lf 3350935)) (node (lf 14295670933) (lf 15369609413) (lf 59930162520101) (lf 3342685)) (node (lf 125906229502117) (lf 15906480325) (lf 139104127393965) (lf 17047027838)) (node (lf 4058562945784431820814) (lf 990910679573217476) (lf 8523849851) (lf 15772450916)))) (node (node (node (node (lf 1597575) (lf 16912449648) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 13892706439) (lf 139100905971885) (lf 12913153249393756520526) (lf 3326247)) (node (lf 12550627475) (lf 14430036103) (lf 61029808365607) (lf 10939924496)) (node (lf 828759099802173576) (lf 16040714439) (lf 1076488969238724782) (lf 15301640259))) (node (node (lf 10000375941) (lf 32988906012708) (lf 8255168603) (lf 69827176546366)) (node (lf 936828446616682632) (lf 17248542905) (lf 14967038159) (lf 3244351)) (node (lf 14966546575) (lf 647245) (lf 66527500755045) (lf 1376419)) (node (lf 1925307) (lf 14027448465) (lf 811059) (lf 123159530176596))) (node (node (lf 13355786375) (lf 507942) (lf 68725987057741) (lf 17249050873)) (node (lf 5704425491) (lf 811075) (lf 9445746397716005191888) (lf 3260747)) (node (lf 1466531) (lf 5436448837) (lf 62129722662957) (lf 1376323)) (node (lf 15906218125) (lf 14430134419) (lf 16712130775) (lf 138552827412566))) (node (node (lf 9731907717) (lf 68723570810925) (lf 139103322218701) (lf 3178765)) (node (lf 14429642887) (lf 15369543813) (lf 59930162274341) (lf 3342687)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 1957999) (lf 117659824472116)) (node (lf 12819226791) (lf 990910679573102740) (lf 8523833403) (lf 139653278580836)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 434227) (lf 15101272279) (lf 139104127525053)) (node (lf 26940249612297) (lf 8523341883) (lf 140202833862875) (lf 3260715)) (node (lf 12684845197) (lf 14027382981) (lf 495453140528414758) (lf 13087408144)) (node (lf 876589) (lf 16040714383) (lf 62129856946225) (lf 1925187))) (node (node (lf 13221666949) (lf 101716973740181) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 5570207763) (lf 17248526513) (lf 1843297) (lf 3350935)) (node (lf 122056126677134) (lf 12175328519692063703106) (lf 1925227) (lf 14228414548)) (node (lf 4094042157) (lf 1008921229322190992) (lf 2023651) (lf 15772319828))) (node (node (lf 11208417415) (lf 16711622825) (lf 12839492374438441861196) (lf 3162371)) (node (lf 5704687637) (lf 1859779) (lf 1153045214564909264) (lf 3162451)) (node (lf 55528894275589) (lf 7315497029) (lf 68726792429645) (lf 15033761888)) (node (lf 4228259887) (lf 51132995510293) (lf 2039929) (lf 15033262176))) (node (node (lf 1207006484530044932) (lf 12685107381) (lf 14832804045) (lf 3326235)) (node (lf 262164) (lf 8412670172895966150788) (lf 486445941139210276) (lf 3178861)) (node (lf 6912532487) (lf 6376005711) (lf 69826572574799) (lf 12080472116)) (node (lf 16040583343) (lf 6308946002) (lf 16980598971) (lf 136354877866086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 119311441649815) (lf 2072701)) (node (lf 13758734477) (lf 12685058221) (lf 53332690034775) (lf 3309861)) (node (lf 155037179535378) (lf 12027736550504854511682) (lf 1062975421309026468) (lf 3260783)) (node (lf 127005338427527) (lf 6375989263) (lf 110620845065368920025317422) (lf 139650057355316))) (node (node (lf 2483200005) (lf 12550840499) (lf 16711885013) (lf 1153060608667254972)) (node (lf 2951695242168969052172) (lf 1564847) (lf 140202833862863) (lf 3309873)) (node (lf 103364428988556) (lf 14564335753) (lf 1108016365720846534) (lf 126453501706256)) (node (lf 1433773) (lf 62127843434513) (lf 508967238280806448) (lf 16643981379))) (node (node (lf 2617319431) (lf 828761849185206420) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 14161191059) (lf 140750240579760) (lf 53332622934096) (lf 3211591)) (node (lf 158336117121040) (lf 1695939) (lf 1941739) (lf 1335403)) (node (lf 11879686309) (lf 6107619411) (lf 2056371) (lf 123159664394326))) (node (node (lf 1140924423) (lf 4228341787) (lf 15101305051) (lf 3260675)) (node (lf 117110136283283) (lf 11953868503918561476612) (lf 15504023779) (lf 3244381)) (node (lf 99517145063557) (lf 15906513101) (lf 139104127590605) (lf 1376368)) (node (lf 7449468967) (lf 117112149942421) (lf 136905708208312) (lf 139653010145376)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 11879702673) (lf 9076798002144061571222) (lf 68726792364093)) (node (lf 11745239183) (lf 16980091053) (lf 69825498701903) (lf 3227943)) (node (lf 1794203) (lf 15503843527) (lf 61029942616135) (lf 3187075)) (node (lf 828759099802173604) (lf 16040730831) (lf 131407143362735) (lf 14362894422))) (node (node (lf 10000343173) (lf 1482805) (lf 6241869907) (lf 69827243532351)) (node (lf 114910844559503) (lf 17114325167) (lf 14967070935) (lf 3309885)) (node (lf 120958896734348) (lf 118760544960648) (lf 1108016365720617126) (lf 136349106503696)) (node (lf 1433763) (lf 62128917192721) (lf 1007699) (lf 17046683715))) (node (node (lf 315272865576452103) (lf 4161159206) (lf 68725718605909) (lf 17249067257)) (node (lf 7748434236364146507923) (lf 565315) (lf 141302345490649) (lf 3162443)) (node (lf 811043) (lf 1925339) (lf 1941613) (lf 16912769148)) (node (lf 11611185293) (lf 14698586323) (lf 1126035161941164210) (lf 15772336214))) (node (node (lf 9731907719) (lf 9224227824150620029082) (lf 123709890928845) (lf 3178761)) (node (lf 117110136283269) (lf 13758931077) (lf 55531981545509) (lf 3211615)) (node (lf 125906229436549) (lf 13758931085) (lf 1135037413930598572) (lf 12080144436)) (node (lf 11879702695) (lf 990910679573217428) (lf 8389615707) (lf 15301738596)))) (node (node (node (node (lf 1335443) (lf 17046683760) (lf 1335443) (lf 1335443)) (lf 11879653521) (lf 123709622509781) (lf 563017030879117372)) (node (lf 927837190414786694) (lf 16980091061) (lf 12913288357932669026382) (lf 3162411)) (node (lf 14698111123) (lf 15503777927) (lf 56631493189671) (lf 11275468816)) (node (lf 828759099802157192) (lf 13893165199) (lf 1144045712696787118) (lf 15302418532))) (node (node (lf 11074117765) (lf 32988906012692) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 936845489248256140) (lf 17248542897) (lf 17114587351) (lf 3277119)) (node (lf 12819030159) (lf 745549) (lf 66528037642343) (lf 12080930868)) (node (lf 1053944579064430754) (lf 15101206733) (lf 679987) (lf 125358553464916))) (node (node (lf 10134610055) (lf 12416622761) (lf 68725718556749) (lf 17249050849)) (node (lf 46732801122323) (lf 1614019) (lf 1013431976714764496) (lf 3293515)) (node (lf 1859747) (lf 6241787981) (lf 68727060930637) (lf 1597608)) (node (lf 8707709976289488437388) (lf 14698569875) (lf 17114783975) (lf 139652339056726))) (node (node (lf 11342520453) (lf 1423171021246464044) (lf 15101305037) (lf 3293453)) (node (lf 117657878806662) (lf 125908377247941) (lf 486445941139456068) (lf 3162467)) (node (lf 1368103) (lf 8707854109071898083468) (lf 69826572574823) (lf 123157382692916)) (node (lf 11745419407) (lf 1761367) (lf 114248139091603012690067514) (lf 15435915366)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 136904298930391) (lf 1153060609606910172)) (node (lf 44532435656713) (lf 8523341871) (lf 15101321435) (lf 3309867)) (node (lf 14832328845) (lf 14564253893) (lf 468430992672604198) (lf 116557896908816)) (node (lf 483375) (lf 8781650092566125265038) (lf 62129722695761) (lf 1597547))) (node (node (lf 13221798021) (lf 99517816152213) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 369322658980069395) (lf 17248493745) (lf 53332690051153) (lf 3178821)) (node (lf 122058542629014) (lf 1695949) (lf 893035) (lf 14362632278)) (node (lf 7315267629) (lf 1728595) (lf 2023635) (lf 14227996756))) (node (node (lf 13355901063) (lf 136351858458792) (lf 12839492372788973043788) (lf 3187075)) (node (lf 46732801122309) (lf 1613893) (lf 1153045214430691536) (lf 3227987)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 68726792429613) (lf 15302197348)) (node (lf 3288719375) (lf 50583239802948) (lf 141303956299993) (lf 15772418144))) (node (node (lf 9731940485) (lf 1548475) (lf 16980353237) (lf 3178785)) (node (lf 163848) (lf 1630279) (lf 130307497435301) (lf 3309933)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 69826572574767) (lf 15772057652)) (node (lf 16040452239) (lf 5839142982) (lf 17114816731) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18922fbc5450bed 0x37407e481f88fe 0x3a40b3824a9043 0x20962f686369047) (w 0xf7a413c3c107f9 0x6da414c6110b5e 0x18da152c2a50552 0xdbc04442a98b5e)) (q (w 0x20ae06e823686df 0x12cc205482d843a 0x1a0c0b0482f8bb2 0x20c6003865d0cbe) (w 0x14a2419c1ff012d 0x18d241ac5c10b96 0x171431e48378aee 0x127c1a848398b7e))) (q (q (w 0x16dc1fe483b8952 0xf4072801a907b 0xfba41fc3ed07de 0x87412848418b8a) (w 0x21161e083e09087 0x103620685bf0825 0xfc2423c4a1061a 0x212e077884985e6)) (q (w 0x179a348c7090d21 0x19643f2484d84b6 0xa9c0db484f8caa 0x138c28d48518546) (w 0x1e0c213877290a7 0x17e4326862290ab 0x193c32a881c90af 0x216e12e85e890b3)))) (q (q (q (w 0x188a42ec7110da1 0xa2c42b485f8bf2 0x12ac32884d890c3 0x219629b85a890c7) (w 0x206a433c2ab0c81 0x21a642c88190c9a 0x1042435c3130a59 0x17b4319486d8626)) (q (w 0x21c62d7863290df 0xf8a439c2eb07d9 0x17e431048758782 0x12dc18a841290ef) (w 0x1fb40db44138bb2 0x21e60a8816302d2 0x6da43dc3150819 0x87411c487d8422))) (q (q (w 0x7a40f2824e90ff 0x220617583f483cb 0x220e224854f0c49 0x22162e885d50fad) (w 0x2192443c1690485 0x1bcc36b48898aee 0x222e0d2833d0d3e 0x39c446c2290489)) (q (w 0x224618a801a911f 0x188a449c6550bd1 0x19b435048958516 0xa9416146a1834a) (w 0x6da44bc28b02c6 0x15dc31c48998bfa 0x227623f83ee9137 0x227e235847d06a1))))) (q (q (q (q (w 0x228619783630661 0x6a451c1c7036d 0x10423d4c74d0f52 0x3941fa48a5862a) (w 0x168a453c2eb08fa 0x22a62a885770a66 0xbc412485cd07e5 0x19242f148ab82d2)) (q (w 0x96c2f146498ba2 0x224616c8890915b 0x22be0a881530325 0x111a458c5f30c6d) (w 0x16dc1f148b38bf6 0x1a7e34f81a4916b 0x65245bc5d10bc9 0x11e444a48b9830a))) (q (q (w 0xf5c08984469177 0x20fe44f883e8227 0xfd244fc43d0b9d 0x6c23e82eb01d6) (w 0x20fc1e783d106a2 0x22f623e8880907f 0x6c4220863b0c09 0x7bc16041b18366)) (q (w 0x193c3e2444183ea 0x18ee1b685728c0b 0x4ec1c984430975 0xbc428244bb8286) (w 0x180e30185ce917f 0x20fa460c5b7046d 0x54c16c830f084e 0x17e431e48c380c2)))) (q (q (q (w 0x231e3868662918b 0x15ca464c0070d36 0x232e280850503a2 0xa0e1418295036d) (w 0xcf400388c70da5 0x233610e8234918f 0x13e2467c70d0da5 0x12341fd48d18b5a)) (q (w 0x43c236844691a7 0x235e2b3850091ab 0x173a46cc5670a05 0x93a46dc22b0bfa) (w 0x87412748dd8b6a 0xa1414c81b691bf 0xa66336866a850b 0x65c28281cb0c75))) (q (q (w 0x18ee12d81690a06 0x19ae1ef85b309ed 0x2232336c0c901ed 0x17b4308488d81c6) (w 0x238e12e85e291c3 0x7bc16348e58ba6 0x23a606e83e091cf 0xf04475c25d0eb5)) (q (w 0xb1a476c45311d2 0xf041fd48ef84e2 0x101447682590eea 0xbfc24285e10bc6) (w 0x9740c448ed8ba6 0x19140fa85e311e3 0x1840a985d311da 0x10142f048ed8a4a)))))) (q (q (q (q (q (w 0x7d447844058c8a 0x1840a985e3080a 0x23c621385e0880b 0x952202c4050f66) (w 0x121420048f382ee 0x23cc14d864511eb 0x174c292840505fe 0x18040db440591da)) (q (w 0x23de21387b291db 0xbfc47cc48d0801 0x109c3ac48fb8eda 0x23fe2ac861291fb) (w 0x24062e988fd0bc1 0xa34428490384ba 0xb12482c2cb0592 0x8440db885104fe))) (q (q (w 0xebc2654907920a 0x174c48185e29213 0x18442a887809207 0x140c2a786109217) (w 0x243e2db8252921b 0x198e3328663000d 0x153c2a885010f91 0x8e42db83e08ccb)) (q (w 0x239e0fa88e69223 0x37442283130eb5 0x244e48188e508a6 0x234a48ac2710c29) (w 0xbfc18987750782 0x199633287d0922f 0x244c2f18259122d 0xffa489c5d31206)))) (q (q (q (w 0xc4c3eb89178782 0x101448182ff1226 0x240e1ae8610880b 0x4b2489c183036d) (w 0x37443f4919821a 0x232646481a49237 0x69248ec25d0ea5 0x16bc308469b8d36)) (q (w 0x16c4308491f87c2 0x248e2d684f69243 0x6da369c6d30679 0x922149c29304fa) (w 0x43c22349258b8e 0x24a62ff84b1124f 0x236a495c56b0a05 0x37411c48db87aa))) (q (q (w 0x238e32a88e2925b 0x6dc497c10d04dd 0x24ce2b485029263 0x1a49ac5b10c6d) (w 0x4fa32ec65f0cba 0x9743b5465f8216 0x24e613882c0926f 0x174c2f188f910b1)) (q (w 0xc4c3ea82ff126e 0x23b62a688ec926f 0x184249dc2ff122d 0x9742f3831f0cca) (w 0x193c3eb85ed0eb6 0x24ec22985230ba6 0xc7e49b8313080a 0x17e431f45238caa))))) (q (q (q (q (w 0x62414888e68ccb 0xc7c291815311c6 0x94a18fc0610ba6 0x23ec3ad4523843a) (w 0x1d6433285e10836 0x174c471818903ea 0xc7c292806102a6 0x238e18987b283eb)) (q (w 0x239e068844907dd 0x7d247dc4270bcd 0x96c47d41f58caa 0x243c1ff49378ba6) (w 0x24ee17d8504921f 0x40a49ec8f90c09 0xbfc49e493f81b2 0x7d418f87c3080a))) (q (q (w 0x20fa0fac31f11c6 0x1840a982d911ee 0x42c09544058f9e 0x23e41878404907f) (w 0xbfc18981f5063e 0x101646181f4863f 0x1012461c081016d 0xc7e18f864f1022)) (q (w 0x1db2202c2fb07e9 0x50a471c75b091a 0x191a336c1410cda 0xc7c47848f7855a) (w 0x4aa0fac1f50ba6 0x30c09e431f821e 0x250606883e0927b 0x184a4a1c5510c21)))) (q (q (q (w 0x173a4a2c55904ea 0x217437741b18362 0x126624c885d867a 0x25a47bc60111ed) (w 0x10a43ae41f783ee 0x252612e85e1128f 0x140a4a5c4a509ad 0x253e282894d86da)) (q (w 0x13e24a8c0310665 0x106c2f349538b6a 0x255e2d9851a92ab 0x83c149495987fe) (w 0x90a4adc2c9058a 0x72c31085c7038e 0x25762bb8632838f 0x257e2e984e70a59))) (q (q (w 0x102a4b0c58d036d 0x10424b1c3d30936 0x2034149496587aa 0xa340db49678516) (w 0x12ac320496984fe 0x25b60ac824a92d7 0x222a4b7c3950b2d 0x147a4b8c5810b06)) (q (w 0x16b428d451f8b66 0x25d61db84de92e7 0x1dfc41d497788ea 0x129426e483b8ee2) (w 0x25ee23b84de92f3 0x179a4bec5510c25 0x7bc164497f8ba6 0x7be143829310a2))))))) (q (q (q (q (q (q (w 0xb14165821510a1 0x83c04782009303 0xa4c0f788510403 0x9120f7c981050e) (w 0x3444c1c6230b8e 0x26161ef83e30892 0x261e0bb82ff0a59 0xffa4c4c5ed0c29)) (q (w 0x434095451f8a3e 0x1efc2bb87b89317 0x22ee32b88ba931b 0x14b2451c1f11145) (w 0x89c451498f80aa 0x228e16582450496 0x140c4c8c5cb0485 0x26562ed85309327))) (q (q (w 0x103214cc299000d 0x176c29649978946 0x266e14d82c49333 0x14724cec08b0171) (w 0xc5c198499f89c6 0x268e2bb85a49343 0x191a4b6c27112d9 0x17ac31249a58aea)) (q (w 0x2441cf49a78a9e 0x26a642882c8873f 0x17a24d5c47107dd 0xbfc19549ad8852) (w 0xcf446786c0935f 0x15442ab88cf85d2 0x6dc15686409363 0x151c31049b391da)))) (q (q (q (w 0xb1412288a30b8e 0x16ec32248a38516 0x73c0b946438c86 0xe744194037806e) (w 0xdbe01c836e839f 0xda0fbc05903ed 0x554116403782a2 0x16462a48590845b)) (q (w 0x164a2cac5490b29 0xb5c17e45938a92 0x191620e884685fb 0x165a0c4c1530311) (w 0x151c2b845978a92 0x15ce2a385728ae3 0x5ca2b7c5470add 0x5440b8417382a2))) (q (q (w 0x5d60a8817482e3 0x25ba419c5d512a9 0x14fc2b248478a92 0x158e29f85628acb) (w 0xf2a0bfc14b02fd 0xb3c17443cb85a6 0xc26168830885d3 0xc2a183c2d1060d)) (q (w 0x5240af430b85a2 0xb9e16782e682bf 0x161a2c4c5410b11 0x150c27245878a82) (w 0x5860a4816089cb 0x22e2209c0f50825 0xa540e348b980e2 0xa5629f89b0838f))))) (q (q (q (q (w 0x225a4aac54112e1 0x524418489782a2 0x19a633480068293 0x1a330c661000d) (w 0x1a5c0d240078cce 0x1a5e34c81a48ccf 0xcf20d2c69d0349 0x1b4419e46998d9e)) (q (w 0x1b3e36a833c8d3b 0xcf2368c6d70679 0x1b8c1e5433d8db2 0x1b5e36f83ca8dab) (w 0xf2a36cc6e10795 0x1be427243cb8dba 0x139637b84e48dbb 0x1a2a2fbc7130bed))) (q (q (w 0x1c3c362468b8e1e 0x199e38786668d8b 0xf2a34cc70f0d31 0x1c3c27243cb8e1e) (w 0x1986388866089cb 0x1a7234bc7110d2d 0x1c34338469d8e22 0x1a1638686848ce3)) (q (w 0x1b02347c70d0d1d 0x1c3436446c18e1a 0x1b7e38686fa8d93 0x1b7236bc70d0dad) (w 0x1c2438346dd8e1a 0x1e38480068dc3 0x1b3a0d2c7090349 0x1bcc33b46cf8e12)))) (q (q (q (w 0x19ee379867a8cef 0x1b2a340c6f30d01 0x1bcc36d46cb8de6 0x1b8e37986ea8db7) (w 0x1b42334c6f30cd1 0x1bcc36a46d18de6 0x1aee35e86ba8dab 0x19f2344c6bd0d11)) (q (w 0x1af434a467d8d7a 0x19ce35e86728d2b 0x1aa2358c6bd0d61 0x1e8400d46a98d7a) (w 0xd1e1a3801a8d7b 0x6a16dc2db0035 0x1e7c00d42d785ae 0xb36166801a8dd7))) (q (q (w 0x6a16cc2d90035 0xd0400d42dd85ba 0xd361a6801a8683 0x6a379c7570035) (w 0x1e2c00d46f78f2e 0x1bee3d6801a8df3 0x6a383c7b10035 0x1e3c00d47098f4a)) (q (w 0x1c3e3cd801a8e1b 0x6a388c7930035 0x1c7400d47138ee2 0x6600c83508037) (w 0xd4238ec73b06a1 0x541a8400f801e 0xd463a4871c802b 0x1baa35ec7490d79)))))) (q (q (q (q (q (w 0x1ce416646eb8e8e 0xb760ab82dc859b 0x1b72272c14f09c9 0x1cd4379414f829e) (w 0x1bce3a186f68dbb 0x1bea37bc73d0df1 0x1d4438346f98e9e 0x1c1e3a587088df7)) (q (w 0x1c3a384c73f0e19 0x1d04388470d8e8a 0x1c4639b87128e1f 0xa5200dc7150035) (w 0x95c44b4295859e 0xf4417982da8e27 0x1c5623883ef07ea 0x3c00a80190f51))) (q (q (w 0x74c311471d9012 0x87411b473b8ae2 0x1e042bb877a8eaf 0x1e0429c87788ee3) (w 0x1fd429c88168f17 0x1fcc29c88148f1f 0x1edc29c87be8f27 0x14d429c87fa8f2f)) (q (w 0x1cee39d861e8f37 0x90a3cfc21b04a1 0x1afc17347a18076 0x13e42d686108f4b) (w 0xf141e188c68f5b 0x20c64a982508f63 0xdc444bc1d10ae1 0x170431086230486)))) (q (q (q (w 0x22d411b48c78b76 0x188c0e58898916b 0x17e432048998c4e 0x85410781b692a7) (w 0x25c614d82c092df 0xcf2458c4891161 0x18ca4d8c3a30752 0x26de4d889b58be6)) (q (w 0x26d24dcc5530b45 0x220c2d549b58912 0x89c4974883899a 0xb1c4b785fd1377) (w 0x232611188c8937b 0x26fe29f85410b49 0x17ec25783d311a9 0xf5407980ce91ab))) (q (q (w 0x42c4e1c2291383 0x25bc39749c581c6 0x15924e3c74d1012 0x18924e4c6d10dfe) (w 0x89412849cb924a 0x273e22583de939b 0x274622584890991 0xf924e9c5d912a5)) (q (w 0xdc42b849d58056 0x27662db825093af 0x274a4edc08b0285 0x193425b89d38556) (w 0x1e003867893bb 0x3b433cc41907dd 0x39c07782cc93bf 0x278e07683ee93c3))))) (q (q (q (q (w 0x20ba4f2c3710c45 0x11ec43949e7861a 0x12d4257871c93d3 0x27b62bb851a93d7) (w 0x269c31949ef89c6 0x1fc05d49a78b46 0x27ce2d8824e93e3 0x204400780150df5)) (q (w 0x1fc03a80ba93eb 0x27e6326895293ef 0x168a4cec06f1339 0xaac16349fb8a9e) (w 0x27fe1da80ba93fb 0x280603f8075001e 0x22c501c0810165 0x281e1d484cc940b))) (q (q (w 0x282629f85410b45 0x21ea505c5770b45 0x154427b487b81ea 0xb543ca87ab141b) (w 0x114c2664a0f859e 0x1514309880a9423 0x17b44be4a138a7e 0x285e3558276942b)) (q (w 0x1eb250cc2650cce 0x285a50dc55108a6 0x69435b4a1d8d32 0xfba50fc2610542) (w 0x151450c4a2181a2 0x184250cc6190c22 0xf344ef4a238a8a 0x229607a88a493bf)))) (q (q (q (w 0x1ea2512c5f10c29 0x1ea2513c9f7133a 0x18d2514c0f301ea 0xf7a515c1dd03c2) (w 0x18e2516c2d3059e 0x2142517c1dd03c2 0x1bf42b14a318102 0x28aa519c53f0d32)) (q (w 0x27ce0ee81db13e6 0x28d62ed83130815 0x1b0a51bc1bf0ac5 0xb3c01482e70532) (w 0xf3420c840e9473 0x28f62a184f89477 0x28fe0ee81db04a9 0x288a520c2630b71))) (q (q (w 0x6f430c4a238a7e 0x1574170866a9487 0x1e00380e08cd7 0x146a070c4e309f1) (w 0x28a522c381070a 0xd6451b40a380fa 0x26661898998946f 0xec2523c4e309ed)) (q (w 0x13f21d8c339066e 0x117a524c35b06be 0x1b3c33186e901aa 0xf3433c4a4b8da6) (w 0x9242e386228cf3 0x18ca527c28b149b 0x203a528c5450a82 0x205a430c80b10c2)))))))) (q (q (q (q (q (q (q (w 0xf7451c4a538c9a 0x294e529881494ab 0x149a52bc35f09ed 0xf341f94a598626) (w 0x132c1bf863294b7 0x14fc51e4a5d891e 0x157c0de8612947b 0x298627685b894bf)) (q (w 0x248c30946098c12 0x299601f82d694c7 0x23462af88d114bd 0x3c00c80150de5) (w 0x290e0df8a4294bf 0x299e1e6841910d9 0x259e145874f12cd 0x4aa534c0ed07e5))) (q (q (w 0x5445324a6b81a2 0x29b62fa863494cb 0x2da537c21b0489 0x6416c4a71823e) (w 0xd541ac882894e7 0x29de36486d294eb 0x6400780150e11 0x170c3234a798f9e)) (q (w 0x29f61e6841494f7 0x1c7253fc3c307bd 0x1032540c48108da 0x190a541ca2913d6) (w 0xf3451a4a858556 0xc4c1984a878832 0x123c24486d09513 0x123c24486d29517)))) (q (q (q (w 0x273e1e189ce951b 0x27d6408801913e9 0x2a3e1e6841b07dd 0xa4a098c1310169) (w 0x26040f7895b03fa 0x256e22984c883df 0x90a1d5c3ab0999 0x92a548c15502a2)) (q (w 0xa245484a938512 0xc3418a8a72952b 0x6400a870694e7 0x17bc3084a97900a) (w 0x2a6e08781269533 0x2a7618684b50815 0x14b429381f90311 0xcc40198328953f))) (q (q (w 0x2a8617e83288067 0x16523d0c7a10489 0x1441954aa383fa 0xbbc1dc832a954b) (w 0x1b241844aa780ea 0xb6a554c48f151a 0x13043084aab87aa 0x2ab62f685510c66)) (q (w 0x2ca557c083025d 0xe3c2cb4ab18116 0x1a26344815e9567 0x1e2255ac3a10999) (w 0x12dc3234ab7945a 0x291652284ca9573 0x15762ae82e11051 0x19a4414c17d04a5))))) (q (q (q (q (w 0x5f41844abb8d3e 0xdec28d4abd8a36 0x29165228abf86fe 0x2b0605c802d016d) (w 0xf92561c4ad0815 0x5ca562c2e501b6 0x109c2f44ac785e2 0x2b2e1d984dc9593)) (q (w 0x7ec04b4acd8952 0xd2424f813f027a 0x2b3e2bb886e83f7 0xfd2568c5510b49) (w 0x153c2844ad388e2 0x263e029898e95ab 0x1d9a45bc64f116d 0x2b663af8ad78a72))) (q (q (w 0x4ea56dc64d0cc9 0x19542f24add811e 0x2b861d785aa95bf 0x862571c48510f5) (w 0xbcc563421983e6 0x2b961d0832c958f 0x2b9e32e86bf05d1 0x1d84574c5370ecd)) (q (w 0x2bb6326876c95d7 0x14a2577c5d30bc5 0x1b720fac52703ea 0x2b1c1fa4af181c6) (w 0x9fc4b78904958f 0xa4423f885695e7 0x174c27381f495eb 0x2be62be863295ef)))) (q (q (q (w 0x179a57dc3cd07d9 0x2bcc4c04afd8842 0x190c0f9896895e7 0x2bfe48282ab058a) (w 0x1902580c96f0581 0xbc41f64b038c9e 0x2b1a583c423160b 0x14cc27c4ac78846)) (q (w 0x3a45784b0989c6 0x2c2e2f6863495e3 0x9444e6817b1191 0x2a9432248c984aa) (w 0xfac23780150766 0xf82552c31508c6 0xffa586c42d0866 0x283a587c2d305a2))) (q (q (w 0xf8a588c7950a72 0x2c4e16782d301ba 0x195c3d785ed0f55 0xfba58ac4d90ca2) (w 0x1d5258bc3ed007a 0x114c5164b1984ba 0x2c7614886229637 0x2c7e3038b110f45)) (q (w 0xb541698b150b71 0x2c86587878c962b 0xfd2591c3ff0f19 0x219a592c0eb05e6) (w 0x2c9e2f687af0bb2 0x2c8a594c2570ea9 0x2cae16982d10832 0x3ac1664b2d87de)))))) (q (q (q (q (q (w 0x14e427b4b2f8186 0x135a598c2d5059e 0x15445984b338776 0x162c1878526966b) (w 0x3441f14b378bae 0x12841d984d69673 0x2cf62ed8a589677 0xb3259fc4a70c85)) (q (w 0x1d525a0c019001e 0xbc41f84b4382ce 0x2d1e0e88170968b 0x21b25a4c2910c4d) (w 0x95c125486d8bb6 0x13fc1f94b4b82d2 0x2d3e594824a969b 0x2d0c1664b518516))) (q (q (w 0x33459482449687 0x3365a8828b1686 0x1eac58f81690ea9 0xa245a740cd819a) (w 0x12ac32140cd819a 0x27841f18788963f 0xb3c16980cd01a2 0x2a1c099886c819b)) (q (w 0xf3429a87990832 0x283e50787a28267 0x13dc2a785eb103e 0xb542dc8795059e) (w 0xa445074b4385a6 0x1e343c481331686 0x1dbc10e8b0f1626 0x2a82099c795019a)))) (q (q (q (w 0xa3c3104a0f8066 0x582550c5690bf2 0x2cac5a24b438d0a 0x2c3c3c68b2f079a) (w 0x1dbc0998b130f12 0x10743c640cd819a 0x139c45f4133961e 0x2d461788508969f)) (q (w 0x16e25a9c3cd1641 0x2d5616a82d30bd6 0x1d525abc2590f41 0xb2c16281f1120e) (w 0xa4432a879d0e72 0x7c606687a71632 0x912483c85b0ea9 0x174c2f04b5984b2))) (q (q (w 0xfbc1b583f096b7 0xfc41e68b2286d7 0x2cbc17982d305a2 0x3343d38427059a) (w 0x193c2f04b2f8216 0x1eac58d879096bb 0xc4c4504b5f8f12 0x7c45978b5e96c3)) (q (w 0xb4420f8b2283e3 0x12943c64b2f85a6 0x2cbc32c890696bf 0x7c406689078f4e) (w 0x7c62e28866819b 0x17e205805f081d 0x219e1e685d51149 0x2bf21b6c36d0ae1))))) (q (q (q (q (w 0x10842f04b2f84b6 0x2d962ea85e696c7 0x165a58cc4211632 0x14b429381870732) (w 0xe341e9801496cf 0xcc44508411081a 0x14c02e85d50842 0x228607a84148823)) (q (w 0xcc25b4c64f16b5 0x2c645904b6b9566 0x18f455186409633 0x2db617885009547) (w 0xfbc2248ae30991 0x27a25b7c419079a 0x24225b8c3cd0832 0x20c38d8b73828a))) (q (q (w 0x11240688291025e 0x2dc43c48ab707c6 0x121422184b5002a 0x2dd616782d30f3a) (w 0x2540db80870029 0x43c09781430126 0x11240688291021a 0x2cac3c48ab707c6)) (q (w 0x1ce407a8b7510f6 0xa6c16782d30f3a 0x1e2420c8412810f 0x21c3d5865b1636) (w 0xbac1944087897a 0x21e04387a296eb 0x1eba571cae31049 0x1e2420c8ae30826)))) (q (q (q (w 0x16c41284ae39636 0x1724479853096ef 0x15dc3cc85db082a 0x18dc31a84850aea) (w 0x1ebc5bb80f5062a 0x2b8c3d587a30c9a 0x2c3c3c680cd010e 0x8742dc40879632)) (q (w 0x2de616a82d315c7 0x1116222843f07dd 0x95c3ce873903dd 0x132c1d787a296f7) (w 0x2dee5bd871b028a 0x1bc0598a31058d 0x1c6c045810d12de 0x1e7439c81450512))) (q (q (w 0x28c65bd87548e37 0x46e1f6811b07e1 0xcc430683a1098d 0x8dc08c86230f56) (w 0x17ac10e80d107d6 0xf3420c811b16f2 0x4663b78b0f0f1a 0x545bdc4b510f5)) (q (w 0x46c1758119088a 0x1e7418a841900e2 0x2c3c3c68755079a 0x18bc12841199462) (w 0x2c9c3d589d30f5e 0x121410e8b790bd6 0x3b438d8b6e8237 0x464590811b0ede))))))) (q (q (q (q (q (q (w 0x1dbc59489848233 0xb3c16982911626 0x46e3c48b1b0f56 0x46a222cb130edd) (w 0x11143c441198232 0x21c08c80cc8237 0x466252887a810f 0x1116252841d10f5)) (q (w 0x21c3c88b0f0f1a 0xedc26b4087819a 0x1c6e1448b4a819b 0x136a4c2c2890255) (w 0xbc41fa49d38956 0x2c861e883ee9463 0x2c9e3ce80151681 0x1424594c1d50ae5))) (q (q (w 0x2dbe1e88b449683 0x2c3c3c680871385 0x2de627385049387 0xda40b782f51681) (w 0x129408c84d7059a 0x112409582970252 0x2c3c3c689c3156e 0x2ce41ec8133010e)) (q (w 0xfb208cc2cf05a6 0x278459183cd154a 0x270e169879d05a2 0x2b4c23785c91195) (w 0xbc44e183f5168a 0x4cc3ce81190f12 0x2a9625484d68233 0x2d4c4d58b350f55)))) (q (q (q (w 0x22ca591c7950f46 0x27bc3cc48b38936 0x12844f38a870f5e 0x1e343d588b3002a) (w 0xfac1f38b0f166a 0x2c8c4f089c305d6 0x4cc043879d05a2 0x1e8c08c87950a72)) (q (w 0xb3c16983e287cf 0xf9e06883e70f12 0x1eac23c82970255 0x4643ca83e7166a) (w 0x225208cc7a3010e 0x46408d43e78cae 0x12141fd8b5e8237 0x87416982d1162a))) (q (q (w 0x4643b7813308e6 0xe3c32141198236 0x2d54312411b871a 0x4ce10e875704e2) (w 0x111a3ccc1d30ae5 0x46448348b388ce 0x175421085e48233 0x241e2ea8b628bcb)) (q (w 0x175454f84110a59 0x9642f144118626 0xb345bd8b269387 0x394075847d08d6) (w 0xbc41e68b4507da 0x1e244f0c78d1656 0x4643c88b1b161e 0x2c5623f83ec8233))))) (q (q (q (q (w 0x29aa4f0cb0f13c1 0x1e2455b83e30892 0xb3c169829113c2 0x21e08c87ab010e) (w 0x4cc3c489df0edd 0x153c16980d107c6 0x2c44587878d1662 0x21c3ca87a3059e)) (q (w 0x2cb208ccb190f4e 0x464587878d079a 0x1dbc14b89ca8267 0x46409987891626) (w 0x5645888b310a9e 0x14e416782d509f6 0x1e9c04387950f46 0x11fc55b41199632))) (q (q (w 0x21c58881190892 0x21e58c87a70f46 0x64a08cc1590a11 0x114c1ef4133830a) (w 0x272e1788afa8f2b 0x14024f0c3d3081d 0x29ae2e48505168e 0x18f255bc47107d9)) (q (w 0xb444f6463d8946 0x45413749ed85aa 0x9be03a832a822b 0x1bda57dc83d04a5) (w 0x1ef400a800f0032 0xab615689ba961f 0x1034207831b1555 0x7cc2cb49bb8bb6)))) (q (q (q (w 0x5a411382429557 0x21f6106887c9623 0x2c4e1af842d0679 0x222a533c5db14cd) (w 0x178258cc29d053e 0xfc0b84b1b884a 0xe7e1da839e9647 0x37e06b80df0531)) (q (w 0x5249ec0c11279 0x942593c3b3076e 0x9b40db4b2b907a 0x9b6311861f03a6) (w 0x2cb606e847f0f7d 0x2a5e402800f152d 0x316062823d0459 0x184c01382991625))) (q (q (w 0x8b611a8615046e 0x8f623e846b152d 0x2b0e2ec83d31585 0x21f2598c2750c29) (w 0x172c2e182c7125e 0x2ce62378872966b 0x17da5a0cb430d35 0x70c30c45f7886a)) (q (w 0x7fc1ce85949687 0x9d45a18234968f 0x94c02683fe9687 0x2d5643883fc96a7) (w 0x2d7e23a85710c41 0x2d8e1e684191689 0x264a5bec5c9117d 0x139c52c499382d2)))))) (q (q (q (q (q (w 0x2dfe36786d894b3 0x2bf25c0c1f31069 0x174c57e4b838baa 0x191c2e28414970b) (w 0x2e2632c89ac970f 0x2e2e2f6848d0c65 0x2e362e8864f1385 0x19025c7c4531089)) (q (w 0x9f45884b918bae 0xbc41f94b1184ae 0x61418b852c9727 0x2e5e2e88b5c972b) (w 0xd9c2804b99884e 0x2e7610b81949737 0x2e7e1ba81d50ae1 0xfca503c451140d))) (q (q (w 0xe3426f4ba18b8a 0x2e961ab845e9747 0x29741bd85af11a5 0x12141d084ca91a7) (w 0x2bf612e8afc974f 0x94a5d4c4810c3d 0x53a0a5c14d0296 0xb54272414d85aa)) (q (w 0xb561ba8b28829f 0x2a82272c5a1146d 0x10644e545a18c9a 0x7d62e981f49397) (w 0x2c0a51bc42116c1 0x107459d4aa18ba2 0x2c4e29f8b129607 0x27ba38ac4230e29)))) (q (q (q (w 0x14d407049ef8a66 0x157622b855c81c3 0x2722389c64d0e25 0x16fc0f849c98a7e) (w 0x283629c8a0c83e3 0x2cd2468c1bb11a1 0x16f42974b2982ae 0x115c335452b8a56)) (q (w 0x19ae22b8a748a5f 0x26f253ac54b1651 0x1e439749bd8522 0x1c43d44b298ed2) (w 0x3044b24b358ed2 0x112c228833c92cb 0x29342e28b4c9677 0xa5c23f86230c4e))) (q (q (w 0xdb41f94b4d81da 0x293431385c503a2 0x11fc0768297112a 0x2d865cf812e949b) (w 0x57411c4b9f8c4e 0x2b9e0a58ae69757 0xffa462c64b1189 0x98455d4bad8792)) (q (w 0x52c129825102f6 0x984131824e975f 0x77446e851c9763 0x19345c848dd83c2) (w 0x1fb452f4bb38bf2 0x2ed63268b4894bf 0x121c5dbc3c707f9 0xb9c35f86991773))))) (q (q (q (q (w 0x1a7437784969777 0xcf422783de977b 0x2efe0a5829915ce 0xf7a5e0c22504a5) (w 0x2c225e1c4571206 0x16343234bc58aa2 0x14c42a48960978f 0x6400d49618bae)) (q (w 0x2f263958015001e 0x131a5d1cba309b1 0x16a25e5c42f0866 0x2be25e6c1db03ce) (w 0xaac4b54af98b5e 0x16a40df89c892d7 0x10cc36c4bcf8b46 0x14402a840c8db3))) (q (q (w 0xd742aa888a97a3 0x2f4e0a584fb09f2 0x258e2ed831312c5 0x18ca137c2f304dd) (w 0x18d25eac5f30922 0x1b341854bd796ee 0x1244249888a97b3 0x17241f94bdb8296)) (q (w 0x132c1ab84c897bb 0x25560a5895497bf 0x198232ec14b0cb9 0x52c3d846618296) (w 0xa660a582988f63 0x19a2331c14b0cc5 0x52c34f46698296 0x1a860a586a08d3f)))) (q (q (q (w 0x199a34dc14b0d35 0x52c34b46678296 0x6960a581a48d2f 0x222a50cc14b1431) (w 0x52c52a488b8296 0x292e0a58a4a94ab 0x28e2003c14b000d 0x52c50f4a398296)) (q (w 0x2aee0a58aba943f 0x2c62464c14b1191 0x52c1164b198296 0x37e0a580de845b) (w 0x5fa0a5c14b1681 0x1ba25a0c6690d26 0x2e965d28be18d9e 0x2f8e3e48b4f0f95))) (q (q (w 0x19ba5f2c6690d3d 0x2002337c06b0cba 0x1c3a5f3c5d10ba6 0x1f7c00c800f002a) (w 0x2fae14c833c97d3 0x2fb612985b50a39 0x2fbe0bd829f11bd 0x2fc60ea81d3025d)) (q (w 0x14ac489c1531225 0x1a64372845897e7 0x8dc013814897eb 0x72c1634bf7846a) (w 0x79c46f4bf983a6 0x113c58c888b1616 0x2fee13a827308ae 0x15f4319837d0b45))))))))) (q (q (q (q (q (q (q (q (w 0x61418d852c97fb 0x121c3694bff8bb6 0x10a43ef4c018916 0x151c2a686209807) (w 0x301e06e8844980b 0x2db2604c45307c1 0x210a605c54b0a8e 0x302c3f64c0d8536)) (q (w 0x3046068887e981f 0xffc609c2ff0a55 0x94412a85b702ee 0x1842934c158a92) (w 0x305e2a585490a52 0x30562ed8c150f9d 0x9142e780c70d79 0x305c2a5854d0f42))) (q (q (w 0x30343bf82b30562 0x1b4c364830a818f 0xa6c60a80c68f43 0x152c2a48b3c818f) (w 0xa6c3cf80c6982b 0x305e29b8804818f 0x201441bc5ed106d 0x204406387f90536)) (q (w 0xadc60240c78556 0x31c40642b18562 0x15dc56840c78562 0x306606e80fe8563) (w 0x18fc2ec8c070f9d 0xa242f6877f1022 0x15242a684490c2a 0x203416282710f7a)))) (q (q (q (w 0x30762a48b1e9837 0x222a60fcb8b0f9d 0x174431f4c218ab2 0x18c412a4c238c9e) (w 0x1544602880c984b 0x3745fd83e4984f 0xb7c3de880d105a 0x1fb428488bf180a)) (q (w 0x268c43283a7184e 0x152c2a3853d0aee 0x14642d24c278f3a 0x297c2a88afb0802) (w 0x188428187cf101a 0x18fc32185d9090a 0x202460b8c271022 0x95c15c825d0efe))) (q (q (w 0x153410182bf031a 0x31c2a585470a92 0xd3c1a582171792 0xae63b28805068a) (w 0x1934613c2910c41 0x3072614c54d0a8e 0x16ac1d787df0ca2 0x80c614880d0aa2)) (q (w 0xd3c1a582171792 0x305c3b28805068a 0x15240638c231012 0x19346024c1d8a9a) (w 0x308e0d9880d12ce 0x30ae4138c0b0f79 0x190c2ec84850f9e 0x15342a487ed0c7e))))) (q (q (q (q (w 0x2ae62ec8ab8985b 0x2e4a617c5490a9a 0x191c2df80fd01a2 0x114c3de84cb090a) (w 0xebc0a284cd0892 0x2f24616865117d2 0xd141a7834b042e 0x15240638765100a)) (q (w 0x307660e87ed0a9a 0x2032616c2911809 0x203260ecc1d1852 0x5142664c29985a) (w 0x1124618c3af185b 0xaf432b862517d2 0x2f242a3854d1852 0xd141a7834b042e))) (q (q (w 0x30ce3b28805101a 0x10a42108c1f17d1 0xd3c1a583450bd2 0x306c26d4c1f8aee) (w 0xebc3f687df1816 0x219424285510742 0x181c2bb895d1346 0x305c60f88090bda)) (q (w 0x30744088c1f1012 0x85c5e488050572 0x1d941a2834f0696 0x305e6198203018e) (w 0x114c24681450991 0x19643de87cf17d2 0x1fb44048c0b1706 0xd2c1a285330a6e)))) (q (q (q (w 0xebc2d44c1b869e 0xd2c1a2865917d2 0x307e60d8577069e 0x183c467802b0475) (w 0x1bbc24a884510ea 0x1dfc06e8b0d0d3a 0x1fb460589930f7a 0x21942a88557074e)) (q (w 0x196c25e895d1346 0x14f460d8c1f1012 0x181c2bb879d0a8e 0x264e40888050bda) (w 0x264a607c551181d 0x30746198c17057a 0x1d9410b8bc90572 0xd3c1a583450406))) (q (q (w 0x85c04b866c8573 0x31c1a581b30312 0xd3e14c8bd8868b 0x61457d84850689) (w 0x2cf43e7876502ee 0xae43fc85490a96 0x25c242866c868b 0x14ac17f83170802)) (q (w 0x1d9410b81b3068a 0x152c59e87cf018e 0xd2c15c87f90a92 0x151c2a6861e812f) (w 0x6cc4b38c04818f 0x2c8c28042b9901a 0xf242dc43458a06 0x19b631785b88697)))))) (q (q (q (q (q (w 0x13324c9c5d715b5 0x30c16c4adb8892 0x11cc26d403d807a 0x1fb443c85029647) (w 0x152c2a381b50366 0x2f6649a824e9793 0xf7a4ecc9d907fd 0x128c3234c058892)) (q (w 0x13e260bc5490a9a 0x18f260dc1c1038a 0x18f62a4854d0bb2 0xd609680350255) (w 0x147a158c5330561 0x113c308451f860a 0x17041214c1d8bde 0x30ce0688b0c983f))) (q (q (w 0x222a61ac07f0169 0x9743b24c378af6 0x30ee2f686129873 0x1f3c61ec5771715) (w 0x178c2e885d51022 0x20142a581f50ff2 0x300c6148c390a92 0x1ef2601cc390bd2)) (q (w 0x2e2c4064c29904e 0x7d43fc85770caa 0x152c2a486590fbe 0x300c3278811100a) (w 0x300c5c187ce9807 0x2eee0158bba9807 0x131a601cc391805 0x154c4454c39891a)))) (q (q (q (w 0x34c55d4c3f8aaa 0x87c11a4c4181b2 0x123c2c08632843f 0x129420b84d68b03) (w 0x199c37e4c4388e6 0x22d606e88b48dfb 0x18424a5c41d1295 0x2cca622c55708ae)) (q (w 0xa4440f4c478846 0x312e2a3854d1893 0x184260bc5d9182d 0x26c2626c5ef085a) (w 0x313e26484cb089a 0x31462f882730c25 0x30a4063c471018d 0x30a640687df0cae))) (q (q (w 0x1dfc3de88ef1059 0xa6c32b82b9018e 0x189a477c80d012e 0xf8411b844904e2) (w 0x1ef406e82a9126a 0xae406388110efe 0x1f3c47786570c7a 0x20343ef85471852)) (q (w 0xae60de888a818f 0x15244ae852b0ff1 0x23be2d78177100a 0x16940de802b175d) (w 0x15444be8a0d09f2 0x14dc61585190fda 0x23bc40889610ff2 0xbfc2d785b30792))))) (q (q (q (q (w 0x10041fe883d02ee 0x6d43a481ad15f6 0x31c3ce854b0a7a 0x24d66018809100a) (w 0x113c5d7c5591631 0x14f44c4861308ae 0xcf2614c5ed0f3a 0x184435083c30aae)) (q (w 0x3745fd827507c2 0x9c416082570efe 0x25c3ce853d1852 0x17b4402829b0eca) (w 0x1fe2614c29d053e 0x17b44ae8c53982a 0x201449a87cf18ab 0xa6c60b8811018e))) (q (q (w 0x305e49a87cf0fbe 0xf34128821b0b9d 0x141a62bc54b0a9a 0x18f262cc7ed10f2) (w 0x209431ec8110ca2 0x24d43e780c70fbe 0x2cf43fc40c7982e 0x20242a585490a6e)) (q (w 0x6fc2d149359806 0x316e16f8874982f 0x3842718bbb09ed 0x300c404879d0a7a) (w 0x312e62587bc9777 0x246a62ec80d104e 0x140c3bf87bd02b2 0x14e43f68bc91816)))) (q (q (q (w 0x1d942a5854718bf 0x31866018809100a 0x70403586710d35 0x2eac43f882d01fe) (w 0xb0412b877f01ba 0x25c29e81450522 0x36c52546718eca 0x13245ef80fd148a)) (q (w 0x1dfa631c79d0a7a 0x140c5e481591236 0x152c2a386710fda 0x146c0268c630eca) (w 0x16c42d685f30a3a 0xa7c14e857712ba 0x30543fc88050536 0x31c6308c5d0f9e))) (q (q (w 0x193431f4671901a 0x2f262a4854d0bb2 0x312a60ac2910c49 0x1f3c5e488110ce2) (w 0x19c6406829b18ba 0x314a625cc5d0f9d 0x2f2262ec8051136 0x31745e4c8110556)) (q (w 0x19c6338880d1896 0x154430884551775 0x1fe461583010fda 0x16bc477881112c2) (w 0x10041fe817705fe 0x1d240d6882715f6 0x31c338854b036a 0x9c447f40c7900a))))))) (q (q (q (q (q (q (w 0x201462a8670835b 0x20423a4c0c70f9e 0x153414d87491572 0x1d2606387cf0a92) (w 0x209440882ab185d 0x19c406387cf0e92 0x1ef441387ce818f 0x14e43f68c0b126a)) (q (w 0x31c4028c031012 0x1b3c374845c818f 0xd5c1af85a28ce3 0x1ba621184d68d9f) (w 0x195c61347498742 0x1f7c40685470a9a 0x36c024866291df 0x3f41ff810101aa))) (q (q (w 0x1e7429e83c11802 0x308c3bf48ff818e 0x1234422881101ba 0x47c09e4935818e) (w 0x22c03680f50166 0x271431288230d7a 0x25c2a3854d04ae 0xa4406384850eca)) (q (w 0x14f458c82508d7b 0x2586063848f0f3a 0x2ae62a585470a0d 0x25842d183850931) (w 0x2ae43f682e109ea 0xf940ac81c105be 0x20b443f821d161a 0x1f3c35e877f01ba)))) (q (q (q (w 0x130c260872b126a 0x31c3ce853d028a 0x24d640688ef100a 0x13341d786bd0e55) (w 0x15344b386250892 0x201440685470366 0x7044b08bc88d7b 0x20b443f821d161a)) (q (w 0x1f3c35e877f01ba 0x31c49a8a0711fe 0x1af640288ef101a 0x1cae0248047121d) (w 0x153435e8c490f79 0x151c62f880d0a8e 0x201460188090a96 0xb7c62c46bd8eca))) (q (q (w 0x10b46268a7f0aa2 0x152c2a381b50366 0x201435e80c70eca 0xa6c2a88830901b) (w 0x92c160815910f2 0x6cc06882570512 0x1af43b28097036a 0x99c0844831900a)) (q (w 0x27341128267817e 0x23be19e867d0532 0x3fc22b872b0046 0xe044188875108a) (w 0x31c3ce853d07fe 0x1f3c35e880d0782 0x1a5c34648318efe 0x24d61ab85aa91ff))))) (q (q (q (q (w 0xa6c58c81ad0581 0x201404b879d0a7a 0x5fa0d6c6bd0bda 0x2c2c12a857f009a) (w 0x1a540d689d9106e 0x1af43ce853d067a 0x31c2488493100a 0x91414d879e835b)) (q (w 0x184c13880ed0582 0x25c2f681ad0aae 0x1d9412b88050d7a 0x20443288a84835b) (w 0x31c2428549035a 0x25f443c41ad8fbe 0x6b43de469584e2 0x6b63e7877f1062))) (q (q (w 0x155c30883570b45 0x1e7c4a28b188f3f 0x124c24888318c62 0x31c3ce853d0bda) (w 0x21e642188050d7a 0x21e440886510c85 0x12142a488430536 0x6b43e787df018e)) (q (w 0x1bbc622869c835b 0xa6c31a857d092a 0x14f440682890582 0x201406380970f3a) (w 0x1af42f6876504ae 0x11244e587ec901b 0xb04138898912fa 0x17b440280970536)))) (q (q (q (w 0x176c3fc47ed8d7a 0x1fb443cc83718ae 0x95c1fb880d0f7a 0x201435e81ad0eca) (w 0x1fb60d687df0c7a 0x154430789d502c1 0x30a43338bfd0d06 0x17b4402853d053e)) (q (w 0x23fc0bf480d8d7a 0x9cc406825091ff 0x20b448d80dd04ea 0x168a406c21d0d7a) (w 0x20343bf4961981e 0x18c44b047ed8fda 0xe8440286bd018e 0x105c23984d710f2))) (q (q (w 0x31c24287ed0f7a 0x6b43ef88050d7a 0x6b63ef81ad0c7a 0xa6c12b82890585) (w 0x18a432d8765012e 0x300c25e86bd0c0e 0xb0c41b8c528587 0x6b4063848d0f9e)) (q (w 0xb02161c8050d7a 0x91a20bc4c1122a 0x3f406882450d2a 0x25c0da81b3082e) (w 0x95c2a686470b82 0x31c24282c31022 0x1af40d688050a92 0x155c2d140978eca)))))) (q (q (q (q (q (w 0x1acc35d869d1362 0xffc0f185190542 0x16c42d785f104a6 0x191c2eb87f9012e) (w 0x14f42a4854d0536 0x201435e84850f3a 0x121c24582c31022 0x25a0d9c0c7035a)) (q (w 0x20440d98b770556 0xaac32340978586 0x204404b87cf0bb2 0x12142a4854d0586) (w 0x123c4184097818e 0x1e7429e85ed0912 0x6ce40286bd018e 0x287c3ab80d30459))) (q (q (w 0x122c3ce853d128a 0x874129817d03c6 0x175c3fc85d90f9e 0x31c242829b0c8e) (w 0x6cc40885490a9a 0x201435e80970efe 0x11545a141b5835a 0xa84359869d0d2e)) (q (w 0x94c0f181b50be2 0x1f3c10e848b090e 0x6cc40886470bb2 0x14f42a4854d0536) (w 0x6b406384850f3a 0x210c04b877f0d7a 0x151c62f80970efe 0x202440287650a96)))) (q (q (q (w 0xf045e140979806 0x195c23c8b48818f 0x6ce0758404835b 0x25740dac5ad0a39) (w 0x11541d5422d8aee 0xeae0f585a88587 0x1472202c17d0a3d 0x16aa20bc1e303d6)) (q (w 0xdf42d4451f838a 0x192c4a9453d870a 0xa6418283fe8a8f 0x19ac2ab85aa8a93) (w 0xb8452b83de8a97 0x10c621885b88a9b 0x117231ec38310dd 0x17bc30a445d8672))) (q (q (w 0x157c3094695889e 0xcf417083de8d7b 0x1dfe043834e8ecb 0xf041f084c101f9) (w 0x1ef635982a08f3b 0xd6c172872b11dd 0xf841f180ff161a 0x209c1e083ff0702)) (q (w 0x6e4476893085cb 0x15d44cf817b0d3e 0x1944163864303e6 0x1db410d82230556) (w 0x10d4248875d0b72 0x153419e8669090e 0x1d542718549060a 0xffc1c087350ec6))))) (q (q (q (q (w 0x25c41384850782 0x195c23c8b9e8a9b 0x1f7e1558bb28f9f 0xfdc3e7875d11c6) (w 0x80c56847ed890a 0x190c16387670aea 0x306c35e47f98ca2 0x250a35ec4911632)) (q (w 0x1d743b3880588a6 0xa6c35e876d0ff2 0x1342d885b504aa 0xffc1c0834f16a6) (w 0x1fb43b584850782 0x36c06a854d0ec2 0x1d543b182e501a2 0x1dac29784e9104e))) (q (q (w 0xa242a687610fda 0xb9406880db01aa 0x13a43aa8763104e 0x1af62f886128a9b) (w 0x2b9a3f6c5a31005 0x8c46747f986b6 0x2c341ff80ff0702 0x1d542a68809904e)) (q (w 0xf841f1835b0ec6 0x43409d480d8782 0xf8c1ad88089023 0x1d9a404c3c107c2) (w 0x175c54f48319416 0x12443b0876d09ce 0x2b9c4678043060a 0xbfc3af87630eaa)))) (q (q (q (w 0xffc06a80db0702 0x20342a688270782 0x42c0b786dc90f3 0x10c5a9821b0492) (w 0x10b44c2833d0532 0x1d5443c83df0892 0xe0406a80db0ec6 0xa2441383c107fe)) (q (w 0x15343af880d01a2 0x1bbc418849690f3 0xe043aa8661069e 0x1db4470876a9063) (w 0x2a7c2dd85d71176 0x10c182876109ce 0xd541ae883105fe 0xffc06a80db07ba))) (q (q (w 0x15343af88270782 0x21e419b880d0eba 0x5bc1dd808886ab 0x195c5278bf109b6) (w 0x115c097876b035a 0xd4c1aa83df0892 0x1d7c1e0875d10f2 0x209c24280d10a9a)) (q (w 0xf7a1aac80d0512 0x12408082e90982 0xf0460086c10cc6 0x190c10c82c69063) (w 0xa2432685a1137a 0xa8210cc0970556 0x1acc35782770332 0x2ddc5a986610cd2)))))))) (q (q (q (q (q (q (q (w 0x31c30c85b10be2 0xf7c1ae82190ed6 0x238c246883108a2 0x209c1ff848506aa) (w 0x1d7c40680db01aa 0x15343aa87630e6a 0x8661e083f7045e 0x1ab21aac60f0475)) (q (w 0x1f3a2a6c279034a 0x31c19e46ad8522 0x1f3e24884930bda 0xecc1dd800f0111) (w 0x4bc0ea85670bf6 0x6b4148862309b6 0x75604b865708f2 0x3743b1875505c9))) (q (q (w 0x1d5440482190ea6 0x8643a980dd0ec6 0xeee0f5899e8433 0xb2a406c3b7152d) (w 0x16e2418c28b0cae 0x168a43cc5450a86 0xcf245dc37b0706 0x15fc31c48ef8be6)) (q (w 0x18e0458062922b 0x24c62fa82610c6d 0x87a4b0c4790fb1 0xcd422e421f84e6) (w 0xf843fc83e288bb 0x2186430877c8ff3 0x27d24dec64b0fc1 0xd7c49a49d58bf6)))) (q (q (q (w 0x24d629e842d0ce2 0x293e32686570fcd 0xd3a52bc5c30a01 0x15a40b84a7f8052) (w 0xa9604b82a4950b 0x21420dbc097036d 0x25c3894851812e 0x241604b89048e27)) (q (w 0xa1231dc0970c75 0x25c1494285812e 0x232e04b88ca8527 0x26024b4c09712d1) (w 0x25c4d44981812e 0xa0e04b82829353 0x3a4d9c0971365 0x25c44c400f812e))) (q (q (w 0x25be04b896e9133 0x6200ac0970029 0x25c5004019812e 0x7be04b81ee9403) (w 0x2c02539c09714e5 0x25c5794ab9812e 0x2bce04b8afe95a3 0x1042136c09704d9)) (q (w 0x25c43e4411812e 0x2bfe04b8b2690fb 0x244a580c09717e5 0x88c2dc4097812e) (w 0x1e1c3ef877a9227 0x2c9e12685b88fbf 0x233a489c5f11225 0x2ece0148b9f810e))))) (q (q (q (q (w 0x1c425ddc2030581 0x25b430c4bc9801e 0x9da5f9c7ad12db 0x199c50b4c039836) (w 0x302e14482c4942f 0x1e12607cb191779 0x2fc42b84c238fbe 0x2fc6097862506ea)) (q (w 0x2fc2613c0190df1 0xcf25f8c2970bf2 0x28b406a82e10a92 0xf0456283e107be) (w 0x16a451984f8945b 0x7740f5861502be 0xa842618c030332 0x1ac42d885b50446))) (q (q (w 0x95408086850d76 0x124369833d16a6 0xffc17087a1009a 0x1e7406d83df145a) (w 0xf042458487010e 0xaac6054c29845e 0x21f2605c2570ca2 0x194416482c504fa)) (q (w 0x302c3f24c2b8556 0x1a7c12683ba9817 0x300c30b855f1192 0x197433482230d56) (w 0x21c27183050b72 0x185e32887e08777 0xb14106874b0525 0x95414d86170592)))) (q (q (q (w 0x302c1dd834f009a 0x2b14043822f04ae 0xf041f080d507fe 0xeec4a18c0a8777) (w 0x20744a188168777 0xe045de84350776 0x21c1ef83ff05c2 0xeee10c83c11852)) (q (w 0x16d41118c030c29 0x1e843588b530b62 0x14bc48b833d145a 0x21c3ce80dd0f0a) (w 0xeec243848b0782 0x2ef421a890a8a5f 0x37417083810f0a 0x21c1f083df07fe))) (q (q (w 0xeee29783bb0782 0x2fca297c8e90f0d 0x8745a9465d8aa2 0xa92464c0df0d57) (w 0xa1e16482cb050e 0x84414982a50589 0x1fba143c287041a 0x233a485c0d10e36)) (q (w 0x28625f9c2cf140e 0x152c2d18a4303c2 0xa416788cf052a 0x8bc14acbf30986) (w 0x1e5401484870916 0x152e10c890b0782 0x3442a5871b0fe5 0xeec1e083e10432)))))) (q (q (q (q (q (w 0x233e38d87d88a97 0x233c3288a95050d 0x233a485c0d104ae 0x17c450b48cf81a2) (w 0x242e48582189433 0x1c6e068871b0fe9 0x152c10c83bb1216 0xd74610454b908a)) (q (w 0x185430c81d90be2 0x1e02485c27112d2 0x3743c28795052a 0xf04245848701b6) (w 0x6400a8bc8852b 0x63456a85a49793 0x1a54485418d8406 0x844152469584e2))) (q (q (w 0x632485c2c50596 0xaac32182c70aea 0xe043c086951216 0x19441ef83ff05be) (w 0x1e143bb87790e6e 0x121414a80dd0ede 0x152c29782190776 0x91a0c6c8450782)) (q (w 0xb1214ac15502a2 0xa2c53743bb8556 0x28b453f87df16a6 0x21c1e083df07fe) (w 0x1f7a2a5c0d501a2 0x8642a58257145a 0x1aac06f87648a97 0x211404383c10a96)))) (q (q (q (w 0x12140c6848b090e 0x1a5654a88a28a97 0x193434a873715e5 0x1ab43bb469581a2) (w 0x95c34a476581a2 0x13a410c84850eca 0x6342a5884501ba 0x1a5643e82c08a97)) (q (w 0x58c11388a390a2 0x29be1258a2d848a 0x211412b875101a2 0x2b5606886ac94ff) (w 0x152c297828b14fd 0x152e10c818d0782 0x2bca53fc20310c9 0x2bce3268257052a))) (q (q (w 0x153c2ba82030b49 0xaac3108643058e 0x37457987810522 0x17e410c848501a2) (w 0x6360c688450c9a 0x634297871b07c1 0x6361e082190a96 0x914389822710f9)) (q (w 0x14be1458a910496 0x152e00780190db9 0xb26152887d0591 0x1934485828f0502) (w 0x2c442fe8b5e8e27 0x8340e3887d1132 0x152238dc28b1062 0x21161e0877b01aa))))) (q (q (q (q (w 0x102464c3c11191 0x16c411a4af380fe 0xf041c083fe96bf 0x3c00a8c2697e7) (w 0x309e28b817e9807 0x1dda614c0dd0f09 0x138c27d4c2f81ba 0x312606e8780988b)) (q (w 0x15c2625c0dd0ef1 0x4bc31280810106 0x175c1578bc698a7 0x31562ba8642978f) (w 0x36c080872b1495 0x114c216808718af 0x63424584510982 0x2fcc5de4c598f3a))) (q (q (w 0x63422b842d010e 0x16225f9c2191816 0x78406d80d50a92 0x168c49a83e30dc2) (w 0xd5c1ad86f10dea 0x153c1c08671092e 0x225431289bd122e 0x10b422483c1052e)) (q (w 0x17e43038c59031a 0x152662c8bf3010e 0x2ef2338c16916f1 0x634216845308ae) (w 0x1e72370c9170702 0x10b4260845118ae 0x217a378c9170702 0x1ddc32584490522)))) (q (q (q (w 0x63437087850de2 0xb222a4c5490ede 0x1944485827f051a 0x1e7604780b28593) (w 0x1b8242fc0670201 0x22560c684530f22 0xac33182671399 0x874464823907c6)) (q (w 0x99e33e83c10d56 0x11440438c011676 0x15240c6842d0916 0xb9617288089193) (w 0xf8a485c10d036d 0x125c1ad86f501be 0x1b9a06fc42d177a 0x37c22e86ed04ce))) (q (q (w 0x37e1e086ab085a 0x63444a88c9010e 0x21c37042678a92 0x125e61385b888bb) (w 0x12f40c6845d01bd 0x37e2a4808704ce 0x2b52133c10d0d29 0xb942a4c0d103aa)) (q (w 0x63424286f10fce 0x37c22e881d0f5e 0x16943b340df904e 0x11760e68626831b) (w 0xb1a34ac3670659 0x1b864b4810d10fa 0x6da2a5c0150a95 0x5fa373c2851316))))))) (q (q (q (q (q (q (w 0x2f044e686f183c6 0x225624688268deb 0x290413b48c981be 0x2624174855f09d6) (w 0x9de2f683df11c2 0xa5414482670255 0x9dc12a84490536 0x35406d8299009a)) (q (w 0x34410c83c107fe 0x1afc36886af0f9e 0x31c24980870d32 0x99e06f84910bda) (w 0x504275c057027d 0x228e08688a2926b 0x24d645188511269 0x99c1f182cf05c9))) (q (q (w 0x228c09542678782 0x184c2ac87809317 0x6e44c589bd84e2 0x9dc22482551632) (w 0x36c14c83ff009a 0x8641e080d101aa 0x1b4435787cf0e6e 0x124c3b786990d7e)) (q (w 0x37c24885ed018e 0x99c3b782e504ce 0x163c042800e84cf 0x42c0db8b010e22) (w 0x4bc095810d021e 0x6e44de8a418e6e 0x9dc12a84491632 0xa644228043009a)))) (q (q (q (w 0x34406a80db05fe 0x1afc12b82e507fe 0x1b4434c87cf0d5e 0x17b40638267010e) (w 0x124c24882190782 0x85c044426781be 0x262c09382c106e6 0x28b213bc8a310a2)) (q (w 0x344144824b02a2 0x1afe32b871a86e7 0xdcc38dc08705c9 0x7543b243738432) (w 0xb943b2c77701a2 0xdcc3b787cf8f0a 0xdce13384851192 0x94c317829f092d))) (q (q (w 0x95c3e7449784a2 0x12141338373010e 0x86641388c90432 0x65a133c28b1305) (w 0xdce0b48b1110fa 0x26a23e7c21110a1 0x2116147828110fa 0xc2a464ca910d7d)) (q (w 0x260e0bf86930d96 0x262e06a80db0531 0x16924d4c57f0c69 0x7040b049bd8afe) (w 0x2b5614d8bba945b 0x1b2c2dc85170615 0x94c12886930c5e 0x1ab224bc493092e))))) (q (q (q (q (w 0x125c48b41d583aa 0xf04355821d01be 0x26fa06fc8270432 0x284c40182711776) (w 0xa6c3ee82570d7e 0x1d1c3198635091a 0x37c3b185410a8a 0x200a10cc0df0efa)) (q (w 0x30ac3ee4497937e 0x1d1c29f861108a6 0x250429746ad8a8a 0x1ab4430880b0892) (w 0x203c3be87630782 0x1df412b80df0432 0x2b8a10cc0df0ec6 0x37c2a185450782))) (q (q (w 0x8344b440df8432 0x14be42385288433 0x102356c2df0659 0x5ac020c50905aa) (w 0x71450b46bf85ea 0x250624289a490c3 0x24ca4d2cb470281 0xa245374b0182ca)) (q (w 0x6dc47682ac94df 0x1a60348662855b 0x1c725dec4a90e39 0x2e43974bf38962) (w 0x28160368a049817 0x6da4b9c57712e5 0x248c4a14c278ad2 0xab614982ac9247)))) (q (q (q (w 0x16e44cf824d106d 0x26f651589bc98af 0x16921a7c04d069d 0x1c40994c598376) (w 0xcfc17e832c8267 0x58c0db4c5d9566 0x317e122824b044e 0x84c5024c618526)) (q (w 0x318e3278800940b 0x139c33883250c75 0x31960bd851c8c77 0x155c6104c678af6) (w 0x119c23b80189843 0x31ae22484d698d3 0x18d2550c2ab1541 0x11c3374c6d83ce))) (q (q (w 0x31c60238b4098df 0x13620fec1fd0509 0x175c4624c7388f2 0x12e45f94c758b16) (w 0x31de59a833297e7 0x5263cc169183d 0x11d45e44c7b8622 0x15a4428447588ca)) (q (w 0x31fe31082c518fb 0x8c427d4845908a 0x32062ba852a8463 0x320e0b582f50a11) (w 0x1412642c5c91195 0xe041a74c878b7a 0xf041ff882704a6 0x32260bb8252869f)))))) (q (q (q (q (q (w 0x222a645c44907c1 0xf8a646c457089e 0xac1f14c8f89de 0x324e0f18a1e9923) (w 0x325e4218c9584a6 0x50264cc453180d 0x43c09446e18dc2 0x326e13a8c928253)) (q (w 0x20b4138899b1085 0x32760e08a1e9337 0x26b264fc25303c6 0xc045f54ca184ba) (w 0x5f45f24beb860a 0x328e17f8c8097cb 0x1fe611c8c910ff1 0x1f8a648c0910171))) (q (q (w 0x181c4348657091a 0x16341578664994b 0x9c409746658bae 0xbb452b861e994f) (w 0x17ec58e4a578ace 0x136c1db83b30e3a 0x1f8c23c87e3090a 0x32ae0e0854c9953)) (q (w 0xb1c5a3820d0dc1 0x27e42eb86430522 0x123440d86e18556 0x33a3a6c74d090a) (w 0x1f3c1624cad8b82 0x19243a887cf920a 0x1926413848d0522 0x209c2428c0d0c81)))) (q (q (q (w 0x1f3a606c5f90ba2 0x10a43a08caf8522 0x11441f04cb18bd2 0x32d6187852c9967) (w 0xa9265bc2ff07fd 0xa4442b45a18b42 0x18fc1cc89529973 0x71c428463f8bf2)) (q (w 0x2cea0e3c831058a 0x214416348319316 0x32ee14588c692a7 0x97444a8c0d0ed9) (w 0x9743a986550bc6 0x303632a89c30bc6 0x303432a89490bc5 0x2f9e44a8be69293))) (q (q (w 0x26b4606c25d0ec1 0x25242e98be70fb6 0x9743b349ad8caa 0x174444a876c97cf) (w 0x32ee32a8cba997b 0x2f9c32a86491979 0x37c4a489ad0a66 0x17a465889468c93)) (q (w 0x14cc5f386490caa 0x1d82324c0df135a 0x1d143f48c0d108a 0x211632a85d30b76) (w 0x94c317850d15c5 0x1d4c10e88271086 0xf0412c825d0eda 0x266c286c8450ba2))))) (q (q (q (q (w 0x37c4a486490caa 0x1d4c1458c7e908b 0x19542dd875f0e6a 0x26b665d8778928f) (w 0x2f9e32a8737195d 0x26b45f3828b110d 0x143442285c1128e 0x14364a480df0c92)) (q (w 0x6da0e6c1cd02e1 0x7fc25d40938126 0x140454285048c93 0xbd40b78504908b) (w 0x251e02e852c910f 0x2526457887d0329 0x1f624c9c58d1325 0x63a4d6c7e10a72))) (q (q (w 0x5a4580887d012e 0x2de2542c4e71622 0x1df2588c2f502d6 0x14b25f3c5b9043a) (w 0x1d34654452f8a5e 0x1d362868769104e 0x264a606c30f0a55 0x264e142828f054a)) (q (w 0x1d342868ca5104d 0x246c516882c8e9b 0x1e3c5428800945b 0x3743b24c7f84ae) (w 0x21fc27988748ecb 0x1a0c51644f381be 0x303c333887505c6 0x210c0e0829f053a)))) (q (q (q (w 0x1e04279882d1236 0x1e8c3e782571892 0x124c24688030ece 0x2f9a171c8270922) (w 0xb945f3c5450a86 0x32a61e08ca5810e 0x209c24684850eca 0x1d742a48808995f)) (q (w 0x258413345498ec6 0x99e12b80d11696 0xb943fb8a850fd5 0x21c2a4825704ce) (w 0xb8c29b8539195e 0x209c246848501be 0x1d0c62d850484cf 0x121439b876509e6))) (q (q (w 0xb8e0ab8151091a 0xb8c279c2571521 0x99e41382670e6a 0x14343a9825f1335) (w 0x143606e8ca885c7 0x205a2a4c4851846 0x181c2a485370dc2 0x99c413848501be)) (q (w 0x210a171c74d05c6 0x1526416891b193e 0xb8c3a38737043a 0x205a171c74d04ce) (w 0x14e456b82570e26 0x2e443b046e181be 0x1d7c2fc85370b42 0x31fa3b2c76d0ece)))))))))) (q (q (q (q (q (w 0x1c4c404c8170a6e 0x37c370876504ae 0x13cc39a46e1890a 0x209c13382e30dc2) (w 0x1f82133c2910e9a 0x1d3406f8539112a 0xb92171c2670cae 0x12343ae87dd119e)) (q (w 0x1fa2279c827010e 0x13ca370c7ef0a6e 0x99c32b8caf05c6 0x2024286878685c7) (w 0x1d3406f876d0ea2 0x99e17182670c9a 0x328a171c2ed11ad 0xed405a44f382ee))) (q (q (w 0xe961d284ca8a1b 0x2ea2389c5fd184d 0x25dc41d474d8ace 0x11d6566847509b2) (w 0x189a3b2c3670e75 0x1c4e14286230e26 0x24ca30fc7650c3d 0x30da22ec56908ba)) (q (w 0x20c1bb47658af2 0x159c17684810772 0x20ee20e89629013 0x2952467c5db14b1) (w 0x19444b548d786b6 0x1ec616987b09267 0x2b9a4b0c5371345 0x95c1b94963859e)))) (q (q (q (w 0x25ae12b8c2a86e7 0x2322143c257050d 0xa5463048c984ae 0x1afe03b86be852b) (w 0x1e824cdca9118bd 0x95c53747a185a2 0x295629f8c209347 0x2faa52cc53f187d)) (q (w 0x15043b242d185a2 0x23760bd88dc8ecb 0x29b2002c0050de9 0x4c49a46f5853a) (w 0x28f651e8bd2926b 0xd3a3d8c7b1177d 0xa5c446434f810e 0x13fc0e8836c94df))) (q (q (w 0x171c31285cd07e6 0x3b4125847f048a 0x2d34526436d852e 0x171e14588c889ff) (w 0xcb232ec5390cb9 0x127c5de48c98622 0x2a160e285a4949b 0x2b5e1db83b3001d)) (q (w 0xe7a4f2c9e510ed 0x4fa573c4b90b16 0x61c4af4b4b821e 0x2442864b4d862e) (w 0x2b9e1878ae68a1b 0x2002552c3b31549 0xfea5c8c7f50a6a 0x3c16e450f8a1e))))) (q (q (q (q (w 0x1b825d4c0150032 0x14e43a146e18f36 0x14dc3bd4bbd8e96 0x14dc3f04bbf8f02) (w 0x2fae24e8a9697a7 0x1d62610c3830f41 0x88411c4c2384ce 0x30ae2fd873a984f)) (q (w 0x30de234847b0a95 0x227607283d11139 0x1f7e242848d0fbd 0x215a61fc65515dd) (w 0x83c44c4c5b9326 0x234c2654c5f858e 0x31864b780b691a7 0x4ba63fc1eb0ccd))) (q (q (w 0x11d264fc07f01d6 0x6ec2d544758846 0x11ec38e4ca38386 0x97461f4caf88d2) (w 0x139c0b5893a987f 0x170c0ab826c9963 0x15d460989d884db 0x2d02479c8f317ae)) (q (w 0x21e434b4c138792 0x5fc5a0868d0792 0x8439581c104c2 0x94c07f875703c6) (w 0x21c10e887f1086 0x11d632b847490f3 0x2bec279c4f316a9 0x1ddc3ef8cbb91f2)))) (w 0x99c3b9850b08ea 0x8eb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19730841619),(3,25389877416323669033009156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,118761216065669),(26,120958896783493),(27,125355601207437),(30,7342691439533838475398),(32,76170776127303093832450181),(47,9076798002144061571207),(49,7305658333200229924999),(52,14647012041997536010246),(67,67),(73,837764099563708551),(75,1040433780048076967),(81,5435883867156147364742822828769284),(98,102266997989525),(99,563017029469773901),(102,1013431976714764493),(111,6980034645),(112,544994935452770340),(137,1126021967399051411),(138,9224227824150620029075),(140,129757741613093),(141,1153061706366836926),(148,120960977109132),(152,7674543675628275728520),(153,1040432680335081607),(164,30225580658762184805892100),(165,32040223829836485148057604),(166,218259904036963),(167,213861857525859),(175,1315079681447600132),(176,1315106069726666756),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(191,1324114368627269638),(196,95668787273862),(198,756665217786380336),(210,1806001728584532012),(214,16980476129),(216,636377351596137203326682284207),(217,1031445275444158597),(218,554003234286264358),(219,102266259734690),(227,77380587521250846815199394),(230,851279296895164548),(231,131401304367238),(234,139103322226836),(242,3355828239),(247,1153022671824634001),(248,140754602934483),(250,1121527164602957921),(251,113260906021007),(253,8302021206160155213958),(254,1139542110183596194),(256,1071961176664227985),(268,103915728478370),(271,68723436593188),(278,4685981958661636603942),(280,31435797993673398306627605),(286,121510330744944),(307,16979255381),(310,9445872501254350430382),(311,7969952820925654245509),(315,56826302698418751839305860),(321,1139514621721690274),(322,139100905914530),(323,1153061704487477410),(329,103915996954786),(330,828761848916811924),(332,1842008532686258180),(338,140200551743650),(340,69825297276990),(342,1148517422460141730),(344,4686036006804967432240),(348,2150158270771006118243477641109550),(353,563003284902903825),(356,1148541612387016866),(358,80273342496835),(360,262474421489161483201370275844),(362,16913375373),(363,887298196832829572),(364,896305396087570564),(365,950348591616016516),(366,124804368744580),(369,139103590695117),(370,477429394961874964),(371,1459212463857246212),(372,1459221259950268420),(382,1026937276964839556),(387,1468229559387799623),(388,1468220762757849094),(389,1468229558850871302),(399,120960977436820),(414,15053020595190753755202),(416,923326993851793540),(418,8707894651362471149736),(419,932334193106534532),(421,549493036447842323),(422,986377388634980484),(423,3763527650936929533956),(424,119860593524899),(426,4612176961917619044372),(437,972894631594926228),(438,139102516609205),(439,108313439240333),(441,1031423831812882568),(463,1071978770998018193),(466,436900846203306001),(469,4169432579004298559535),(472,1513271053555212304),(477,140754602655928),(485,14351972260597132320786),(499,1139548159779504309),(514,57181517570055),(518,999917878962077846),(520,1121523315976626344),(521,140202229817479),(523,468430992672546863),(536,441403896880578610),(544,103366442475687),(546,15101255815),(558,9445872502354264948909),(570,9335092931775525740596),(587,7181500464),(588,311992929939422362203222278210),(605,76775054650753708889129102),(626,1639378441399312433),(629,999903581216825479),(633,8522967770889374457895),(639,140754468642997),(646,113809185407112),(647,4095650118955552137298),(655,4169432579004164341805),(657,434214),(661,130857387475110),(663,9372054001961546399910),(670,508963938873499696),(675,9408979023552627589310),(676,567511832869642290),(677,119860593524904),(678,4575269945379467411500),(686,68726255427661),(689,13429788193594314162220),(690,13429788191944442740780),(695,138554371768492),(696,130307430383788),(697,138554371571884),(704,572024229798355023),(707,13503521126143398363182),(708,13503584176538181550126),(712,139654017630414),(713,139654017630382),(714,131407076245678),(715,139654017433774),(720,1148557008569884834),(739,139103321890985),(754,140754200223928),(763,15053110685878018891834),(769,9076816018191502762162),(770,1157562007659987028),(772,37782953708079925550268453),(779,141304357847136),(783,9445872513899271258321),(797,76171514154727767931265193),(798,572025878461669447),(799,9445881522749001294014),(801,1153061708313116862),(802,123709488226454),(804,628945781539800378498239291542),(814,455616643811156765432519368796),(815,122058542596243),(816,1769950938648330244),(817,1787965337157812228),(818,1153061709319823535),(819,1751958533056086060),(820,1823994134176776196),(821,68725181653069),(822,4685914399718014181426),(823,2435051291319650533380),(824,1040457421158785193),(825,3350793),(827,3318029),(828,120960709206164),(829,3318043),(830,3350811),(832,3318049),(834,3252517),(836,1842000837849948164),(837,3186983),(839,3252519),(840,3285287),(842,1067465824917815432),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(852,3350833),(853,47834259169287),(854,114362497957957),(856,3350845),(861,3350847),(862,68726724984891),(863,1135033011521355909),(864,3252549),(866,3187015),(868,3252551),(869,3318087),(871,508967238012477517),(872,14942340130748496445506),(873,14610298737421724516418),(874,14942268070955837972498),(875,14647120165776485146642),(876,14757823148216879308818),(877,3318097),(878,92368775725188),(879,3252585),(880,126459139006569),(881,3318109),(883,9335043388884110295188),(884,1013431976714739920),(885,80273342496875),(888,1324114369768120326),(889,1026900988382969956),(890,8523726907),(891,954843394345042004),(892,1134987379439861884),(893,1143994578694602878),(894,1643872141999194156),(899,80273342496880),(900,963850593599782998),(902,1035908187637710950),(903,1008886589873487968),(904,810728206269186100),(905,9445872502353861918882),(906,9335065928322052685958),(909,58279955439636),(910,1117012568181407864),(917,5838544903),(925,9445872513899271258316),(932,1013431976714739793),(934,1153060609606852813),(939,4026966036),(946,279808000370424893023302664236),(952,1035926878865449012),(959,3763487110841554223108),(965,1026919679208005684),(967,1144039658134380649),(969,1135032458745421929),(970,563003285440184388),(971,1026937271394050132),(972,138554371571901),(973,126451958227045),(974,792729751416569992),(975,4612235519711716900941),(976,32040297760945562395926534),(978,1747442840008957956),(980,1116972980930379896),(982,4612172464368527310884),(984,20771337617170997999964174930765987844),(990,1765480327390117934),(999,1153024871049273506),(1014,495455339820154960),(1020,2028451434957260068077355105665030),(1026,4612235519711112863829),(1028,139103590523025),(1030,1013429776953229424),(1032,104466155225230),(1039,1139548160517644476),(1040,5704687648),(1041,846777897163497605),(1042,69827377741886),(1043,6308946005),(1044,6912622599),(1045,46733271146546),(1046,5704745013),(1047,9408812373322977894598),(1048,262472608211103519599786893318),(1049,136903627808952),(1050,130857387319462),(1051,572025879736934462),(1052,1153061708313116883),(1053,127008694296791),(1054,6308945971),(1055,120958896734355),(1056,1130524467246309524),(1057,507957),(1058,76473007717332334281031812),(1059,139654017376430),(1060,972894631594459269),(1061,972894631594729605),(1062,1121531561642467497),(1063,141303955292256),(1064,12819202210),(1065,495453140528439366),(1066,977380083239649332),(1067,140204712886460),(1068,141303955308668),(1069,140754200232105),(1070,12950091770787864870978),(1071,2147622919),(1072,4021867623168180912174),(1073,140202833838296),(1074,4464621033075656753200),(1075,1121515068901204103),(1076,141295700902008),(1077,1108012517094514854),(1078,1040450275608510614),(1079,69827377872990),(1080,69826371108947),(1081,990910679573217485),(1082,47834460618772),(1083,1153061709319864508),(1084,56080931921940),(1085,122060287959175),(1086,102266461036706),(1087,3557064724),(1088,990910679573176468),(1089,5132068656567198261872026636910624),(1090,136905774579798),(1091,125909249466501),(1092,4686017992406457778224),(1093,262470492037476332793191841836),(1094,103366442524819),(1095,959370087072440467),(1096,968383332164452484),(1097,139104932790456),(1098,69825498636373),(1099,130307430383781),(1100,77380587498732848208527522),(1101,572019281996005438),(1102,139102718173331),(1103,9076816019291618558130),(1104,9076798001593970114695),(1105,6936804528615570292891),(1106,1108004270019068039),(1107,118761551667347),(1108,4686036006804967432272),(1109,69219120699700039325655188),(1110,1153058410314768553),(1111,101166412488840),(1112,69825498669118),(1113,9224385468831423414426),(1114,46733808074805),(1115,140204444418232),(1116,1040432680804884615),(1117,508966138500735047),(1118,118761551667348),(1119,125909249728676),(1120,45633759518740),(1121,936845491127328910),(1122,9408979023553500029150),(1123,77380587620352029118365877),(1124,936862535100989575),(1125,1135033015347019972),(1126,4026966052),(1127,130857387729111),(1128,563007134804353069),(1129,4685909895568966672416),(1130,16980336855),(1131,418872699906048006),(1132,1139536614974398628),(1133,9335160511064610136211),(1134,57181517258799),(1135,4161183782),(1136,69827377856604),(1137,1144031964371361887),(1138,140754200354985),(1139,972894631594008597),(1140,50583239802933),(1141,136903560470614),(1142,1148555905367113890),(1143,123315119627687931564097602),(1144,140754200477909),(1145,127002116546622),(1146,14965989446),(1147,1148553160883421371),(1148,69825498636358),(1149,136905708183736),(1150,136903761657940),(1151,32040297616812779986280454),(1152,1153058409308029012),(1153,563017029805252677),(1154,140749837828258),(1155,17181909207),(1156,508960090515308561),(1157,95669055668379),(1158,8449626689443103457372),(1159,5839044646),(1160,414377898519330836),(1161,68726054076475),(1162,572019281391763503),(1163,5839167558),(1164,120958897053836),(1165,5704687652),(1166,136901614272564),(1167,563009333223923732),(1168,68726725247027),(1169,37783101313563761207640132),(1170,1130506872711053460),(1171,1126021967399051474),(1172,140202498285778),(1173,1031448573240516772),(1174,46732801359908),(1175,1126004373065261234),(1176,69825297096763),(1177,140204511772897),(1178,8191201146623600435335),(1179,1121523315103932585),(1180,104465954111549),(1181,1031448573777313925),(1182,122055791108238),(1183,29139205685253),(1184,9408965512751395758175),(1185,563017031214735452),(1186,563017031214342189),(1187,9076838540037124710535),(1188,837770697103425672),(1189,123709823836368),(1190,1031448573240713380),(1191,125909249663140),(1192,972891881876004997),(1193,1153024870512427170),(1194,314470321470415540720478142508),(1195,495453140528291910),(1196,495453140528324678),(1197,563003286044188704),(1198,572024230469492830),(1199,1121523316177813670),(1200,4686017992406793510960),(1201,3689691126247949647876),(1202,9076770979995400183955),(1203,103915996954748),(1204,12685000866),(1205,1148541612185690274),(1206,55617266090229096470249509),(1207,102266460979345),(1208,103366442483775),(1209,4686026999605779816518),(1210,1153045214430691533),(1211,1153060607929024717),(1212,1153045214162247888),(1213,1153045214162190541),(1214,563017031214735420),(1215,136904701575352),(1216,1153024871049216145),(1217,3763487110843433541638),(1218,120958427021460),(1219,1108012517093335079),(1220,69827377725500),(1221,1842018981268070406),(1222,1035944471051493460),(1223,1108012517093875847),(1224,1022420481855627428),(1225,1148557008704086178),(1226,8781690634858913120422),(1227,9408852906269715513494),(1228,127008761372838),(1229,6936804533563708219540),(1230,114361021636743),(1231,495453140528439334),(1232,1040450275138142343),(1233,99517145038996),(1234,1076486769678467226),(1235,5131994380165357688429141639807056),(1236,572024230469156911),(1237,9335065929974743187604),(1238,1026943868463816800),(1239,972891881875767367),(1240,123314603042287727034376258),(1241,77380661402821424854696098),(1242,69826371133531),(1243,8275537589216073184804686313168962),(1244,4169459613798752714829),(1245,69823657410009289765077124),(1246,4686022496006420889647),(1247,62129588469808),(1248,968371786755506323),(1249,140754200477877),(1250,14429888659),(1251,1116994974048518160),(1252,307042076661112988414421516332),(1253,125908847091925),(1254,507923),(1255,53332421550148),(1256,572010485097603104),(1257,1153061707440685264),(1258,9372085538152712339582),(1259,130307430523052),(1260,5839044670),(1261,999903580948406407),(1262,17114833111),(1263,120960709206197),(1264,9076798003793396162710),(1265,990910679573217461),(1266,9445881522749269713084),(1267,1148536666665402575),(1268,1139529467276443853),(1269,1117015317564457080),(1270,572019282063188035),(1271,572019281996062790),(1272,936845489248206981),(1273,8523227183),(1274,1144034165945630846),(1275,114361021636741),(1276,1148557009710989502),(1277,1067415241476603984),(1278,140754602655920),(1279,932341889620869256),(1280,981896880765149317),(1281,792728651904958600),(1282,95119098388615),(1283,508960089911697440),(1284,62129588469840),(1285,4685981960860727042128),(1286,4612231016111485501508),(1287,8412688191693260423366),(1288,563003285440167968),(1289,16912310332),(1290,572025879736918076),(1291,3910984495093021786156),(1292,37783470239414393355223084),(1293,37783101295547713162223652),(1294,2150158270771006118243477641134124),(1295,4649056922774018572332),(1296,990910679573217301),(1297,8389484636),(1298,68725651243067),(1299,9150521906049252991096),(1300,1117010915222388856),(1301,69827176046639),(1302,1315106072478261252),(1303,69825296998447),(1304,1031445275444158612),(1305,307042983687519092713074475052),(1306,1040453574210543826),(1307,1121523315238346888),(1308,3099395315889445421062),(1309,1108007568553975958),(1310,18777455061154226417482989511427604516),(1311,401455),(1312,38385920998683330909725752282154319924),(1313,68725651152941),(1314,3837386691975785865248),(1315,486445941273698372),(1316,468429892825489444),(1317,20605184100368234123130393486312914948),(1318,1117016417612955768),(1319,141304223744096),(1320,8523702366),(1321,141295700902000),(1322,309519165997544756919495245870),(1323,1153060608197492941),(1324,279807395833728110513388732462),(1325,990910129817288852),(1326,572024229395554336),(1327,1026940575633997924),(1328,4501496501875354517541),(1329,4612172464368527114300),(1330,108312969494662),(1331,127008023158934),(1332,990909030104334517),(1333,8449559153044570308740),(1334,69826370846779),(1335,139100570427539),(1336,8154397726069541183630),(1337,8043748802220791185540),(1338,1153046311928823977),(1339,12064648055249806393410),(1340,981902380337037398),(1341,9408947493957323702462),(1342,9076798001594171441302),(1343,6530692399777882890320),(1344,1139547059999326328),(1345,74961370777932934717407352),(1346,4169459613796068098093),(1347,127008492937429),(1348,1040450275608494216),(1349,122408425186410819356295234),(1350,119688342092277903713206338),(1351,1121517267924459668),(1352,103366442524835),(1353,101167217803412),(1354,12349513891),(1355,119860593524848),(1356,68726725247067),(1357,120409140920460),(1358,1108004270019068111),(1359,9076838540037124849798),(1360,140204511797470),(1361,77380661420849021262217422),(1362,123709823844559),(1363,972890232742617221),(1364,2576128492272047038839695990079494),(1365,139654017433777),(1366,38388006967750141496008737),(1367,990904630581035153),(1368,792713258406576263),(1369,139654017458350),(1370,114905475416096),(1371,9335065929974743187652),(1372,7010609527006506008721),(1373,2150190453584585924434242635448324),(1374,807170154911494033511581073447),(1375,468430992672694351),(1376,936845489248256133),(1377,1148538315999994054),(1378,55531511914501),(1379,68010194880076613185478804),(1380,140754200207544),(1381,1153045214564909263),(1382,140752589619407),(1383,572025879736934494),(1384,140749837713553),(1385,9335065929974743072916),(1386,103366441558065),(1387,123709689569413),(1388,125355600846953),(1389,121502545084448),(1390,855780146803818641),(1391,1139547611432943800),(1392,4169450606599229276177),(1393,67076786634805),(1394,108864805601361),(1395,140203236384913),(1396,92367097765991),(1397,126455112474729),(1398,141304224088190),(1399,140754200355000),(1400,99517077823622),(1401,7231862348606625349765),(1402,17114833109),(1403,1121527164602982497),(1404,572019281391935567),(1405,6308945958),(1406,136905708200105),(1407,123709689569415),(1408,1139536614974136489),(1409,123709823836367),(1410,1031445275444158674),(1411,1031448024491663570),(1412,508966138433806372),(1413,69827377872958),(1414,52232909922324),(1415,981901280825409620),(1416,127008962322565),(1417,15053034108739421585474),(1418,1139529467276443844),(1419,990910679573217413),(1420,314468809833471633322033012780),(1421,1153058410315129045),(1422,140754468946140),(1423,1153061708313141438),(1424,990910679572709523),(1425,1153045214564884688),(1426,120960776315013),(1427,549493036112404519),(1428,136348636741648),(1429,6308945982),(1430,1139532209276231701),(1431,1121531561575358633),(1432,563017029805056045),(1433,1013431976714764433),(1434,1116972981131706488),(1435,140203236540623),(1436,1013428677710069965),(1437,123314344747336099095494722),(1438,130857387704535),(1439,9445881514501254799550),(1440,30830043577577798159613956),(1441,563000534513369133),(1442,1031443076219551892),(1443,16040902799),(1444,140754468831452),(1445,122060489080982),(1446,1121523316177625223),(1447,127008962683044),(1448,129757741752484),(1449,47834259144711),(1450,69826371108951),(1451,1121499673456427141),(1452,1121499673456427156),(1453,140754200355032),(1454,140204444664024),(1455,67623992074276),(1456,1067478470777864340),(1457,125908511531156),(1458,136903694934200),(1459,76775866384068991396659335),(1460,140204444541144),(1461,9372022468515938549896),(1462,129757741859029),(1463,1031443076219043987),(1464,139102651064525),(1465,62128917299217),(1466,972894631460708550),(1467,1007678),(1468,127008962543780),(1469,118761685901447),(1470,125908377297060),(1471,2150158273189152981948456065581074),(1472,1040429932092973222),(1473,16711868600),(1474,136904701567160),(1475,631423777755100336306609701014),(1476,16711950520),(1477,572025879535558743),(1478,17114800309),(1479,563003285574426644),(1480,9371981942711529709673),(1481,1031445275242807444),(1482,1108012517094137991),(1483,17114800344),(1484,17114800341),(1485,1031448573509214404),(1486,828755251309977736),(1487,32040223973969267557703684),(1488,1130524467044843668),(1489,1153045214430691535),(1490,2515281262251981731508037960171586),(1491,122609573044256),(1492,124809201172684),(1493,454892702778163205),(1494,5839044627),(1495,21104030014093391959346481739516624959),(1496,4094124070),(1497,32040223973969267557703701),(1498,140204713017564),(1499,6308978775),(1500,6510305367),(1501,104466222612529),(1502,125355265302633),(1503,1035926878462746676),(1504,311315),(1505,563017029335531597),(1506,563012082741321764),(1507,1148555359436914863),(1508,981897982156111924),(1509,53332421533776),(1510,508963937866604583),(1511,20605326119329653072614739004164243522),(1512,999917878961578119),(1513,1008872844031746144),(1514,69826371084375),(1515,8523726910),(1516,69825297104934),(1517,2576128491667288936085707345477676),(1518,1022438075987951764),(1519,53332622811168),(1520,12876304794493026664514),(1521,7896165820435117408342),(1522,2150190453584585906418744278794244),(1523,12080472146),(1524,1008926177124515936),(1525,9408852910117402280048),(1526,60480119693350),(1527,69825901010991),(1528,9408979013656687059092),(1529,1148554259388268664),(1530,262472305979671137239970709570),(1531,247607957346947703477347958790),(1532,140753394712749),(1533,2576175536713549185944262510354485),(1534,4686022496006420889679),(1535,1040455773166313607),(1536,119687567288493311217205314),(1537,1135026966690889852),(1538,121501739794500),(1539,50583374045237),(1540,563003285440184340),(1541,74961075454353280875823120),(1542,130857387548838),(1543,2150173131189928839054456693186604),(1544,9999654948),(1545,252566065213250973366547955716),(1546,139105000063196),(1547,4169459613797343174701),(1548,5704687624),(1549,468429893160902701),(1550,68726725238869),(1551,1112492474403037348),(1552,33551602663466231138934790),(1553,139102449369175),(1554,69826438225958),(1555,29139474219027),(1556,1135006070466060309),(1557,9445872501804106473676),(1558,53332488618001),(1559,1008905279020638229),(1560,62128917282833),(1561,81919992356949),(1562,936828446616649861),(1563,1139532216055480488),(1564,572010485164728400),(1565,69827377856572),(1566,4686036006804967399511),(1567,139104932913321),(1568,2150190453584585937947240675246101),(1569,123709488275664),(1570,468430992873914404),(1571,1013431976714739857),(1572,98963563388949),(1573,1026919677798555669),(1574,68726725271643),(1575,1010196855158174857030877593632),(1576,68726724976693),(1577,76473782489603824013181073),(1578,1153061707239112815),(1579,21104030036377521739939958046908498002),(1580,4169459615997977010213),(1581,1148557008704340130),(1582,5152323843582896769329105611063428),(1583,77380587498733948458254481),(1584,7674683293264038183052),(1585,1157562008867946598),(1586,495453140528414767),(1587,508963939410526255),(1588,123709890871443),(1589,1013431976446263389),(1590,572024227046481959),(1591,2435145868011806728196),(1592,30830043577577798159638532),(1593,1153060607929073880),(1594,9408979015306290381007),(1595,74961370746403335789641848),(1596,9113723000093628866729),(1597,119860459266183),(1598,1139541013222121634),(1599,14352066847183013888044),(1600,127006881923183),(1601,129757741392005),(1602,1135033014340387012),(1603,135805055565988),(1604,1368114),(1605,121501739794452),(1606,2535563671855448907461402672087084),(1607,3726688205987186515988),(1608,936862533758886024),(1609,4649056922774018555943),(1610,4649056922774018605100),(1611,4649056921673970106412),(1612,563003285574426677),(1613,38085775481295445602770983),(1614,4649056922774018572325),(1615,990909028627521669),(1616,140754200305833),(1617,508963937866588197),(1618,810695767387422740),(1619,120956212314173),(1620,98961885667348),(1621,4575269945379467411493),(1622,9113637413006729183379),(1623,9335169515514951745656),(1624,1040457422299537541),(1625,436895898602676244),(1626,1108012517094449318),(1627,13355376722),(1628,17114833116),(1629,1040401339421278295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c458385c51639 0x39438847df8cae 0x142c43c8474963b 0x2f24155863e997b) (w 0x175c62d846908f6 0x1cdc65e87870c9a 0x142c13388790ee6 0x20fe072883e98b7)) (q (w 0x304a65ec0e50f51 0x2cac57d83fd053e 0x123465d4c13810e 0x32fe57a881a9977) (w 0x94c660c04d0801 0x28c62118a309987 0xd4400a801905ad 0x249a17bc2fb05ee))) (q (q (w 0x331623f85fb079e 0xfcc41f82f30e1d 0x7543da829108fe 0xefc47c8401090a) (w 0x2d0402186ab009a 0x874129808704ce 0x3640688843053e 0x316c28581d581a6)) (q (w 0x2bec6608c128e1f 0x11d638784749827 0x99c61f86551201 0xacc46188508e1f) (w 0x24061538c5e8567 0x1bec1df82f307e5 0x20fc5a080430d56 0x78c148847f0f5e)))) (q (q (q (w 0x142c421821d04a6 0x34c06c847501a2 0x27e2660caf518b6 0x78c5a08cc3090a) (w 0x87442182530536 0x33043c487c50bae 0x36423a850b04ce 0x292a660cc5b01a6)) (q (w 0x11ec5e44cc786f6 0x99c57a87729993 0x11d666084750f0e 0x2eda664c4691991) (w 0xf241fe4ccb8922 0x333e04580b4999b 0x33461b1838f0029 0x334e23483cf07d9))) (q (q (w 0x55c1a883cf0b9d 0x32242964cd582aa 0x33662fd8a9699af 0xcc266dc5c507d9) (w 0x1a3c3824cdd80a6 0x11c42118ba28e0b 0xa2c12b8c7899bf 0x336666c873a98f3)) (q (w 0x14c24eac9d50e75 0x61e2c781870632 0x27644ac829b18a9 0x13561d984d48633) (w 0x54670c35105b5 0x22740d985c50e9a 0x6ce23882f7156e 0x50a3a6c4a718e9))))) (q (q (q (q (w 0x23d418c405b80b6 0x227627f87528633 0xdc42b881cb13f9 0x11d247ac87710ae) (w 0x17ac4ae876109fe 0x238c3b687670c46 0x23d623f83f711ea 0x23d255bcbf90ae1)) (q (w 0x12e462a48f58522 0x2ba44fe82030b4a 0x30dc31f85d70ec2 0x168443b88570a9e) (w 0x215e39a87670eda 0x215a27fc4ff0f0d 0x1d8242bc8f50522 0x2e4c4ae80d118b6))) (q (q (w 0x112431185c50bd6 0x2274246822f0992 0xa4442b88f50ece 0x11fc480871290af) (w 0x21de66d86228e27 0x1cd40a287130e2d 0x22760c380148e27 0x215c148871311e9)) (q (w 0x215e54887368e27 0x1d7247ac311065d 0x15dc5aa47138e26 0xdc492881e9203) (w 0x11d4076812f16c2 0x11fc14889010ec2 0x19343b688e30ece 0xde25e871307ee)))) (q (q (q (w 0x24964fb899d0db9 0x2fc24cecbb71749 0x2802548c47f01da 0x2f8422f4a018772) (w 0x11fc5b0881e88bf 0x2d86528880e903f 0x234c264899d0995 0x1d8c3aa82670c0e)) (q (w 0xfdc32688e30eda 0x238c5ef84bd0e26 0x12f438983f70c9a 0x18cc0f5858691a7) (w 0x26762d782a90b0f 0x2e961dc83b50a95 0x2ede1dc83b513e9 0x11fc1f983bf07f9))) (q (q (w 0x12f4576871297c3 0x11d4480876095db 0x2bb41788be101da 0x2322576c0370ece) (w 0x327c4fa86fb00de 0x1ccc41f8bb71012 0x51423f8291198a 0xbc45768485091a)) (q (w 0xdc25e87130c9a 0x15dc5ea403791a6 0x14fc2a087ec8e27 0x232617f8cd68fdb) (w 0x234e2d1835f08bd 0x27d606c80d30531 0x1aec15082610eae 0xed464846bb810e)))))) (q (q (q (q (q (w 0x234e46984cc95db 0x11fc07682971155 0x2f7c1e38cc6852f 0x10041fe84cb0992) (w 0x145427b48ab96c2 0x234c5fb835b1626 0xea40cd8261099a 0x1acc3698a530542)) (q (w 0x198c14c82c703c6 0x21f4129829b0cc2 0x200410e884301a6 0x4ac23a8787021a) (w 0x1d4423f82911346 0x12342458487101e 0x344395801f1156 0x99c30380fd0202))) (q (q (w 0x145657a8087006e 0x14643bf80d910f1 0x205a455c04d0706 0x100466688ab16aa) (w 0x181c52984fe91a7 0x2674382817e89ff 0x13fc5aa83830a32 0x100402683fd11a6)) (q (w 0x168c1af833c89ff 0x20044d88301098e 0x22ac23a8b550d76 0xf1c0268087045e) (w 0x2cac0f1840107fa 0x1aee5b08ccd15f6 0x1e1c382c0ed1345 0x1b2c34948ab8ea2)))) (q (q (q (w 0x2be44ae898294a7 0x16bc27f86bb1156 0x10041fe81e3009a 0x2bd401b8b2b15f6) (w 0x22c5db80b889ff 0x85c64f86fb00da 0xa4423f883f198a 0x13fc242848d0e66)) (q (w 0x2bd401b8515028a 0x1456178832c89ff 0x1aee2d983f90a35 0x2d3a455c25706d9) (w 0x234c57d498382d2 0x2efc24684ff0a6e 0x11d427f8537102e 0x75440048d395ea))) (q (q (w 0x2bd4469877b10f2 0xa5c37048d388ea 0x1e3e65d878e96c3 0x10024c1c98316c1) (w 0x234a5dbcafb0a26 0x234e27f803716c2 0x13fc23a8a910f1d 0x260c23a478f91a6)) (q (w 0x13fc01b88d30f1e 0xf1c2878bd4806f 0x13245ef845e89ff 0x1e3e00782da8a1f) (w 0x234e0a88157117d 0x260e5a7816908e9 0x1362548c0370eb9 0x2bd43b68901090a))))) (q (q (q (q (w 0x1d7432b84710ece 0xdc3ae8423006e 0x2f7e1e7892896c3 0x15619980550651) (w 0x168a5b0cb610ec1 0xfe43364be1875a 0x1f9c48089ef0cdb 0xdc10e884315ea)) (q (w 0x18bc5934bf189c6 0x2f5c4cf83f9164f 0xfe62bb890113de 0x2fc43bb82870fce) (w 0x2d8427180370e82 0x1b8401b87d90fc2 0x2c9e5938bd697e3 0x138c5f883f9149d))) (q (q (w 0x1b8401b87d90fc2 0x121448089d487f3 0x25dc26c8ba319b2 0x195c2118af508e2) (w 0x6ec4b043f987f2 0x2756182840092ef 0x19b2527cb7d160d 0x15dc4ac8b550a2e)) (q (w 0x8741298af50fce 0xdc3f080371086 0x19b414b87768cdb 0x1f7c01b8bd3006e) (w 0x19b63188400852f 0xfe23efc9d912b2 0x2faa14bcb61052e 0x75443c43f9894e)))) (q (q (q (w 0x7542e3877a83ab 0x1f6c5b08af51002 0xb0201bc297006e 0x22ac23a41d5842e) (w 0xda14bc0371522 0x16fc5ca48ab88ea 0x225c1244a918b92 0x227414148978c4a)) (q (w 0xf3c17588970e2a 0x16fc2e285cd0b92 0x108c23889ab15a6 0x22ac01b80ed0e6a) (w 0x32d466a4283852e 0x2a44175871502a6 0x2b4c2df85c50b92 0xa0c07684231356))) (q (q (w 0xa0e14b80371156 0xb6c57f83170651 0x2b1c5838cd301ce 0x5bc14b84710846) (w 0x14044c185691156 0x139c5a782f102a2 0x18da01bc0370506 0x102a141c5f5053a)) (q (w 0x185214bc4a3083a 0x23041f0471588a6 0x22760bd899e912f 0x14a429380610311) (w 0x16ec2e0892e8313 0x23062de88ca9157 0x1efa232c46509b1 0x176449949838a6e))))))) (q (q (q (q (q (q (w 0x5540ab85ce9267 0xa3e147862682ab 0x26ae3b982670ee9 0x1bda548c0370eb1) (w 0x102a563c03704ce 0x128426a4ad3861a 0x2d86133875a89ab 0x2b4e250841d15a5)) (q (w 0x2df620e84a11595 0x1cf25b0cb610eb1 0x99c5874b9584ce 0x17644624bd394f2) (w 0x119624d8464918b 0x31ca14bc5d9052d 0x195c20e8beb894a 0x123c2be863897e3))) (q (q (w 0x2f7e2358bde97f3 0x31562ac855117ed 0x7e080801f01f9 0xc160be8305121d) (w 0x151e2ec84a30a8d 0x4562fe82810229 0xa0617b846f07d9 0xbde2e085cd0815)) (q (w 0x243e16c82db0815 0x184262dc25d0db9 0x2b6250cc6191432 0x1c042b24c7385da) (w 0xea44dc45658d42 0x17c42f78a548e03 0x26e63b285a28bdf 0x1ed263ac48510dd)))) (q (q (q (w 0x2c3a648c267006e 0x14b265ac0dd11aa 0x3316189815302ae 0x26aa663c73f0bb6) (w 0x1a6a66ac775006e 0x22ec0dd83090d92 0x265266bcb0912c2 0x1b724cac15702a6)) (q (w 0x3366009800d002e 0x2fd20aac3cd02a9 0x17e40aa4cdb86be 0x217642e849482ab) (w 0x2652462c4a31189 0x112430c49958626 0x338e16f84f507ea 0x552672c4b506a1))) (q (q (w 0x54446c41558bb2 0x11dc06648d982ae 0xe5c1ce8b86819b 0xf821cbc1430bb2) (w 0x9e25c3c0d7078a 0x12bc6724ce78d62 0x11bc1d9835099cb 0x33a626c84dd08c6)) (q (w 0xd444bac46f12e9 0x194467484a7093a 0x55c0a8894e99d3 0x5440d485030ae6) (w 0x1a94104494f82ae 0x784676c69719d7 0x9cc2d585a319df 0x210c3884cf18aa2))))) (q (q (q (q (w 0x26541cc8a8699e7 0x12242a98a4a932b 0x132c26685a30de6 0x51446980fd003e) (w 0x2fb400d817d075e 0x14dc2bb8ce5073e 0xc344ca870d0b26 0x1d1c39c81af06f2)) (q (w 0x5543a88b710c0e 0x5c0068ac70e12 0x1d5c38841558026 0x15c4312827112ce) (w 0x17ec33c89cb01a2 0x2dc40aa835108d2 0x1c2430381af0352 0x5c00687a9158e))) (q (q (w 0x235438441558026 0x4c00b800d158e 0x1d1c39c8aa88353 0x16a40a2820892cf) (w 0x1a5c1d18a450d4a 0x1ce466b855514b2 0x105c2fa85f30e8e 0x16b428d804d1136)) (q (w 0x14dc11685770c66 0x1b4c4c58cb29137 0xde418486c90d9a 0x226c3a188d906a2) (w 0x16bc2f9851b009a 0x1ce4319822d0b5a 0x5c0098ac70e8e 0x6a42bb8537001a)))) (q (q (q (w 0x5145038bce9137 0xc341cf801b075e 0x5c3a188d906a2 0x181c39c8013001a) (w 0x267c026896686a3 0x123c1a889ef0e02 0x6a444d84850912 0x6bc3a885930aee)) (q (w 0x5c0068ac70e12 0x6a629b850b0026 0x14721a8ca770611 0x27740d44593957a) (w 0x5c0068ac70e12 0x331c3a241a98026 0x2b1c0aa873d0352 0x4c00b800d0f52))) (q (q (w 0x1cd412b8a9282ab 0x6a639b80d102a2 0x1b0439f8c0107f9 0xfd444dc2e70832) (w 0x112422a82df0b66 0x1ce43d684fd09f2 0x5c00686f70e8e 0x115444d48d98026)) (q (w 0x25f430c8ce30b5e 0x1bdc46c823314c6 0x15440d480dd01b2 0x1d3c3a387390a72) (w 0x5c00687a902aa 0x2a620d4c0d10026 0x253c3a1489b889a 0x8da0aac1550352)))))) (q (q (q (q (q (w 0x6420d4c5b10c1a 0x54c0a8801b042e 0x33640098017001a 0x51407e460d80ca) (w 0x3fc0aa860d11b3 0xa245ac415582aa 0x259e2ea85e08c1b 0x1cf413389070e11)) (q (w 0x109c5ca4995917e 0x9742f285e90e7e 0x5c4ca4a638caa 0x55c0a88013001a) (w 0x5c53186dc932b 0x2a52531c013001a 0x51407d4a7784b2 0x1e439e801b01ba))) (q (q (w 0x9740c98ac900ca 0x4c00680170e6a 0x1d1207dc15302a2 0x1bdc2138acf12fe) (w 0x4c006801701be 0x1d4412e848d02aa 0x1cf2549c1550c9e 0x20cc1d781451422)) (q (w 0x2a4c03c87090036 0x3ec66c825d0326 0x298c3a78a770e22 0x544009800d002e) (w 0x265207dc15502a6 0x22da419c94f0caa 0x14b445788470642 0x1cd42e981f504ba)))) (q (q (q (w 0x20cc37985330e8a 0x3400b815501f6 0x6bc0ab81530026 0x55632c8ca081f7) (w 0x4c00680170dba 0x1b72190c0fb0e82 0x253c5de483384ae 0x253e23184d8915f)) (q (w 0x215a283c2f10a0d 0x3411782891066 0x1d1242bc013002e 0x55c0a985371332) (w 0x5c00683210f52 0x1b8c22c41538026 0xc8445787a88dc7 0x22be0098017001a))) (q (q (w 0x184c3a1854f0a0d 0x17b40ab815112fa 0x37c37b874f0ea2 0xc843d48ac7115e) (w 0x5460098017001a 0x304c5ed86310f3d 0x210c43c829f01b2 0x1d442f687470e72)) (q (w 0x22bc0a8827304ea 0x2b1c3a788570e22 0x5c00983210f52 0x1d244324507801a) (w 0x1e7c2428bdb1456 0x11cc2838577159e 0x1bdc0a8827504e6 0x1d442f688af01be))))) (q (q (q (q (w 0x3ec3a087470e72 0x2b1c3a788570e22 0x5c00683210f52 0x108c67441518026) (w 0x1d0e32889d28a0f 0x54407d85070e81 0x141e06e887882a3 0x1cf43a4c0df0a6e)) (q (w 0x1c4419087a902a2 0x5c006801310ae 0x1c242ec8cc482a3 0x4c00b800d02a2) (w 0x190c5be85948643 0x194425181af0556 0x54438480fb0e82 0xc840098017001a))) (q (q (w 0xc865fe8bfa835f 0x1d1c39c85511286 0x1c240a988570e22 0x4c00b800d02a2) (w 0x16560d787510bda 0x1d1c39c860f0641 0x1c240a988570e22 0x4c00b800d02a2)) (q (w 0xc860d787510bda 0x524129804701fd 0xf841f283c50056 0x246c06e85950642) (w 0x251410e8739105a 0x215c38887510bda 0x4c00b800d035e 0x11cc1e68b068293)))) (q (q (q (w 0x5c00681510e12 0xc8607d87410026 0x168c2bb8a870e89 0x129419086f30aa2) (w 0x52437b8c430742 0x54c3a880fb0e82 0x5c00681510e12 0x1d3a0a4c1af0026)) (q (w 0x3ec3a0814917e2 0x5c00681510e12 0x329c309400d8026 0x1c32009c54f05aa) (w 0x15d42bb81770a62 0xb6416e8bd704aa 0xb6414b4017801a 0xcaa07dc00d05b6))) (q (q (w 0x2f5a0a4c40b174e 0x16cc1ef41518aee 0x1b2c0a9c35d0b26 0x21940df869f1632) (w 0x14dc14f829d0b46 0xa2445541af8aee 0x3740dc8711036e 0xea426180fd1116)) (q (w 0x6c0a1808f035e 0xfdc16686eb1862 0x1024242829b001a 0x1bdc24784890e1a) (w 0x176c14e829f0832 0x222a16ac5d50f52 0x11442d18865037e 0x106437b82d5097e)))))))) (q (q (q (q (q (q (q (w 0xb343758489091e 0x14dc2bb829f053a 0x17543d485db0e1a 0x35406d866885ab) (w 0xb5420e8be88643 0x341a0834d068e 0xb6416b832e85ab 0x3743884409801a)) (q (w 0x3441f886f71346 0x1b74204806501fe 0xb5400682db05ae 0x21940a28cea85ab) (w 0x15541d18a450d2e 0x153c28086f314b2 0xb5c16686eb05ba 0xd42204c537001a))) (q (q (w 0x10242d188bb0752 0x17cc5f8851b17d2 0x25740be86f90b5a 0xb34375822d159e) (w 0x14dc14f829d07ee 0x1c342bb85d50f52 0xd1c1a682d50bb6 0x165a16ac00d0682)) (q (w 0xd46296852703f2 0xb641a3862905aa 0x102a2cac2dd001a 0x2fc420e86f918ea) (w 0x3416d82d90e13 0x1654386857705aa 0x123c0df8b188e73 0x168c432842d06be)))) (q (q (q (w 0x15dc29b8c311212 0x1c723a0c3af028a 0x7bc00d87410bca 0x1c3416686eb04ae) (w 0xd1c39c8be90b2a 0x1b74006834d0682 0x1d164198ab883df 0x196c00d828b0bfa)) (q (w 0xb3437585dd0e82 0x1654386829b0c52 0xd041a3873917d2 0x1d1e0f7800d069a) (w 0x108442bc2590bcd 0xb742e787470e3a 0xd041a382d505b6 0x179a2e7c00d069a))) (q (q (w 0x1d1e12c842105aa 0x1d0414587450035 0x89c3a387a90cb6 0xb3437581ef0b9e) (w 0x1654386829b0c52 0xd041a3873917d2 0x2c620f7c00d069a 0x1e7c2c085cf8912)) (q (w 0x1bac2f6894510de 0x7bc3888577059a 0x1d162ca870d0a6e 0x1b4c3a3c6c90b25) (w 0x1d143848be8915f 0xd341a382db05b2 0x15dc16a800d0682 0x6ba384c5950e1a))))) (q (q (q (q (w 0x1bdc41084c30982 0x1bac244848f0832 0x7bc38883f7059a 0x1ce45f485950e1a) (w 0x243c1a68341068e 0xf823a2c00d05aa 0x32d42d18821098a 0x15dc20c84090dee)) (q (w 0x1ce45f487090df2 0x243c1a68341068e 0x8b40f1800d05aa 0x17cc13485af0b5a) (w 0x7bc388874512ba 0x7be2ca870d0a6e 0x1e42048ae50b45 0x17cc3a0801b0dba))) (q (q (w 0x25740f185ad04d2 0x2fa40f78485045a 0xb3437585370e72 0xd1c16c82d7069a) (w 0x1c342bb800d0682 0xb5457e41ef8b2a 0xd341a381ef0e3a 0x7be36e800d0682)) (q (w 0x297a16ac08f12d1 0x5a204c5391196 0x1be441b870d0bb6 0x1c265f8859583de) (w 0x15dc38685db0a4d 0xb6416e86350aea 0x2c2239cc00d03de 0x307c379815914b2)))) (q (q (q (w 0x5ec36e825718f2 0x5c2ed824f0e1a 0x2fe42ca8289059a 0x17d42d881ef1162) (w 0xd043848be90e72 0x33cc006834d068e 0x316c2f2401783de 0x93e00b86fb0c9e)) (q (w 0x5222cac4b71541 0x1bea0a4c10100ca 0x32522f2c017096e 0x1c2641688431686) (w 0x277416b82dd1195 0x5c37d800d0682 0x5c07d86fa8e73 0x1c44419824a81f7))) (q (q (w 0x56411980d104e2 0x114c50d891f0c32 0x1be42a884190dee 0xd1c07d8be913ba) (w 0x17942058341069a 0x176400682db05b2 0x1bcc29c80170df6 0x5e12787a90e72)) (q (w 0x232c2138ac70f51 0x40a07dc2dd07da 0xef40a2832d00ca 0x2344677424f8036) (w 0xcb41d085a30b56 0x1bac127809900f2 0x2fa436e82d905ae 0x1be42a8853918a2)))))) (q (q (q (q (q (w 0xd1c00b8a79158e 0x1ea4006834d0682 0x1796245888a849f 0x132c2268205040e) (w 0xebc61882c30b56 0x11342f24739828a 0x133426581e108aa 0x2b922f2c5a30b56)) (q (w 0x6c03c82d905ae 0x1be42a88c510e72 0x5c53c8539158e 0xd1c1a686eb059a) (w 0x1d0636e800d0682 0x1d042d588d10bc9 0x14e462882cd0dd6 0x29e456386f90aa2))) (q (q (w 0xd341a08347002e 0x56c5af45e5801a 0x8d23a0c94504ea 0x13e426285b519e2) (w 0x1d163a085510f5a 0x18642d784c107f9 0x93a419c55112fa 0x17943a288330466)) (q (w 0x1be42a88c510e72 0x1ea45f48ac70a72 0xb3437584270846 0xd1c1a6801714f2) (w 0xfb4127c00d0682 0xb6c16b80fb0de6 0xd1c1a6801714f2 0xef207dc00d0682)))) (q (q (q (w 0xb36194832f00f2 0xd041a382d905ae 0x3ec23986dd001a 0x297c56388ca81f7) (w 0x3ec213824f0f52 0x5c53c82d705ba 0x341a08347069a 0x1ea420480de81f7)) (q (w 0x1bdc53c82d705ba 0xd041a6801717a6 0x23a2127c00d068e 0x10a45f485e588a6) (w 0x1bdc53c83c1049e 0x5c07d8bd30df2 0x341a38341069a 0x5c3a48a78849f))) (q (q (w 0x341a08347069a 0xb3207dc0fb0dee 0x3ec38e82cd82aa 0xb6416b86dd049e) (w 0x341a08347069a 0xb6416b82cc81f7 0x93e0068341068e 0x174c577864f06a1)) (q (w 0x232c37985330e1a 0x109c37b8bd301be 0xb5c16e825b049e 0xd3400b8a7905b2) (w 0x1c440068341068e 0x1124534424f81f6 0x168c63f8682859b 0xac1d0815f04a2))))) (q (q (q (q (w 0x7042d68a0d065a 0x18644a1892104ca 0x232c37985510f5a 0x30c400d807905b2) (w 0x108c5f482db059a 0x102437580df0dee 0xb7416b80fb0e22 0x5c53c8ac70df2)) (q (w 0xd1c1a6824f0f52 0xfc200dc00d0682 0x37c37b801b01da 0x93c3d48ac70812) (w 0x29e416d82d705ba 0xd041a3834d002e 0x5e07d8711001a 0xfb200dc5d3153d))) (q (q (w 0x5c36e40fb884e 0x290c0f08a18802f 0x57e30585a30b56 0xffa127c49b00bd) (w 0x2e6c46542658b5e 0x245434f42cd8652 0xb76069866085b3 0x21c4e68843000d)) (q (w 0x2a5c0078016869b 0xedc57f80190813 0x19860378cce8c17 0x2072379c30f141d) (w 0x1be613386f788a6 0xb7c6228533102d 0x20042f385bf07e2 0x3b43fa825b12fe)))) (q (q (q (w 0x266a386c16902b2 0x1c3239cc2451702 0x206c3c387c5084e 0x1d162e988fa8e1b) (w 0x1db23a4c4550999 0x974564470d8e1a 0x241410c87ce8f5b 0xadc45588fa8433)) (q (w 0x9743a882bd10fa 0x1d1440048338f5a 0x5943fa85511612 0x5643a882c110a2) (w 0x23323a2c81704ba 0x564419874504e2 0x206c3b687ad10d2 0x3cc07a86fa8e8b))) (q (q (w 0x1f143a2870c8f5b 0x304407687868e1b 0x1d163e28b6302b2 0x3a419c947153d) (w 0x3112434c47d08d6 0x56443688011722 0x1eb416f87f5079a 0x1f143a28419007e)) (q (w 0xec1f8403f8e1a 0x25941f847ad879a 0xc4c19780710df6 0x207237dc3cd0bb6) (w 0x200458a8817178a 0xf340ac87ad0df6 0x1d143b6803f0fea 0xfe3e284190f8a))))))) (q (q (q (q (q (q (w 0x1bee06080c9024d 0xb04076820d1335 0x1d4442887c504ae 0xd7451c474582c6) (w 0x1d16144874486bb 0x210c1298c9b1199 0xdc40e821d101e 0x1f143a2878702b2)) (q (w 0x1db4386803f0fae 0x1c3664a8250807f 0x1ba23a2c49b13c1 0x39c1f746e988e6) (w 0x19ac26647ad87a2 0xc34007466b88a6 0x236c04b48d194e6 0x176c580886b0e22))) (q (q (w 0x2efc2738b1117fe 0x1bca04bc78b0ea6 0x149c1a8833f071e 0xe341b28bc88de7) (w 0x261c20044398872 0x9c430948db95f6 0xac410182cb11d3 0x2b7a158c5ed0aa2)) (q (w 0x17cc4ae42cb923a 0x1b1c364869d151a 0x281c52288ae922b 0x1d1e3a3869a915f) (w 0x26ac21085d50595 0x1cea165c78507b2 0x16ec2df89e9160e 0x251e32984711636)))) (q (q (q (w 0x1d4c12e86551591 0xb2e3c282cb0ee6 0x26ec07a80f3121d 0x25960aa8752921f) (w 0x2f224c3c517164d 0x6ec58444d589aa 0x291a4cac55512c2 0x1dea4cdc5510a66)) (q (w 0x26ae17f831313de 0xeee3c1864f0775 0x25a4482820d0ea5 0x1e0c32787370776) (w 0x26ee48e87828777 0xeee3c1891d0775 0x247614e829f142d 0x1dc42ea8b8b0ee9))) (q (q (w 0x1e0c165897f0bce 0x26ee4dd83bb0f0e 0x20124e9c9150b25 0x43c0a048058bda) (w 0x28660a2871893c3 0x215451cc4530c21 0xb2c2f6876f14aa 0xa743c089bb0f06)) (q (w 0x298e1dd8787053e 0x215421088270ee9 0x21ba42ac7830912 0x1e0c165857d091e) (w 0x29a442a8a6294d3 0xeec3c389bb0f02 0x298e246882490ab 0x250c3bc4a698eea))))) (q (q (q (q (w 0x21542108a6894e7 0x1e0c16583bb0f0e 0x25943bb43bb9376 0x2f221ddc7830776) (w 0xc8c1fa42818502 0x1c640a28ada8647 0xe841d983b50eee 0x21542368bc890ab)) (q (w 0x112455a485586ca 0xb540a049658eee 0x16643c042d58582 0xaac3c388e11616) (w 0x16dc64449bb8536 0x34401d83e10322 0x25a437d812701e2 0x4fc05580ad011e))) (q (q (w 0x1cdc10b89bb0282 0x10fc4b281450e32 0x1dcc21c83650906 0x1ddc42a87850892) (w 0x119c5e440ab8ea6 0x2ac1b280ad8766 0xecc41d8bc88157 0xbc427388ca8df7)) (q (w 0x2ac5df89658f16 0x1c62055c85506ca 0xecc1da8777185a 0xd9422483a11792) (w 0x320c3bc49bb88d6 0x168c12f854f0aa2 0x25a42ba80af0582 0xaac5e386470282)))) (q (q (q (w 0x29ca057c3a10e6e 0x1e1c1a885ed09ce 0x3cc07a8017015e 0x10f43c285dd0892) (w 0xc4c21d8415087e 0xd241de85db0872 0x1dd437d88550906 0x1e044dd877301be)) (q (w 0x6ba057c3650156 0x191a0d7c837091e 0x176415583bd934a 0x10ec0d787868877) (w 0x10f421f846b0ee6 0x1c641da8bc90856 0x1df43b784c71862 0xd9421c84490742))) (q (q (w 0x21543c2878107ee 0x1dda057c0af0ef6 0x2b61b280af015a 0x2ca057c839105d) (w 0x3dc38c805112de 0x47c3bb8737028a 0x50c0a080c9021a 0x2f2426683910556)) (q (w 0xe84239846b0eee 0x1dcc1b284390892 0x2ac056877501be 0x30e42398776835f) (w 0x37c3b981af0f0e 0xe8405580ad0eea 0xe2c05740ab8892 0xf3420540ad871e)))))) (q (q (q (q (q (w 0xeea057c5d50836 0x2bc24141af8156 0xe2e1b283490716 0x28cc2b185850df9) (w 0x2fe42bf8a588723 0x13dc27d81c30722 0x1e0c46a8cd48723 0x2f2220dc6070596)) (q (w 0x1c4221cc4af096a 0x25c66a443b81e6 0x25e30382cb0f06 0x10f60d785fb1829) (w 0x13ee5e787710f0d 0x1334228844b176a 0x233c38c8777028a 0xde41c783b50766))) (q (q (w 0x13a404b876f1792 0x272c3b983a10f02 0xb2c3c18cd5035e 0x170c60a45638c0e) (w 0x10f42b1858585c6 0x32e427d443d835e 0x51426684510896 0xecc46787190eee)) (q (w 0x2f241bc838f076a 0x1e0427480970ede 0x6bc4e587730742 0x181c165878319aa) (w 0x15d4467877089f7 0xd9c20d84fa8ac7 0x295c26a443d887a 0x335420e865708ca)))) (q (q (q (w 0x119630382cb0f06 0x13562ec85a10c7d 0x117227dc73710a1 0x9b627d81a704da) (w 0x317a22ec9fb1691 0x11741d787190522 0x1ddc3c0873704da 0x33542b1809708ca)) (q (w 0x1e1c30382cb0f06 0x1e0c66a873709aa 0x2f3a136c6070596 0xebc0a28a0713a2) (w 0x1e0427480970ede 0xb2c3c18cd50ac6 0x3d4532445d8c0e 0x1054280850301e6))) (q (q (w 0x18942dd85c30b8a 0x2e4032810089f7 0x13ec2a785a50406 0x335421c80910522) (w 0x158c30382cb0f06 0x19343c3845d0e32 0x25c3c0837904da 0x272c3b984650eee)) (q (w 0x181c165878319aa 0x3d40f745a1887a 0x50c31c8ac101e6 0x169442884c30406) (w 0x13ec2a785690b46 0x168414884390122 0x1e1c2b1845d0e32 0x23441bc826d0c9a))))) (q (q (q (q (w 0x1e0421e87371792 0x25c3b984650eee 0xb2c3c18cd51396 0x159c2c241ef8c0e) (w 0x9b420d81ee84db 0xca2136c46d03df 0x10645b882f111a2 0x1bc079801688cb)) (q (w 0x33541988033081a 0x13ee30382cb0f06 0x42c49e85cb019d 0x5c535884501e6) (w 0xc9403a807900de 0x2044288140819f 0x24406780b5023e 0xde422e871909f6))) (q (q (w 0x1dcc2408bc911a2 0x1e0439b8cd508ca 0x33e30382cb0f06 0x17cc1ef8bb307c1) (w 0x18cc1d483a30b5e 0x158c0678485098e 0x1e0422484e90efa 0x1cdc66a84650ee6)) (q (w 0x33e30382cb0f06 0x33c08fc9dd0f0d 0xb2c3c18cd504da 0x33e0f7843d0c0e) (w 0x1ddc20e865712f1 0x1e0c66a843d019e 0x1352067c6070596 0x1ab41ef41ef8c9a)))) (q (q (q (w 0x139c0fc852c84db 0x16442cb85db0626 0x1de44d58cd4864b 0x6bc30f443d819e) (w 0x2a9c33082da88bb 0x103421c80830772 0x1c644ee87871356 0x33c3bc8737028a)) (q (w 0xb2c3c18cd507aa 0x25bc4fb44658c0e 0x4b4629810d01e2 0x135604184810772) (w 0x434428896f1185 0xed4048813d0286 0x1c6414884d51792 0x1cdc2328403028a))) (q (q (w 0xf4c1ea85c5019e 0xb2c3c18cd5079a 0x1fc286413d8c0e 0x135400b8bc900ea) (w 0x33c39b829101ea 0xf341e983d50b8a 0x335409e81450e32 0x4f630382cb0f06)) (q (w 0x10c0328c35002d 0x2a3433180910202 0x7c2201c77d0ede 0x2f2420187870c9a) (w 0x3542428c530902 0xf8456284c901a2 0xe841d783a90e32 0xf541df85c5099a))))))))) (q (q (q (q (q (q (q (q (w 0x1de409e829107a6 0x33541e68773019e 0x7c630382cb0f06 0x18ac34f822304d5) (w 0x220c2d1810703c2 0x1124312854f097e 0xa0c16c41078b8a 0x1ac44e6827b020e)) (q (w 0x2cec3688b190cfa 0x2f242b883790372 0x281c1e9877d0ede 0x1dcc22580cf012e) (w 0x17143128cd5079a 0x112465c87870522 0xb2c3c1813d03e2 0x135438c41078c0e))) (q (q (w 0xf542e287371212 0x33541e680cf0522 0x181c1658783027a 0x2cf43b84107820e) (w 0x41c25f85a30aea 0x1e1c66a80970b92 0x1124312854f1972 0x1e0c14885c503e2)) (q (w 0x25e2083c6070596 0x1ddc20e865708ba 0x33c66a85c5020e 0x41e30382cb0f06) (w 0xb2c3c18bf119a9 0x2744457413d8c0e 0x132438085ce83c3 0x1dc42248151132a)))) (q (q (q (w 0x16ec2ed873b0ef6 0x25c3be876f153a 0x4f43bb80cf0ef2 0x2f244f3878706f2) (w 0xb2c3c1810719aa 0x2adc31041f18c0e 0xed404885bb0566 0xa4438c8ad1153a)) (q (w 0x1ddc08380cf028a 0x335439b8bc9027a 0x7c430382cb0f06 0x26ac08f41f18836) (w 0x1e0c66a80cf0ef2 0x2d22135c6070596 0x22ec263854f0892 0x1dc44e983a3091e))) (q (q (w 0x138c4ee878713de 0xfdc3be876f0ef6 0x33c3bc809706a6 0x4f43bb8cd503e2) (w 0x9ee30382cb0f06 0xbbc5538a190291 0x229407980170293 0x4f43bb81f104d6)) (q (w 0x41c13d886d0bb6 0x181c165878319aa 0x193421e878683e3 0x181c165878303e2) (w 0xa4424089a684d7 0xd4c27189d30746 0x121421c877b0ee2 0x1df43b7840d10da))))) (q (q (q (q (w 0x9ac0838cd507ee 0x1de404b813d0eee 0x7c43268787019e 0x9ee30382cb0f06) (w 0x19ec1908109017d 0x2aec19c848f15f2 0x13412689d30d3e 0x54438086f518ce)) (q (w 0x138c4f7899517da 0x1df43b7877b0ee2 0x25c09e877707ee 0x19343c380cf0ef2) (w 0x3cc00b801d03e2 0x1e0c66a827b01ea 0x10e205fc6070596 0x2fc2ed840b0292))) (q (q (w 0x9ec07a80f3002e 0x1ddc135810719aa 0x181c1658783027a 0xde46648b16817f) (w 0x138c38089d3002e 0x21ec3bd877101e6 0x2dc421c8a87081a 0x1e1c13580bf0ee6)) (q (w 0x1df43b781f10c9a 0x1de404b8cd507ee 0x4f43bb8107019e 0x2fe30382cb0f06) (w 0x16a45e685f519d9 0x7841d18581028a 0x265428e870113a6 0x27743c387710213)))) (q (q (q (w 0x1dcc1fb877d0ede 0x1dec2718cd50832 0x1de404b813d0eee 0x181c1658783019e) (w 0x4346304097817e 0x1204041812d026a 0x2dcc38c83b90522 0x335439b84850872)) (q (w 0xb2c3c1813d0eee 0x2445e441358c0e 0x17f4086814109aa 0x1cdc10a896f10a2) (w 0x10540798419019e 0x41c04b85db026a 0x23540a287190522 0x335405f813d0eee))) (q (q (w 0x33e30382cb0f06 0x23540678a0113ed 0x4f43bb81450e32 0x105407a80f3002e) (w 0x41c04b85db026a 0x181c165878319aa 0x49c0558130819f 0x292a055c07f025e)) (q (w 0x24246188067091e 0x34414880ab0e32 0x274408080fd00ca 0x5c00e80cf140e) (w 0x4d420a80f501e6 0x1df43b789dd0f0e 0x1dcc09e8777020e 0x25c2ed80bf0832)))))) (q (q (q (q (q (w 0x181c165878319aa 0x1e0c66a80970626 0x25e3c086070596 0x2ae206887b0875) (w 0x27c205fc5870c6d 0x6bc26c40cf80e6 0x2f45bf410789ba 0xaac4ed40bd8866)) (q (w 0x51438c84b701ea 0x4d618885148263 0xbc41e880e507e5 0xbac23e83ec827b) (w 0x106418a840d0872 0x41a0a4c0f5079a 0x1e12083c4a30ca2 0x3ac58e41f1812e))) (q (q (w 0x11f421c424d8292 0x9ee07a843a84d7 0x10e2159c1c109f9 0x32b2135c26b1102) (w 0x9ec468840f087e 0x52417987110156 0xfbc13583cd0e6e 0xdac1e683f1079a)) (q (w 0x11ac49340ab879a 0xfb401e84468293 0x2ae12680aa807b 0x2da094c46b0251) (w 0x25a448c424d8116 0x2aa135c20f12de 0x17fc55140ab8832 0xb7606c82dc85b3)))) (q (q (q (w 0x24fc06c802110fd 0xc461dc866085df 0xdae4b782a31021 0x100e230833708b5) (w 0x103e3d580370f11 0x180a20dc3d7113d 0x74c124443387ae 0x1c1a0b6c16d0a06)) (q (w 0x343a541d3802e 0x38c07481d2801b 0x1d6c06f87588873 0x1dcc06f87748877) (w 0x1f0413387d2887b 0x118c237854a88b7 0x1186130886088bb 0x78c2d786110c2a))) (q (q (w 0x11965958afb07fa 0x13561858a530de1 0x71e1458657038d 0x5a147c56d051d) (w 0x92c0b782450452 0x7c026834c89f7 0xd364ec80fd04aa 0x13f612886f104a5)) (q (w 0x502286c3d50e21 0x108c59c451d821a 0x16162e985268ae3 0x93a08ac2a30229) (w 0x12cc056424f87a6 0x5261e78148815b 0x15921cbc4b9072d 0x176c48745658a7e))))) (q (q (q (q (w 0x16461db86fa8b0f 0x11821c5c38d0715 0x13426a44618a7e 0x16860698c2689ab) (w 0x57a2e7c5d30de5 0x394440415f9412 0x2acc35688748c07 0x1c400680d10592)) (q (w 0x83413e873903a6 0x61445c89490a56 0x1c41b986e1062e 0x95c00680df03a6) (w 0x62c4b882548593 0x5dc0c182930496 0x37c12b86e1001a 0x18fe00689a28c3f))) (q (q (w 0x18fa330c5370ffd 0x187a164c2c901c6 0x1dc0c983730872 0x95c164800902ce) (w 0x3446544193801a 0x64c65242c98326 0x31a409543738782 0x149c0c1839d12d2)) (q (w 0x9c452045278a5a 0xf7c0dc8c3b0892 0xa7c5cf8b1914aa 0x149c2eb87870922) (w 0x95414d810b0282 0x31c021804d03a6 0x139c2d882230efe 0xd3c242838105fe)))) (q (q (q (w 0x35441383ff177e 0x341e080dd01b6 0x312429c8c4b0a6e 0x312c35f8c2901be) (w 0x2f9c1b98c490a72 0xf0413380df010e 0x26120c9c2c90326 0x12440858b9f180a)) (q (w 0x2a7c06385d70eda 0xd3c02185b1002e 0x34406d80d50efe 0x209c17282ff0702) (w 0x139c1e08767122e 0x21c283875315d6 0x1d8c5748ad909d2 0x221c06f82670ed6))) (q (q (w 0x139c57485070ea6 0x37c0c98ad915d6 0xb2633088148327 0x3540b6821b069d) (w 0x1c6c2b980d101b6 0x5a4338850305da 0x139c40a85371016 0x37c13387930592)) (q (w 0x5b4614871a82db 0xf845118bb282db 0x124427f42e587be 0x13fe32884da86e7) (w 0x141e087810b0811 0x1c2c19e8491017d 0x70c46640bf91de 0x2382293c2751876))))))) (q (q (q (q (q (q (w 0x1a643728a5508b2 0x18fe5fa88e08c3f 0x161a330c5d5165d 0x10744bc84a515ae) (w 0x6ec27c46719076 0x19f62f689428377 0x942356c2f50a09 0x21aa131c26304c2)) (q (w 0xc42372c5db09ce 0x20409643118106 0x1bee0728b208de7 0x13521a7c513069d) (w 0x1bf61ff83fd0916 0x1c1e13380370f71 0x2faa385cb0d10b9 0x18f220fc41f0ca6))) (q (q (w 0xdf4437463d8702 0x2f74282437f86fe 0x75217dc16b05f6 0x155c50e450584ae) (w 0x18543088263038a 0x1c6e548876a8ca7 0x1daa39cc49f129d 0x11cc592474b82aa)) (q (w 0x204608788b28eff 0x20be1e78463160d 0x2d5241cc1450e61 0x1f7c24688458a32) (w 0x17de13485f690ab 0x21863a581931031 0x2064405816d0ed5 0x245c28984d482db)))) (q (q (q (w 0x21ae06f8bc1139a 0xef62ff810f0779 0x174443ac64f0bc5 0x1cc403c8b9c8ba3) (w 0x94c0bb80fd028a 0x21843f2825d043a 0x1cc606e876b02da 0x1f945c688951039)) (q (w 0x1cc40b682cb10c2 0x25bc088812682db 0x20cc20a41118162 0xb2e1e985db095e) (w 0x1a5617686950a01 0x1d22398c535148d 0x122c243833d1362 0x306c61d4749989e))) (q (q (w 0x25042d4455f8abe 0x1a643d24861898e 0x154444d89b08f4b 0xeee2ee83ba9107) (w 0x1a7a17cc2f907e9 0x1dc199489b8642 0xd24241489f85ea 0x118430a4483867e)) (q (w 0x2e2a230c5ed11c2 0x108c3bf48a58ee2 0x131c1ac8610915f 0x25f43bc48b388aa) (w 0x2d40d7826a91df 0xba205ac7370166 0x16bc17242e98052 0x2292487cc1d0c22))))) (q (q (q (q (w 0x1ddc04b87851976 0x24660558775114b 0x249e229829f08c1 0x1e1433e85630ef1) (w 0x2c2c3c08563812e 0x114c4528775124e 0x25c3c289190ee6 0x98c47748a58eee)) (q (w 0x1e0446d82a109ce 0x1dec34785d70d6a 0x13418085af09fa 0x10041fe883d03c6) (w 0x1e1c2458b2b15f6 0xfdc66a8785114a 0x236e3bb83bb0f06 0x66c26282090b51))) (q (q (w 0x14640a282a108ca 0xa64378801f0a6e 0xcf435186930d72 0xf1c45986990da2) (w 0xff40f1804d0b5e 0x2bec5958ccd0802 0x236c452876f0efa 0xfdc66a87850eee)) (q (w 0x16e2232c3bb0f06 0x145c0f185a30bde 0x8945d685370a32 0x1c1e480051782) (w 0x3f400f86930e56 0x12fc368834d0202 0x1df422984550982 0x33543c288db0ede)))) (q (q (q (w 0x121c1dd878307ee 0x13f2002c77708ca 0x1adc0af86910a6e 0x78c2f782a10c32) (w 0x17c45bb8b5304a6 0x1df432985b10b5e 0x1e1446d88a50ede 0xeec3c183f719aa)) (q (w 0x143bb8465090e 0x19cc395806a800f 0x130c4d88101003e 0x121c0028c31000e) (w 0x1ddc3b7877d08ca 0x197c38840058f02 0x1dd4452811e800f 0x9ec003406b800a))) (q (q (w 0xaac10b80cf000f 0x51409883a10e32 0x114c4ad84b7098e 0x2ac3b9806b0f0a) (w 0x22943c387530eee 0x9b208fc0050eea 0x94c3bd85b70626 0x1ec4080804717da)) (q (w 0x1dbc2a8859b0b3e 0x30c438c80790742 0x3f406a80db0ea6 0x114c08f8a1106fa) (w 0x1ac3c2866b0efa 0x1dd43bb80ab0ee6 0x306c34440d5800a 0x16b429c8a1b1106)))))) (q (q (q (q (q (w 0x3543088619121e 0x28441be80fd01b6 0x47c3b7877d0cd6 0x1dcc035878508a6) (w 0x1ddc00287750156 0x1b9206ac3bb0f06 0x2efc3c5825302ee 0x184430c892102be)) (q (w 0x1dcc035878508a6 0x1e0c00287750156 0x47c06a84c30776 0x1c3ba40db8eee) (w 0x1e08f8485000a 0x25a40eb890b0259 0x1fc0d780b5011e 0x1c039816b019e))) (q (q (w 0x36c2a785510ef2 0x85c06a81310556 0x1d4c39b8c310e32 0x1e1422988a50f0e) (w 0x1dd4055877300d6 0x163c08777000a 0x12003c5ff1265 0x135a035c1af10c6)) (q (w 0x64c3b984730956 0xeec3c180050eea 0x64c3b9842300d6 0x141dd87830eea) (w 0xd2416c406b8f0e 0x1420e806a816b 0x1e1c002806b020e 0x16a40df8cec80d7)))) (q (q (q (w 0x31ac2b140cf8b46 0x1e04002841d0b22 0x35600284a500d6 0x141db842316e9) (w 0x41e6128afa81b7 0x3543ba8c8102ee 0x36c4b240d580d6 0xeec3c181f10c0e)) (q (w 0x227c2868ad281b7 0x2ffc20e859106a2 0x1dcc0c987750bb6 0x1d4c3c584e701b6) (w 0x18a400283bb0f06 0xcc2c340db80d6 0x1439b841d0b22 0x4c62278460823f))) (q (q (w 0x12141ec811f0879 0x7c403580db10de 0x156431f411f81aa 0x1dd45ed8bd50926) (w 0x47c055c7730156 0x1e7c14e829f10de 0x1df406a80db1616 0x1e0400284bd0ede)) (q (w 0x35603581f10bda 0x12f43b7877d0155 0x17b43cf80ab800a 0x21bc585829f053a) (w 0x1ac3b88781177e 0x4c206dc3bb0f06 0x3f208fc06b053e 0x824098c0ff013a))))) (q (q (q (q (w 0x1a5c34f86a50642 0x14f4290855902fa 0x47c42e863d17fa 0xa7c43780db0326) (w 0x2efc585879f053a 0x1df406a877b0ee2 0x1e0400284bd0ede 0x7c42f683bb0f06)) (q (w 0x23cc03540d580d6 0x36e06a83130eea 0xbfc18984010ee9 0x1ac06d863101aa) (w 0xa041e8871081b7 0x1dcc2118cb1105e 0xc3c18b87750326 0x1e0c3a9878b0626))) (q (q (w 0x47e06a80050776 0x1ac3c080ab10dd 0xf64189843c8157 0x1e7c14e829f0156) (w 0x1ac2f680db1616 0x7c408f80d50f02 0x234413d87448157 0xedc18e8c831182)) (q (w 0x25643ba8097083a 0x27bc2d187790a9e 0x1e0400287370ea6 0x1dc43bd80d505fe) (w 0x1e0c0558bbf00d6 0x118206dc3a10776 0x25c4a587850892 0x14290817b01b6)))) (q (q (q (w 0x16b431a89590eea 0x1dc406a82ff0a36 0x1e0c0558bbf0ef6 0x1d6a002c06b0776) (w 0x12035c0050b8e 0xd6c48140978516 0x186030832e8157 0x35601b874f0e09)) (q (w 0x190206dc0290f49 0x17da08fc5d70bfe 0x57e134862f0d42 0x6be4b4826b0f39) (w 0x75e25a84af14bd 0x5020f8c46b063d 0x2c62134c2a50972 0x1472136c2a915f2))) (q (q (w 0x9ee4b7821510a2 0xbe2140c97312b9 0x5543b3428b88de 0x1f443308766854b) (w 0x1f540b687c28553 0x193c143876685b3 0x225440b4287801a 0x10843f087d1050e)) (q (w 0xaa2143c0050852 0x2e243f042a9912a 0x96445b88170552 0x1832143c005050e) (w 0x96447d85c101da 0xa1e00282870f7e 0xaa61fc8acb152d 0x203217cc47708ce)))))))) (q (q (q (q (q (q (w 0x2df426c84df0936 0xc8625680b4863b 0x5b21ddc85b0ecd 0x37421ec267171e) (w 0x109c3e887bf08cb 0xeee3f083bb0842 0x143607580e503a5 0x1cb22b1c0eb1091)) (q (w 0x1d5c13881d511b2 0x1234264459184ba 0x1e410b8aec8b3f 0x8f42cf81450e5a) (w 0x23ec2df83ef0892 0x34406e87bf084e 0x1234412829b0b22 0x205c12e8655102a))) (q (q (w 0x2e0c3e845918c9e 0xeec3b3825d0b22 0xa1e14382a50fc2 0x1d743ad8c990eb1) (w 0xeee22281d2854b 0x8f423e88c11539 0x10641e689cb05e2 0x21bc1c380a48b23)) (q (w 0x2fec4aa814706fe 0xf941e1845708a6 0xbbc01080250ff2 0x82c00180010056) (w 0x1a1434086a5145a 0x9cc34d869f0d2e 0x149c06e891b105a 0x2a5a001c21d17de)))) (q (q (q (w 0x108c239882f154a 0x124c60787e106a6 0x210c1b98bb7091a 0xc3df85910fa2) (w 0x1e8c40186e10f36 0x9640a87fb0a4e 0x293c51881591821 0x74c22287d08417)) (q (w 0x9cc55d883f0792 0x200c11b8bab04e2 0x11cc211877f0f46 0x127c4084373843a) (w 0xefc510837286ff 0x82c3f784e30b72 0x82e10e842308e6 0x149c41288b31631))) (q (q (w 0x17044e043738bda 0x3cc072810b1476 0xe1c2b181d2870f 0xe1e20c83cd10f6) (w 0xf0e246885515f5 0x131c26481450761 0xdcc34f844d0db6 0x1f441c384850506)) (q (w 0x82c3f085810786 0x2fbc29387a31006 0xf142dc420b8bda 0x9cc2718abb0507) (w 0x37441680031756 0x2fbc012820b0f7e 0x200c40a85270bda 0x205c3fd821d0f46))))) (q (q (q (q (w 0x5ec46e81ec8007 0x9614f81e50b06 0x1efc33c80370fa1 0x246c105c0d1165a) (w 0x82c11b43b190fe 0x210a105c21d105a 0x181c4018cab04c2 0xec410e87fb004a)) (q (w 0x7b21e1c8130416 0x160c0bd859193e6 0x1bd22e3c29f03ca 0x171c6558bb10a22) (w 0x87440183b10416 0x99c3df45118c0e 0x14441e145ef806e 0x1fec40988170006))) (q (q (w 0x27743e84003850e 0x74a288c5ef0787 0x8f459286030826 0x104e20c83cd13ce) (w 0x17fc25681131121 0x104c54b8ac30227 0xf344f3823d164a 0x1fba11ec00d0832)) (q (w 0xf9416f84f50a12 0x21fc48f81590a9e 0x183640a84530bef 0x185c20e82f90639) (w 0x1efc06e860d0fc2 0xfe211ec511047a 0x11cc26f84d9076e 0xbe60c987bf0846)))) (q (q (q (w 0x1d5a18ec7e10c2e 0x36415083f984e6 0x22cc36882d10d72 0x10042d783c70602) (w 0x5ec42183fd199a 0x28921e3c21d04a6 0xa8422a863f84e6 0xb7433186b30da6)) (q (w 0x1d5a330c0d301b2 0x122c330887f193a 0x5ec0be83c7090e 0x1f4418e884304a6) (w 0x18a42888815047a 0x1e8c40187fb0006 0xe10e82871026 0x130430a8b43143d))) (q (q (w 0x2d04661872b0202 0x1bf406980d90b5e 0x87412981e310f2 0x142c3d188031086) (w 0x12b454b423d902a 0x183218eca870826 0x162c18e87bf01ba 0x87412981770a56)) (q (w 0x18a411e87d10626 0x8f466083c2847b 0x19c211ec003045e 0x11cc26c431d801a) (w 0xbe43e843c38846 0x8f43f08617063a 0x8f600182871026 0x2e8c1db8739152d)))))) (q (q (q (w 0x1f4217cc47309be 0xbe43df81930ce2 0x18f420042f9801a 0xa7c14e86a1017e) (w 0x2a5c41283530a4e 0x1294254849f0fa2 0x1e8c4018657102a 0x64c3df40bf890a)) (q (w 0xc7620e84230fa2 0xde45fd42f985f2 0x20b406683e1152e 0x2a1c1df87bf01ba) (w 0x176c189883b0816 0x104e18e87a31006 0xfb437d805705ad 0xf3c087813f0282))) (q (w 0x1dfc0668aa5152e 0x1efc128829b08e6 0x205420987d10326 0xc7417c8657017e) (w 0x205c285821d001a 0xaf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15435956277),(2,1474612),(3,140202833830103),(6,163),(7,119860593524869),(9,9298226487217513013370),(10,119860593524871),(11,80273342496881),(12,119860593524883),(13,9187519004479382159494),(15,262149),(18,572014334193319983),(25,118761216065669),(26,120958896783493),(27,139102516093015),(30,340319257460493890709275695937201821098118),(31,139649050722388),(32,76170776127303093832450181),(42,118761216049287),(43,9371986444661554020405),(45,999908531435126919),(47,9076798002144061571207),(48,972885282859843719),(49,7305658333200229924999),(52,14647012041997536010246),(53,1139534415144861748),(67,67),(73,837764099563708551),(75,16980090932),(81,5435883867156147364742822828769284),(85,68727664648261),(86,9445881502405955821775),(87,1121518367436087494),(90,9445881518899636977883),(94,2150170652589545835751205056823317),(98,102266997989525),(99,563017029469773901),(102,123709958062285),(103,279807698249713506401535770640),(106,7859128219849878085719),(109,262470492258846274375257702421),(111,6980034645),(112,544994935452770340),(125,1121517267790217412),(131,69826438160422),(132,11602018595224461899340979998153704421901963272258),(136,56826044398954177753129097),(137,77077138554231571340345476),(138,139100771729555),(140,129757741613093),(141,1153061706366836926),(143,9445881510652762874046),(148,120410818642060),(152,3288498193),(153,1040432680335081607),(154,8449568166842706493575),(158,125908847075475),(164,137453853434069),(165,32040223829836485148057604),(166,218259904036963),(167,213861857525859),(168,69826572509246),(169,54168272163194087940543309825207550029),(170,16711950505),(175,37481238784529428497416236),(176,1315106069726666756),(182,138546787311701),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(191,1324114368627269638),(195,9076838540037728886919),(196,9076870067985174610088),(198,756665217786380336),(201,123703179010133),(210,1806001728584532012),(212,563017579627978772),(214,16980476129),(215,8117418661831949516936),(216,636377351596137203326682284207),(217,633901773121827541580049457358),(218,554003234286264358),(219,102266259734690),(221,3984965149814423953453),(227,1139534413132374178),(230,851279296895164548),(231,131401304367238),(233,9798992004),(234,855787295642820753),(235,1026943325017047140),(240,1416251146015577968656245512340924378250756128),(242,3355828239),(247,9408979014206107541666),(248,120410818969748),(250,1121527164602957921),(251,113260906021007),(253,8302021206160155213958),(254,1139542110183596194),(256,1071961176664227985),(261,1139477233694900277),(268,140749837770914),(271,68723436593188),(278,4685981958661636603942),(280,31435797993673398306627605),(286,17113677877),(294,936845489248239751),(295,9076811514592278274183),(305,499771),(306,8255103046),(307,16979255381),(308,9408771817283609903246),(309,990889235673391244),(310,2576145826152643252826559937527852),(311,7969952820925654245509),(315,56826302698418751839305860),(317,999896434928132238),(320,4685981958661636603974),(321,549493036313624595),(322,139100905914530),(323,2039920),(325,8302007727800557142149),(327,1153060607593390253),(329,103915996954786),(330,828761848916811924),(331,1148541614467727558),(332,1842008532686258180),(338,8265105231901644267573),(340,77380661308243636475494512),(342,1148517422460141730),(344,77378041429181272033124453),(345,3984965149812410785837),(348,2150158270771006118243477641109550),(353,563003284902903825),(356,1135033558257049705),(357,8523413695980551848104),(358,9298190461723592933572),(360,262474421489161483201370275844),(362,67102393580119028158120081),(363,887298196832829572),(364,138552828133500),(365,950348591616016516),(366,1769950940997263366),(369,139103590695117),(370,309515236361441714717917298764),(371,1459212463857246212),(372,1459221259950268437),(375,3557031941),(379,999917878962077875),(381,8449599694786327117957),(382,1026937276964839556),(386,6912925703),(387,1468229559387799623),(388,1468220762757849094),(389,1468229558850871302),(392,13758505095),(396,9445881440825787473990),(398,123709621739632),(399,120960977436820),(400,9445881518899636953303),(401,8117540287063730061449),(402,1144045712361316558),(414,15053020595190753755202),(416,923326993851793540),(418,8707894651362471149736),(419,932334193106534532),(421,549493036447842323),(422,47834393460768),(423,259993705522772751507941113860),(424,9372054001961546662086),(426,4612176961917619044372),(430,4021768548371941965830),(437,797226204553945230),(438,139102516609205),(439,108313439240333),(441,2576175536713696800435846708215861),(447,137454054760658),(451,14899929301),(453,76171514123198172359172303),(456,95044010341329601374929254623180611507788145419075642),(459,1148536116372553878),(463,1071978770998018193),(466,436900846203306001),(469,4169432579004298559535),(472,1139477233694842916),(477,123709487726724),(478,9408947489558941622462),(481,140752589668565),(483,2555893127110266504453782480896053),(485,14351972260597132320786),(499,1139548159779504309),(508,68723436593172),(513,1567320846489067604),(514,57181517570055),(516,981897982155833478),(518,999917878962077846),(519,558512880086581315),(520,1121523315976626344),(523,468430992672546863),(525,9076816019291618295955),(527,139104932864215),(536,441403896880578610),(537,9076816018189959184531),(540,12147925126),(541,117661972627560),(542,53332153114644),(544,103366442475687),(546,15101255815),(557,1139547059529613432),(558,1013431426489106600),(559,307041169708493863709275947074),(560,4686035995257410584622),(562,53332153114677),(570,139103724535895),(577,1135030266232471759),(587,7181500464),(588,311992929939422362203222278210),(605,76775054650753708889129102),(618,459410047710519335),(626,1639378441399312433),(629,999903581216825479),(633,8522967770889374457895),(637,69217939977471082215030897),(638,161635054796806),(639,1148541614937571536),(642,855787295441494161),(643,113263389139078),(646,14295408774),(647,2515281263461055152098503842873376),(650,1031441426616467592),(654,122058542899342),(655,4169432579004164341805),(657,434214),(659,69827377405997),(661,130857387475110),(663,9372054001961546399910),(670,508963938873499696),(675,1148557008301646014),(676,567511832869642290),(677,119860593524904),(678,4575269945379467411500),(686,68726255427661),(687,4686036001857030864941),(689,118761551708293),(690,37480722248663321169739820),(695,138554371768492),(696,123709354033357),(697,138554371571884),(704,572024229798355023),(706,1121527164602958022),(707,8523395679932774629508),(708,13503584176538181550126),(712,4685968424769251753998),(713,98531513050719486512644174),(714,140204511797463),(715,139654017433774),(719,572010485164728352),(720,3557064723),(739,69825900986415),(743,628948804112666897343045075142),(744,17114800312),(754,563003285440184373),(759,139096342003799),(763,4612190472168892964884),(769,990910679573176467),(770,1157562007659987028),(772,37782953708079925550268453),(773,123709689569486),(779,141304357847136),(783,1416267480067650652310865052586768851905495086),(797,76171514154727767931265193),(799,68725651234869),(801,1153061708313116862),(802,123709488226454),(804,628945781539800378498239291542),(809,2535603291982109964018031383822388),(814,455616643811156765432519368796),(815,122058542596243),(817,1787965337157812228),(818,1153061709319823535),(819,1751958533056086060),(820,1823994134176776196),(822,572018181410439231),(823,2435051291319650533380),(827,3318029),(828,120960709206164),(829,3318043),(830,572025879736918108),(832,3318049),(834,3252517),(837,3186983),(839,3252519),(840,3285287),(842,1031448573240721544),(843,1769972931565568044),(844,14352044320389790793794),(845,1783483730447679532),(846,14499618272979467206722),(847,1819512527466643500),(848,1842030525603495980),(852,3350833),(853,47834259169287),(854,125909249327237),(856,3350845),(861,4058752127208572772435),(862,68726724984891),(863,1135033011521355909),(864,3252549),(866,3187015),(868,3252551),(869,3318087),(871,508967238012477517),(872,14942340130748496445506),(873,14610298737421724516418),(874,14942268070955837972498),(875,14647120165776485146642),(876,14757823148216879308818),(878,92368775725188),(879,3252585),(880,126459139006569),(881,14942295096402295554124),(882,127008962699430),(883,9335043388884110295188),(884,123709958037712),(885,80273342496875),(889,990895283725615249),(890,8523726907),(891,9372080965826292457557),(892,9371513496330056687701),(893,120960776315027),(896,4169459613798752854093),(899,1139537157682937943),(900,38085775481311390131986482),(901,2150173131189781296628164591108116),(902,567511831259004972),(903,139104932913239),(905,572019281995980887),(906,563017030140862524),(909,756672915240050772),(910,1117012568181407864),(917,5838544903),(920,544994935452770372),(925,9445872513899271258316),(928,563012082606710829),(929,140202833838288),(930,9076811514592278274198),(931,18279035134983241956655650267629731884),(932,1010196855158174857030407831584),(933,138555177050236),(934,1148557008704381135),(939,4026966036),(946,279808000370424893023302664236),(959,123709555384453),(967,65894242622850079749456006),(969,1135032458745421929),(970,563003285440184388),(971,1026937271394050132),(972,138554371571901),(975,4612235519711716900941),(976,32040297760945562395926534),(980,1116972980930379896),(982,990910679572979859),(990,1765480327390117934),(999,1153024871049273506),(1007,572014334193623110),(1014,7181500496),(1026,4686036006804833181781),(1028,139103590523025),(1039,9335178526562497036436),(1040,5704687648),(1041,846777897163497605),(1042,69827377741886),(1043,6308946005),(1044,6912622599),(1045,46733271146546),(1046,5704745013),(1047,125909182669013),(1048,262472608211103519599786893318),(1049,9076838540037124849815),(1050,130857387319462),(1051,572025879736934462),(1052,1134986279256858657),(1053,127008694296791),(1054,6308945971),(1055,120960574783635),(1056,1130524467246309524),(1057,507957),(1058,4685936917166730829863),(1059,139654017376430),(1061,972894631594729605),(1062,1121531561642467497),(1063,141303955292256),(1064,12819202210),(1065,495453140528439366),(1067,136905708208309),(1068,141303955308668),(1069,140754200232105),(1070,262472306053458114634320543810),(1071,2147622919),(1072,42374213577169033840686215347518963760),(1073,140202833838296),(1074,4464621033075656753200),(1075,1121515068901204103),(1076,121510330744965),(1077,47834460700691),(1078,1040450275608510614),(1079,69827377872990),(1080,69826371108947),(1081,990910679573217485),(1082,140204444663992),(1083,77380587498748243787415740),(1084,56080931921940),(1085,122060287959175),(1086,102266461036706),(1087,3557064724),(1088,990910679573176468),(1090,136905774579798),(1091,125909249466501),(1092,4686017992406457778224),(1093,262470492037476332793191841836),(1094,103366442524819),(1095,959370087072440467),(1096,968383332164452484),(1097,139104932790456),(1099,414377898989232148),(1100,77380587498732848208527522),(1101,262468980437398880948345544710),(1102,495453140528439343),(1104,9076798001593970114695),(1105,6936804528615570292891),(1107,118761551667347),(1108,4686036006804967432272),(1109,135802438254779),(1110,1153058410314768553),(1111,15101239429),(1112,69825498669118),(1113,563017030140936269),(1114,46733808074805),(1115,140204444418232),(1116,1040432680804884615),(1117,508966138500735047),(1118,118761551667348),(1119,125909249728676),(1120,1135042911152996548),(1121,936845491127328910),(1122,1148557009174143191),(1123,77380587620352029118365877),(1124,1108012517093335090),(1125,1135033015347019972),(1126,4026966052),(1127,130857387729111),(1128,981902929958592674),(1129,15369674915),(1130,16980336855),(1131,418872699906048006),(1134,57181517258799),(1135,4161183782),(1136,69827377856604),(1137,1144031964371361887),(1138,140754200354985),(1139,972894631594008597),(1140,103912238432364),(1141,136903560470614),(1142,1148555905367113890),(1144,140754200477909),(1145,127002116546622),(1146,972891332119953543),(1147,1148553160883421371),(1148,69825498636358),(1149,136905708183736),(1150,136903761657940),(1151,32040297616812779986280454),(1152,572019281996005463),(1154,140749837828258),(1155,17181909207),(1156,508960090515308561),(1158,8449626689443103457372),(1160,414377898519330836),(1161,68726054076475),(1162,6632662411320140293001569326694466),(1163,5839167558),(1165,5704687652),(1166,4685950410921437724716),(1167,563009333223923732),(1168,68726725247027),(1169,37783101313563761207640132),(1170,936845490791792785),(1172,140202498285778),(1173,1031448573240516772),(1174,46732801359908),(1175,1126004373065261234),(1176,69825297096763),(1178,8191201146623600435335),(1179,1121523315103932585),(1180,104465954111549),(1181,1031448573777313925),(1185,563017031214735452),(1186,563017031214342189),(1187,1139547610023657685),(1189,123709823836368),(1190,1031448573240713380),(1192,972891881876004997),(1193,1153024870512427170),(1195,495453140528291910),(1198,572024230469492830),(1199,1121523316177813670),(1200,4686017992406793510960),(1201,3689691126247949647876),(1203,140754200232151),(1204,12685000866),(1205,1148541612185690274),(1206,55617266090229096470249509),(1207,102266460979345),(1210,1153045214162231501),(1211,38387859393796452441759781),(1213,1153045214162190541),(1214,563017031214735420),(1215,136904701575352),(1216,1153024871049216145),(1217,954829648503300180),(1218,120958427021460),(1219,38387453520383686323265575),(1220,69827377725500),(1221,1842018981268070406),(1222,1035944471051493460),(1223,1108012517093875847),(1224,1022420481855627428),(1225,1148557008704086178),(1226,4686017992406457950253),(1227,9408852906269715513494),(1228,127008761372838),(1229,563012082741321796),(1230,110621398472192531379150926),(1231,495453140528439334),(1232,1040450275138142343),(1233,99517145038996),(1236,572024230469156911),(1238,1026943868463816800),(1239,972891881875767367),(1240,123314603042287727034376258),(1241,77380661402821424854696098),(1242,69826371133531),(1243,8275537589216073184804686313168962),(1244,18777536198221792417160497933645725740),(1246,4686022496006420889647),(1247,62129588469808),(1249,140754200477877),(1250,14429888659),(1251,1116994974048518160),(1252,307042076661112988414421516332),(1253,125908847091925),(1254,507923),(1255,53332421550148),(1256,572010485097603104),(1257,1416251146015577968656245512340924377781076034),(1258,56631157776391),(1259,130307430523052),(1260,5839044670),(1262,17114833111),(1263,120960709206197),(1264,122060489080974),(1265,990910679573217461),(1266,9445881522749269713084),(1267,1148536666665402575),(1268,1139529467276443853),(1269,1117015317564457080),(1270,572019282063188035),(1271,572019281996062790),(1273,8523227183),(1274,1842008535035191302),(1275,114361021636741),(1276,1148557009710989502),(1278,140754602655920),(1279,932341889620869256),(1281,792728651904958600),(1282,95119098388615),(1283,508960089911697440),(1284,62129588469840),(1285,4685981960860727042128),(1286,4612231016111485501508),(1287,8412688191693260423366),(1288,563003285440167968),(1289,16912310332),(1290,572025879736918076),(1291,3910984495093021786156),(1293,37783101295547713162223652),(1295,4649056922774018572332),(1297,8389484636),(1299,9150521906049252991096),(1300,1117010915222388856),(1301,69827176046639),(1302,1315106072478261252),(1303,69825296998447),(1306,1040453574210543826),(1307,1121523315238346888),(1308,563017030879158357),(1310,18777455061154226417482989511427604516),(1311,401455),(1313,68725651152941),(1314,3837386691975785865248),(1316,468429892825489444),(1318,1117016417612955768),(1320,8523702366),(1322,309519165997544756919495245870),(1324,279807395833728110513388732462),(1325,990910129817288852),(1326,572024229395554336),(1328,4501496501875354517541),(1329,572025878663061566),(1330,108312969494662),(1331,127008023158934),(1334,69826370846779),(1335,139100570427539),(1336,8154397726069541183630),(1338,1153046311928823977),(1341,9408947493957323702462),(1342,9076798001594171441302),(1343,6530692399777882890320),(1344,1139547059999326328),(1345,74961370777932934717407352),(1346,4169459613796068098093),(1347,127008492937429),(1348,1040450275608494216),(1349,122408425186410819356295234),(1350,119688342092277903713206338),(1351,1121517267924459668),(1355,119860593524848),(1357,120409140920460),(1358,1108004270019068111),(1359,9076838540037124849798),(1362,123709823844559),(1365,139654017433777),(1366,38388006967750141496008737),(1367,990904630581035153),(1368,792713258406576263),(1369,139654017458350),(1373,2150190453584585924434242635448324),(1375,468430992672694351),(1377,1148538315999994054),(1378,55531511914501),(1382,140752589619407),(1383,572025879736934494),(1386,103366441558065),(1387,123709689569413),(1388,125355600846953),(1390,855780146803818641),(1392,4169450606599229276177),(1393,67076786634805),(1395,140203236384913),(1396,92367097765991),(1397,126455112474729),(1398,113811265822856),(1400,99517077823622),(1401,7231862348606625349765),(1402,17114833109),(1403,1121527164602982497),(1405,6308945958),(1407,123709689569415),(1409,123709823836367),(1410,1031445275444158674),(1411,1031448024491663570),(1412,508966138433806372),(1413,69827377872958),(1415,981901280825409620),(1416,127008962322565),(1417,15053034108739421585474),(1419,990910679573217413),(1420,314468809833471633322033012780),(1423,1153061708313141438),(1425,1153045214564884688),(1426,120960776315013),(1428,136348636741648),(1432,563017029805056045),(1433,1013431976714764433),(1434,1116972981131706488),(1435,140203236540623),(1437,123314344747336099095494722),(1438,130857387704535),(1439,9445881514501254799550),(1440,30830043577577798159613956),(1441,563000534513369133),(1442,1031443076219551892),(1443,16040902799),(1445,122060489080982),(1446,1121523316177625223),(1447,127008962683044),(1448,129757741752484),(1449,47834259144711),(1450,69826371108951),(1451,1121499673456427141),(1453,140754200355032),(1454,140204444664024),(1456,139102583947432),(1457,125908511531156),(1458,136903694934200),(1459,76775866384068991396659335),(1460,140204444541144),(1461,9372022468515938549896),(1462,129757741859029),(1463,1031443076219043987),(1464,139102651064525),(1465,62128917299217),(1467,1007678),(1468,127008962543780),(1469,118761685901447),(1470,140752589611215),(1473,16711868600),(1474,136904701567160),(1475,50583239565331),(1476,16711950520),(1477,572025879535558743),(1478,17114800309),(1481,1031445275242807444),(1483,17114800344),(1484,17114800341),(1488,1130524467044843668),(1490,119860794556561),(1492,124809201172684),(1494,5839044627),(1495,21104030014093391959346481739516624959),(1500,6510305367),(1501,104466222612529),(1505,563017029335531597),(1506,563012082741321764),(1509,53332421533776),(1510,508963937866604583),(1511,20605326119329653072614739004164243522),(1512,999917878961578119),(1513,9335034403677772824780),(1514,69826371084375),(1515,8523726910),(1516,69825297104934),(1517,2576128491667288936085707345477676),(1518,1022438075987951764),(1519,17114554581),(1520,4169459615997977272337),(1521,7896165820435117408342),(1522,2150190453584585906418744278794244),(1524,1008926177124515936),(1526,60480119693350),(1527,69825901010991),(1528,16980386007),(1529,1148554259388268664),(1530,262472305979671137239970709570),(1531,247607957346947703477347958790),(1532,572019281593229374),(1534,4686022496006420889679),(1536,119687567288493311217205314),(1537,1135026966690889852),(1539,50583374045237),(1540,563003285440184340),(1541,74961075454353280875823120),(1542,130857387548838),(1545,572013234078015492),(1546,139105000063196),(1547,4169459613797343174701),(1548,5704687624),(1549,468429893160902701),(1550,68726725238869),(1551,1112492474403037348),(1552,33551602663466231138934790),(1553,139102449369175),(1557,9445872501804106473676),(1559,1008905279020638229),(1560,62128917282833),(1561,81919992356949),(1563,1139532216055480488),(1564,572010485164728400),(1565,69827377856572),(1566,4686036006804967399511),(1567,139104932913321),(1568,2150190453584585937947240675246101),(1570,468430992873914404),(1571,1013431976714739857),(1574,68726725271643),(1576,68726724976693),(1578,2535581007851001123897026340339718),(1579,21104030036377521739939958046908498002),(1580,4169459615997977010213),(1582,5152323843582896769329105611063428),(1585,1157562008867946598),(1586,495453140528414767),(1587,508963939410526255),(1588,123709890871443),(1590,572024227046481959),(1591,2435145868011806728196),(1592,30830043577577798159638532),(1593,923346236781568105),(1595,74961370746403335789641848),(1597,119860459266183),(1598,1139541013222121634),(1602,1135033014340387012),(1603,135805055565988),(1604,1368114),(1605,121501739794452),(1606,2535563671855448907461402672087084),(1607,3726688205987186515988),(1608,1139533859148005463),(1609,4649056922774018555943),(1611,4649056921673970106412),(1612,563003285574426677),(1615,990909028627521669),(1617,508963937866588197),(1619,120956212314173),(1621,4575269945379467411493),(1623,9335169515514951745656),(1627,13355376722),(1628,17114833116),(1629,127002116628567),(1630,9150544409203177455736),(1631,1139547059461800056),(1632,1139537711398051893),(1633,51682885386247),(1635,15503482966),(1637,8523571287),(1638,6308945939),(1640,1076480171736342663),(1641,1139531116745236676),(1645,269902968640626434002379194434),(1646,972891882010239111),(1647,1153060607929000143),(1648,65894242622850078675615876),(1651,1842040421409570860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94413181e31955 0xec410580bf84a6 0x82e10e88030c0e 0x29d465d89990fa1) (w 0x5dc11782c504be 0x874128829b04a6 0x1b545ed8cc285f3 0x113422a86690c12)) (q (w 0x30ec06980d902c2 0x20b43ab88cd0c2a 0x1a6c34282f904e2 0x9440f1829d0d3e) (w 0x196c2f6852704a6 0x15c3f0820b102a 0x200c001823d102e 0x87414388130f46))) (q (q (w 0x94c0f18be48007 0xaa202bc21d1086 0x82e3f0861712ea 0x220211ec4731549) (w 0xc44d742a988de 0x1854138824907fe 0x11241d988170bda 0xf3c1fa8a970416)) (q (w 0xbcc14585cd077e 0x205425e80ef1096 0x82e0c987bf0bde 0x82c0e984730f59) (w 0xc00281930f7e 0x1912105c2871026 0xc4195428b81e6 0xbdc1d9824914ca)))) (q (q (q (w 0x74c00688d1152e 0xbdc233831e85ef 0x12941448439019a 0x1410587d1138a) (w 0x8f454b420b8006 0x278a11ec1930f7e 0x1efc2b8823d08c6 0x11bc26b42f78326)) (q (w 0xff457f823d090a 0x1efc17b83bf079e 0x82c22287d10326 0xa1c4098003000a) (w 0x82e1438813063a 0x2bac17884e70599 0x2814428423d95b2 0x3f40a2872d0a0a))) (q (q (w 0x344d180d10872 0x1410587e10512 0x12bc0a140038006 0x2041da8851002a) (w 0xc441b580b30172 0x82e07a806f0116 0xbd40b7807515e5 0x2714006820b03a6)) (q (w 0xe001876682df 0x6ba166caeb01bd 0x4ea17bc07500fe 0xd2a17cc13f0736) (w 0x37448842218442 0x1f5c0c987c4863b 0xaa621182a8863f 0x8ea1a5cc511115))))) (q (q (q (q (w 0x9d461d823b8386 0xb6406a876a86d7 0x234420a40d58faa 0xd1e01783468737) (w 0x1f1a1d8c7070f95 0x21c41f044139922 0x144632785968a0b 0x2acc2cb839d1185)) (q (w 0x19544e14571834e 0x10ce21980188b2f 0x17be11b80d317ed 0x2d2a304c5730689) (w 0x1d2c3f2460d8962 0x18f624e811e8c2f 0x5a330c2670f8d 0x2392335cc9f107e))) (q (q (w 0x1bec00b46718c9e 0xa643a44673964a 0x1a8e2e4886c8d13 0x1cca35cc7511345) (w 0x1b6e37c82171862 0x205a35cc4390d71 0x1435c88b90db6 0x96c21487e708ca)) (q (w 0x10a43f38465000a 0x196442d46b98fae 0x1b6c23287e68db7 0x213435c87d7000a) (w 0x2daa35cc5d30d72 0x257c00d81f900a6 0x1ae43b646db89ce 0x1ae412e8b848d73)))) (q (q (q (w 0x11ac37d46b98eda 0x1f1412e88fa8de3 0x92235cc5d30d72 0x1db2114c22901ce) (w 0x9744bf46b98d72 0x1bf62a889228df3 0xcc2382c6710d71 0x1c1e197852b19a2)) (q (w 0x1ed21a5c9450695 0x211c36d46618cc2 0x62627385d30312 0x2d6a36dc58b167d) (w 0x25345bc47118842 0x1cb64c789a08e33 0x114c2a8896d1435 0x108435184108e6f))) (q (q (w 0x132c216845e8d47 0x1d2656b80328e73 0xedc1d98aff0f1d 0xc5c4c7832e8e9f) (w 0x1d4e0078ce08ea3 0x1c1e028805d0e0d 0x1dbe00285d310ad 0x119c204c0150811)) (q (w 0x10223b8c47718d2 0x139c38c44098032 0x1dbc31d80048e33 0x1dce213876e8c77) (w 0x26445ab820d02e5 0x11040f98529106a 0x96427482890582 0x142e982a7034e)))))) (q (q (q (q (q (w 0x2d3465b801a82e7 0x5cc3ec84e70c76 0x1dcc33087b50782 0x170c497401b87ee) (w 0x14bc11f82b710fa 0x10e40c281331172 0x6c149875d052a 0x9642e989c3171a)) (q (w 0x1f1a00dc005001a 0x10a43b7801b0842 0x24bc43e401b8ede 0x1d4a099c8510582) (w 0x10843ad4173802a 0xb6211fc76f03e7 0x2e3435c42938842 0x6e00d8cbb000a))) (q (q (w 0x14ac1068c5d0a21 0x61445c8071062e 0x223449b8823002e 0x22b412d82870512) (w 0x18ec31485d3000a 0x6c11f87050c0e 0x109c21087b2802f 0x8fe2cb80048037)) (q (w 0x5c1ec82930ba6 0x109c3e142958ede 0x1dbc14a801b0e1e 0x109c1494017802e) (w 0x8bc66081f28037 0x1022149cc3f002e 0x2d6a14ac46d0902 0x1022149c2930caa)))) (q (q (q (w 0x5c2153c46908f6 0xbb438c836712a2 0x6240d38609068a 0x5c1178b690df2) (w 0x10ca0c4c4e70526 0x1bc417e41a78456 0xbf600c800b0312 0x3ec1f880c50835)) (q (w 0x3161eb85d30bce 0x12ec0a080cb0361 0x7d428881ff022e 0xa4c32783d70ba6) (w 0xad42e784110eba 0xbf406286f90c9e 0x179c0c48019034e 0x1442062cb5b0ba6))) (q (q (w 0x3dc3ae81f50c92 0xad41a88411062e 0x174c2f386f90c9e 0x2a7a062c0c516b6) (w 0x1be41c780cb8e5a 0x174c062830f0b0a 0x5c37c82a4818b 0x2fa207bc29305b2)) (q (w 0x12bc5874117895e 0x114c2578c02834f 0xe3408b81a7098e 0x102c50784850742) (w 0xa4c2e980f70626 0x69e06285c90312 0x2ea20d8c5d31539 0xc4c20581b1095e))))) (q (q (q (q (w 0x21ba0d8c5c90ba6 0x14ac35c81f58aea 0x121418b805d17be 0x17606281a71752) (w 0xad428881ff0275 0x4ea0ffc3170a56 0x7fc02c86370536 0x1ae202cc4850bda)) (q (w 0x110c02e80590c9e 0x2ea42e985e716b6 0x69c2e18149018a 0xb5a02cc0c51752) (w 0xfb458b84470186 0x2c5c37882d680bb 0x2ea402c846b07da 0x3140d385c902ae))) (q (q (w 0x19f465d87c880b3 0x1be45cc86b90eba 0x19cc22481890362 0x14aa062c0c5034e) (w 0x50c1cc838d19ba 0x31438382b5012a 0xd242e985e716b6 0x1661438059061e)) (q (w 0x16414986f90ed5 0x19cc2e4875080b3 0x3dc175847d07da 0x25614380590ba6) (w 0xbc0168365025d 0x14407983410066 0x1a8c5c28a370576 0x3404a83130e22)))) (q (q (q (w 0x2d6a016c6f900b2 0x942016c02d0cb2 0xffc1fe838109aa 0xbe00b821d0a16) (w 0x10a43e385e50f65 0xb400d8421084e 0x94a019c0170526 0x5c10e8033005e)) (q (w 0x114c4a18286805f 0x109c21487c70f66 0xa4c016801b0842 0x1c12028c02f0b5e) (w 0xf043da87591976 0x109c214802f00a2 0x15d45c5402f805a 0x1edc3ac8af70e0a))) (q (q (w 0x6c21384290f6a 0x1460178293005a 0x1a6c36f853b01bd 0x78c416827504e6) (w 0x32643ee884304a6 0x87428585dd00a2 0xa4c016801b0852 0x2aaa028c02f002e)) (q (w 0x3c406082c105f2 0x59413b88511146 0x19c4416890d04e2 0x139c58885af04ba) (w 0x1d6c0198af708a6 0x331c3e387b30f92 0x10a400b822f00a2 0xb400d8421084e))))))) (q (q (q (q (q (q (w 0x1200bc02f0526 0x22ec429401b84b6 0xbe23986fa805b 0x1e62019c3d10e9d) (w 0x140c60f82ed0c36 0x16f42f48169190e 0x2e2c3da40518bce 0x4ca02cc98d0f66)) (q (w 0x20b4486827102ca 0x16ec22985ed001a 0x9742f385c10b7a 0x94c28983fe812b) (w 0x87400b87db01be 0x2543e383c1000a 0x2e0c32a82d900b2 0x55400b825d10b6))) (q (q (w 0x96c0284059800a 0x2fc11c405180b2 0x2d9416c4059846e 0x201412e85e90caa) (w 0x37c5b287c6812b 0x14cc12e8155012a 0x20143ff4095850e 0x55400b80950fb6)) (q (w 0x9742f48655050e 0x19f422a89d2812b 0x17b429984e30b02 0x1ed43dd87890183) (w 0x2e2c00b87b902aa 0x2544c687b50f86 0x19541438155002e 0x1f2204ac25d0bd2)))) (q (q (q (w 0x1fcc3f48c3d16ca 0x55400b80950fb2 0x17a432a828700a2 0x15dc060405184ba) (w 0x3061e08794812b 0x152a062c47f1649 0x137c26c83b70936 0x2d207bcb7d083a)) (q (w 0xf41f740b58bb2 0x1201ec5fb08d2 0x1dc426c41338512 0x4ee32c8429159a) (w 0x127c2a583b712f5 0x19642148acd0276 0x55e1a18c2a8277 0x5c3b08c3d03e5))) (q (q (w 0x6263b3813b0eba 0x1dac0f984271845 0x15ec10441898312 0x120d3c5a30b56) (w 0xfdc1ec8259054a 0x4ec47e82670ed6 0x20b413882c48363 0xaac0d88b8d000a)) (q (w 0x23f40c4876d0c9e 0x1654300896e8313 0x6260c481f28363 0x6c632781b113f9) (w 0x28e42ab8a8b159d 0x1db42f68bef0d3e 0x1d8c3aa82a50362 0xf6400b87610e6a))))) (q (q (q (q (w 0x9cc13a82710e2e 0x4ec3ae8767105a 0x89c151892e8363 0x2d943ad41f38512) (w 0x96445b876d187a 0x1d840a281b1000a 0x4ec3ae8189002e 0x2e0c47141b18ece)) (q (w 0x1d7422981b10992 0x7fe0c488b70276 0x123c2448a071115 0x96e22984c917de) (w 0x9cc12d8b5d0ed9 0xa9441685d504ea 0x6c40ff8259000a 0x1d843b1875507b2))) (q (q (w 0x4ec3ae8189002e 0x6245cb41b18ece 0x50413d8a7083ff 0x4ec0a2875c84b3) (w 0x9de14d883684b7 0x1db43b380170ec2 0x2e2c3ad429383fe 0x5c3b085770547)) (q (w 0x962152c76d0ece 0x244152838b096a 0x11ac12d854b0e2e 0x4ec3ae873508fa) (w 0x7fc0d887590c0e 0x2a3c15142598526 0x1d9c00b87610aee 0x82c4718ace84b7)))) (q (q (q (w 0x1db409d875d0e6a 0x1d9c00b876103fe 0x3ac36e81450e2e 0x1db412c825b0df6) (w 0x4ec3ae818903fe 0x257212cc1b10eb2 0x2344057429391c6 0x11ac264848511c6)) (q (w 0x1d7439a844908fa 0x6c43ac81ff04b2 0xa4c3b040af8276 0x4ec3ae8767002e) (w 0x1b742f688670eda 0x1d743b6825b01d6 0x4ec0ff80af0df6 0x2be0c481b10eb2))) (q (q (w 0x1dac32a818912cd 0x11a40ab413b815e 0x334c17881568363 0xbac148887682af) (w 0x195415381570a96 0x1dac09d8b610312 0x2c1439d4157815e 0x17842dd85bf03ff)) (q (w 0x62432a847f0ed6 0x2bc3b5813b16c2 0x2d82057c157067e 0xdda09dcaf513ba) (w 0x11f417589cb0ade 0x1410d870882af 0x1d6422981f3125e 0x25a415588ed02ae)))))) (q (q (q (q (q (w 0x2ec107821512de 0xe841d787170106 0x1dac3b387350ec6 0x1b920c4c76d0276) (w 0x31cc47b832d0a4a 0x21842428ad915d6 0x55c3ac8453098e 0x8544b782ab11da)) (q (w 0x20c05d8203041e 0x1da42ec876b0e6a 0x10641994157815e 0x30c4229875905d6) (w 0x55e3b581570e2e 0x2c94301805f0db9 0x1d6424283cd0832 0x30c40a284530996))) (q (q (w 0x55c1b283b90e2e 0x1dac3b385d90312 0x296a02fc76d0276 0x40c3ac80d105d6) (w 0x30c40a2844908a6 0x11f420c860282af 0x12dc079865e8313 0x1d436e82158556)) (q (w 0x1940ab871700de 0x4ec3b5876700be 0x20b4002405f8eda 0x97a03ac2710512) (w 0x9ac160812f0872 0x1d4618871700fe 0xe1c3ac848308a6 0xe5c10a80f50dba)))) (q (q (q (w 0x1dac25e87350556 0x152c25980af0276 0x325c41641578ece 0x142db85590437) (w 0x34421c8c09123e 0x1b740e7807f024e 0x85407a814100ea 0x43c32387590892)) (q (w 0xaac5ef89290c1a 0x55c1e985ff095a 0x4ec3b5876300be 0x17e3b687670bb2) (w 0x143af80ed1725 0x11243b38c5512fa 0x1d5413186bd0c2a 0x1a4418084fc82af))) (q (q (w 0xa8435986b70d3a 0x16bc1df88b302ae 0xff43ac804d03c6 0x2ee42008afb107a) (w 0x33343b18755104e 0x4ec3b5805f0eb6 0x1d6c41e82510eda 0x194c3b3415780be)) (q (w 0x1d541a684c1039f 0x2ddc243848b0ec6 0x96609d876b1086 0x37c06385130f41) (w 0x9544ec804d04b2 0x4ec3b5876316ee 0xb9212cc4870916 0xf04063861109e2))))) (q (q (q (q (w 0x16c41a78252818f 0x21ac48b8029018e 0x114c06f80c1087a 0x1584521818c818f) (w 0x1acc34e869708aa 0x135415085130a32 0x17c4132825303c6 0x122c24382590b62)) (q (w 0x1d8c09d876b02ae 0x1db402f875b0eaa 0x94c10e81ce831b 0x18440e28a1f03c6) (w 0x1d8c3aa81cf8c2a 0x99651f83aa84b7 0x4395804b0145 0x16a412984fd0412))) (q (q (w 0xa842c4819b0446 0x244a051c76704ca 0x198c1e48bad0a2e 0xa841118253003e) (w 0x1d9c202875504ca 0x1acc38186750146 0x1a7434c868f0d4a 0x115425f84c11802)) (q (w 0x122c243825904b6 0x1dac02f875b02ae 0x1d543b1876d0276 0x34400940a3831a) (w 0xbc4273850101fa 0x11242608ad915d6 0x2bc3b4813b0ed6 0x1d640c680a3039e)))) (q (q (q (w 0x1d8c3aa8259018e 0x122c3b6813b0ed6 0x17c3ad8157090e 0x17e1d089248027) (w 0x1944251841d09b9 0x28e3b680130eba 0x4c3ae84ab0ed9 0x1d643b686511646)) (q (w 0x1d74051875b0326 0x28e05787690026 0xd9405680070a95 0x1d6c051865109a6) (w 0x1da4009875d0326 0x1d6c07b876d015e 0x194405787690326 0x1e3b680130eba))) (q (q (w 0x1d6400984230eb9 0x117443140ad800e 0x1d7432882ab0236 0x1d6405680a30026) (w 0x152a003c76d000e 0x2b641db83b3105e 0x5f444d40138ed2 0x13d41f240a382f6)) (q (w 0x4a41468088815b 0x172044c34303e2 0x152c2fd84af10f6 0xf3420c8b710cf2) (w 0x1dac38d8c370eb6 0x97a02ec7590e6a 0x1d7c4c08b6301da 0x185433e871704e2)))))))) (q (q (q (q (q (q (q (w 0x196c2f687351862 0x1d9c3148607097a 0xdca063c0af000e 0x1544242800517fa) (w 0x1d7c56c838713be 0x31c224844d1396 0x1d9c2f687630eaa 0x31e0578769000e)) (q (w 0x22cc5dc804d1841 0x2bec47c8b8b159e 0x18a43b1875b11c6 0x31c00385ed0ece) (w 0x2c1c01984d6818f 0x1b72019c82f0846 0x31c3ae8423005e 0x31c3ae84230efe))) (q (q (w 0x31c222875c8237 0x261c5f6411b8236 0x15dc4ae87df0d76 0x124c14f861e8253) (w 0x21bc58586f50f3e 0x276209dc5ed17aa 0x1a4c365830b0cda 0x15fc2be810702fe)) (q (w 0x55e2f681290276 0x55c57583170479 0x1da43b187550086 0xf643b38007015e) (w 0x31c3ae84230c0e 0x5c20bfc11b0eb6 0x15ac23786dd0f5a 0xccc28088cb0062)))) (q (q (q (w 0x4c1788b4f09ce 0x108c3b48ad915d6 0x304c31889d88027 0x55c0838001009a) (w 0x5fc00981290276 0x31c3ae811b0eb6 0x1d8c3aa86070bda 0xf643b38007015e)) (q (w 0x1da41ec805d0003 0x10645bd4013815e 0x1da4000871b0eb6 0x4c33983d9015e) (w 0x1c6c3ad84190ece 0xf6405787690002 0x6000876b08fe 0xb7c1ef883107c5))) (q (q (w 0x263c3ae83bf065a 0x2a7c322839b0086 0x1cd43b187551066 0x176c18980010eb2) (w 0xcfc1c7839909ce 0x233c19283790692 0x2bc3b48ad915d6 0x24b2009c0070c52)) (q (w 0x3742da85b3191e 0x155462c84f880bb 0x41e0008758818f 0x166c263844b1631) (w 0x1d5431b86330afa 0x15542a980070ec6 0x17cc31683908237 0x21436e41578bea))))) (q (q (q (q (w 0x19a402185070216 0x28bc445869f06f2 0x4bc09581570b52 0x13d40ae80d101ae) (w 0x1d8c3aa8235046e 0x17cc2d885550aa6 0x1dac08d82910bea 0x1c29c84c70892)) (q (w 0x16a2042c0af0ed2 0x2142a6857f145e 0x46c2fa85550ec6 0x2bc3b480070a72) (w 0x1ac413c882a810b 0x17cc2fa80851362 0x1d8c3aa811b0b62 0x1d72042c555000e))) (q (q (w 0x153c3b58085035a 0x2e92042c551020e 0x5040798925021e 0x35e39a814304f6) (w 0x41e46a88090a95 0x46e229879f05c9 0x1c5c1a983af179d 0x1dac46a81070a96)) (q (w 0x418687590236 0x123c47185ad0b66 0xa043af851b0912 0x1d843b389ef0aee) (w 0x1c31482ff0eaa 0x4189843a820f 0x3b40024107820e 0x15fc51585a881db)))) (q (q (q (w 0x202c01b87ba8237 0x11d412b81c682af 0xdc1fb84130e7a 0x2d54317812882e3) (w 0x1ee43df898d17ae 0x99c3dc898304ce 0x32ec0b8875882ff 0xdc0b8c17f04ce)) (q (w 0x644120819482ff 0x58e0b18004831b 0x120d6c2430009 0x91400241c7848e) (w 0x8f613e8004839f 0x12120c2490009 0x8bc07842438496 0x3a6074800481e3))) (q (q (w 0x12071c0e30009 0x3bc00240e781ce 0x91612b800481df 0x120b3c1670009) (w 0x5a40024227844e 0x5d6117817482d3 0x12123c9910009 0x231c0024249938a)) (q (w 0x95e57880048497 0x1212cc9850009 0x2e34002425b87ce 0x99660f800484bf) (w 0x30ba13ec65d0009 0xab40024289845e 0xa8e4b580048527 0x12152c9a30009)))))) (q (q (q (q (q (w 0x29bc00242a786da 0xad64438004855b 0x73216bc22f1981 0x223c00241cd845e) (w 0xb9621c8004845f 0x1217cc4fb0009 0x5bc00240d581aa 0x8a6114800482df)) (q (w 0x1217ec7370009 0x63400241f383e6 0x1f0400b87b8800b 0x83c4b48110831b) (w 0x12a426d4111801a 0x83444c420f8766 0xa3c428875b058e 0x188a147c6570e7e))) (q (q (w 0x9c41478bd30bf6 0x1ecc23c820f105a 0x13f2035c06b0cae 0x19c04e809f1112) (w 0x1a3c07e80ff028e 0xa7c333869b0cfe 0x1f3425e87d11086 0x9d4139821d01ba)) (q (w 0x1ecc03582d9105a 0x8744168275192e 0x1ecc03582d90f9a 0x217461982a4813b) (w 0x2f0c3c6873f0f9a 0x209412883850b6e 0x17b43d984bd0c6a 0x1cfc04e82a3063e)))) (q (q (q (w 0xa9204fc06b05b2 0xdbc199420f81a2 0x24d409684d1099e 0xb9443e8211021a) (w 0x1f3c22482c103aa 0xb642308075054a 0x91414f829b00d6 0x27c10780ff00ca)) (q (w 0x1cfc04e82a3063e 0x1022035c75b0f66 0x230203ac46b08fa 0x11f404a87c905e2) (w 0x5c3e5878d0f9a 0x1f2204ec607110a 0x3ec04fc2f1012a 0x16fc3c687cd013a))) (q (q (w 0x27644280170f96 0xa1c04e80510eb5 0x2e243e34051910a 0x1f52028c8eb00a2) (w 0x14647580511126 0x1442ef82190eb5 0x2aea028c8eb0e7e 0x28ac15c409d8dea)) (q (w 0x2ff42d28c4d04c2 0x1e7c4378b0b1876 0x99c3e541d58bda 0x9bc3d4418d831a) (w 0x264594420f80de 0x8661d9860a8133 0x323444582e10df9 0x2a22137c551183a))))) (q (q (q (q (w 0x20ec05a428f883a 0x2d625184dd0432 0xa8e1d083af1815 0x2f12152c5d914f9) (w 0x10642b142b982b6 0x2c9465e42e1879a 0xf3420c89e685ff 0x2c9407283408617)) (q (w 0x107459283ba861f 0x10741e683ef01ca 0x118c14580188683 0xd1a00cc34108de) (w 0xa2e1f5832b17a2 0xa2c1f882f30775 0x102410c88d10942 0x118c1e6841d001a))) (q (q (w 0x6600c834108de 0xa2e57d84f30801 0x74a094c5370251 0x10c35f812b0216) (w 0x87443c84fd01a2 0x6f434b8a170d1a 0x11241ab82710b4e 0x295430f88e11876)) (q (w 0xa7431884930922 0x1e5c479828b053e 0x181c3ac87890f76 0x17b409487b9097a) (w 0xa2a095c7b30f7e 0x4ea179c8f30c62 0x1eec179813b9716 0x17b409487b90f12)))) (q (q (q (w 0x32ec09587b48683 0x1ecc09487b90682 0x6ea094c7bf0bda 0x99c0b6412b837e) (w 0x6ee2e081c682db 0x6ac39789c71405 0xd060b48508838f 0x79e0f381eb11bd)) (q (w 0x21fc62280d306b9 0x138c29a892d09f2 0x16c430941eb843a 0xf441e781728687) (w 0x23e44228c1282e7 0x3641a2c48d15f6 0xd262de8a7a868f 0xbc63b434d8972))) (q (q (w 0x86421182f10efe 0x2dba017c7e3105e 0x83c195434f81ca 0x244513827b0726) (w 0xc440b9420f876a 0x83c03a83ed0ce6 0x204c17888d3069e 0x83e01781450e5e)) (q (w 0x196c16b89010ff9 0x85c0598123058e 0x206c076848d0ed2 0x71c4948b9310a2) (w 0xc44037840902e6 0x12f440988d30116 0x1f4c01781450e5e 0x19aa045c20f0832))))))) (q (q (q (q (q (q (w 0x4d2091c1d305ee 0x48c037808b076a 0x514397881311a6 0x2c428a408b805e) (w 0x9fc0868393024e 0x244513896f04f6 0x22c03a83e9076a 0xbc0a2872f11a6)) (q (w 0xe4c28a408b841e 0xed446980b904f6 0x22c09e80750122 0x2c601781450e5e) (w 0x2144134865b058d 0x44405b88c3024a 0x11fc1da80910162 0x394085813d00ea))) (q (q (w 0x12f40a2872f0116 0x2cd2045c8d3005e 0x2de07280b181d6 0x4600880091669) (w 0x1f8a072c0770ed1 0x204c24284a91212 0x2422088c72f0116 0x22c409881b091a)) (q (w 0x48e5b187d30e5e 0x504465839d0691 0xcfc17887a90216 0x48c1558af501ca) (w 0x4408886e90fc6 0x3212008c0b70132 0xc9c1fa8b4508fe 0xbc419f80b70022)))) (q (q (q (w 0x1c40e681328023 0xc41ba87a9025e 0x2f740b988bf0a02 0x1d409e82f11726) (w 0x1d409e80b10022 0x1843d440118022 0x8a400280ef07d2 0x15cc3cc81cb0482)) (q (w 0x23d43d4400586e2 0x90411480ef07d2 0x172c002861d195e 0xbc40b48341117e) (w 0x22fa002c7690022 0x3b45ee876902d2 0x1452002c00505e2 0x2fcc1a48395071e))) (q (q (w 0x4417888cb0556 0xcba018c07508fa 0x1f4c20c8061861a 0x4404582f10b3e) (w 0xc440d8449005e 0xbec3b4403180ea 0xc5c09e81d301d6 0xbc427388cb0d2a)) (q (w 0xfea04cc0310022 0x122c2bc830112ae 0x34404580fc8163 0x22fc01882f117ba) (w 0x7c34440b782b2 0x87441485a1003f 0x201c3d38813016e 0xbc00288190116))))) (q (q (q (q (w 0x272c3e980990ffa 0x275400f40318062 0x26623f89ca8117 0x272c20c8061195d) (w 0x46018801105e2 0x32fc030c48d1201 0xb5c3fe8813005e 0x443e98031000a)) (q (w 0x461da8408800b 0x1da2017c47d155d 0x9c441640b7815e 0x1d6432b825b0c46) (w 0x245418440e58002 0x15dc2d188bb0752 0x153c60a40eb8a6e 0x134072875d01d6))) (q (q (w 0x8b44ae82810bd6 0x1d8c05787690a6e 0x2b3c0b6876b0eaa 0x1c3b380010eb2) (w 0x1fc074812e81cb 0x2f6414d814281d3 0x5dc54f883316ce 0x1b941898325073a)) (q (w 0x139c5b085db119e 0x3ae00386290002 0x1dac00381f5119d 0x1664319411181d6) (w 0x64c3ae845311c2 0x17b4088875b0876 0x1c3b380eb0ed6 0x43ac80170ed2)))) (q (q (q (w 0x107410c80ca81d7 0xc4c2ed84e71076 0x39407587608197 0xc4c27382ca81cb) (w 0x189463e81428223 0xa1441984150b8a 0x1cd4171854b073a 0xc4c2ed84e7090a)) (q (w 0x44437288cf03f2 0x1e7c5d7411181ca 0x2c2c244848f11c2 0x1c00987670bda) (w 0x1d6422987550ec6 0x1d74088876b0002 0x39446780cb0aea 0x3741aa831c8223))) (q (q (w 0x46c5e681b48247 0x20b415a411b8aee 0x141c0fd80f30dba 0x138422280cd0a96) (w 0x1d641bc83810a36 0x121420e8b330002 0x1d843b3857701ca 0x754307885d0222)) (q (w 0x10b43ae87670aee 0x1d543b1845308ae 0x43ac83f701ca 0xf82092c1110ec2) (w 0x148428d85b30146 0x86421584950702 0x1d641fb87551296 0x1d8c34b86ef0002)))))) (q (q (q (q (q (w 0xa7c34f8a8b0eba 0x15dc3cf883704c2 0x18540e287550ec6 0x4943b388e10bda) (w 0x496088876101ca 0x4d651581db0369 0x15943638b1302a5 0x1d720a0c6970d42)) (q (w 0xe841d781539296 0x1a944b085a30412 0x1d5437a86970282 0xfdc00087590aee) (w 0x1bd42b241418ec6 0x50419a837d0b46 0x305c29e41418aee 0xba41f041b586fa))) (q (q (w 0x274c36085b307be 0x7362bb84bf151a 0x6fc43283a102a6 0xfdc3aa87630ab6) (w 0x43ac8577036a 0x1d741d481cc82a7 0x54c2d183a11296 0xfdc3aa8763036a)) (q (w 0x54e2bb80010eb2 0x272421a829f0c69 0x4d41be896106b2 0x15dc0a981410236) (w 0x39427487670eaa 0x2bac09281110ec2 0x44600380b70222 0x46e0008ae90875)))) (q (q (q (w 0x153c49088c9122d 0x1d8427385d70a02 0x114c06082df0236 0x3940c9875d11c6) (w 0x1d64088875b02da 0x285a060c0b70002 0x396131825502f2 0x1cd4105825702dd)) (q (w 0x11243b38c310e2e 0x1b142c941118182 0x1d8434185770b02 0x16cc16f8b7902c2) (w 0x5640e0802b0b5e 0xc741f083e5112e 0x1124274811101ba 0x1d6400387670182))) (q (q (w 0x4463ad80130002 0x44424680eb0599 0x1d6405780070ed2 0x64c05b40eb8002) (w 0x3ac3ae80010eb2 0x2c2c2ac891c816f 0x11243b188e11312 0x1d843b385770182)) (q (w 0x1d7405b875b0196 0x11e43b5411181d6 0x3ac3ae80c10222 0x119c2a54111800e) (w 0x3ac3ae80c108ee 0x155c38585048237 0x1c3b388e10aee 0x1d8422487550ec6))))) (q (q (q (q (w 0x1d6408880dd0196 0x30423c876b0002 0x3ac3ae811b06f2 0x1a05bc0b70eb6) (w 0x15dc0f040078c52 0xe8c58c40c189c6 0x1d8c26586390197 0x31c50389d10eaa)) (q (w 0x43ac80b70ebe 0x1c4f9876c81d7 0x1d8c58c8bd68223 0x31c075848f0eaa) (w 0x1db44e880b70ebe 0x1d640098a07000e 0x942075c7670002 0x2a4135411b8446))) (q (q (w 0xe7c02f80d7052a 0x2b842d582490e2e 0x4ac0ad88510ed6 0x28f452c81b90abe) (w 0x1214318811b1116 0x2dc3af81070e6a 0x3ac2be857f0aea 0x1d543b38a070ec6)) (q (w 0x1c3b6801313a2 0x3f2054c0010eb2 0x132c2cd84f707ba 0x1d7c07580a90992) (w 0x1d640098767016e 0x16d412940a98002 0x176c2ba853102ee 0x1d8405484e1020e)))) (q (q (q (w 0x1c3b680130182 0x2dc3af83f70ece 0x1d8c3aa80010eb2 0xe8449287168183) (w 0x16942d18203040e 0x92458c829f14b2 0x297406086350dea 0x281c05485ad00ba)) (q (w 0x1d543b1801313a2 0x1db43b380b70ebe 0x2a60008759000e 0x168c08885550411) (w 0x2a2c26186a70b52 0x1c040a287550ec6 0x1d9c003876d0026 0x30605480b70ebe))) (q (q (w 0x80c04282491249 0x23545d285a90b46 0x1d7c3b38aad0ed6 0x16b40a28717016e) (w 0x2a400980c10c66 0x31c06580070eda 0x18cc31c85ad0be6 0x1d543b187010182)) (q (w 0x1db43b380b70ebe 0x7ca060c013000e 0x17c4b780c78bfa 0x32aa02fc7350492) (w 0x37418e88971262 0x166c470876b00be 0x51438b8763098a 0x15fc05480010eb2))))))))) (q (q (q (q (q (q (q (q (w 0x1c3b687670182 0x16ac0ad820880bf 0x1d7c02e808509f2 0x2160008759016e) (w 0x21412480e90db9 0x2cec3b586a90522 0x17c263844908a6 0x1c5c10587550ec6)) (q (w 0x1d640098735028a 0x15fc2be80a90002 0x1c3b687670182 0x9ac061892480bf) (w 0x152c041812f025a 0xa4446a8295174a 0x13041cf89430ed6 0x15d402f84850c56))) (q (q (w 0x1c5c00981070182 0x1d7c39a80a9028a 0x1c3b68767016e 0x11e433e876a80bf) (w 0x21605b875f0892 0x20ec054c2191295 0x15440ea85770ec2 0x21407b86570ed6)) (q (w 0x1d7c3aa87630026 0x1c3b68767016e 0x189a003c05f0eba 0x192c462854703fa) (w 0x714159401388f2 0x21630783e480bf 0x2bc3b48ad90875 0x600080b7000e)))) (q (q (q (w 0x206c003c155015d 0x1f5c13387c5006e 0x2bd422d40af97e2 0x2bc23c8cb8816f) (w 0x3040b8806a8183 0x1c22d40c197e2 0x337c060cbf10182 0x20bc0d940c38cae)) (q (w 0x86426f40cb8846 0x108c23886570362 0x30432b80c30196 0x30e10680008183) (w 0x188a065c25d0001 0x237a06bc62113ae 0x2074c29f18da 0x239c30a40eb82ca))) (q (q (w 0x41e229891e81ef 0x13f2088c5751679 0x1a2c2918c19008e 0x1f5a08dca2d0d06) (w 0xa5a092c7c504ce 0x87408d412b8626 0x23ac02885e2826b 0x59c00040518caa)) (q (w 0x54e0cb80008283 0x20aac1330485 0x614000416382c6 0x59e0b4800082cb) (w 0x1fc20b4c1830001 0x14dc06f416f800a 0x196432787e682e3 0x3de07b875682f3))))) (q (q (q (q (w 0x45a0c1c26114d9 0xf44684117896a 0xf618a83cd16e2 0x2ec21f8365001d) (w 0xafc097812713fe 0x26a2007c07f0576 0x155c5054127853e 0x65e00b87ca830b)) (q (w 0x205c3fa899b1001 0x17e44f241b1903a 0x6460c880008367 0x103a00dc01b0001) (w 0x5b40ab41bf82da 0x73600b8c6282af 0x63208ac22b0229 0x129408b418d8762))) (q (q (w 0x76e2ec8320822f 0x25d20afc54502bd 0x11cc62341e18846 0x2d620e80b483eb) (w 0xca0fcc80502d9 0x160c44e403391a6 0x2f616980bc83f7 0xef206dc2cf01b5)) (q (w 0xb4c13641fd8962 0x81e10880008407 0x2105c2130001 0x914000420d842e) (w 0x62e0c58000841f 0x203cc0790001 0x1b4000407380e6 0x1c6038800080db)))) (q (q (q (w 0x20c0c1810001 0x1dc000416b82d6 0x63e0c7800080ef 0x4ea000c1950001) (w 0x79c632413b81be 0x13d404288b4832b 0x1f0a042c0dd0246 0x8411c41238252)) (q (w 0x642010c0d901fe 0xbd4020412982ee 0x12943d9404182d6 0x55607681548423) (w 0x16cc1ff85170a45 0x55610781548427 0xfdc16b80370319 0x85e0138160831b))) (q (q (w 0x44a111c8691649 0xc2c1118ac308d6 0xc5c0b2852a8227 0x139c0b5893a8453) (w 0x8b606585e88457 0x74a120c0cb0bcd 0x50c085810d0126 0xa443f4093827e)) (q (w 0x1a5c3de40298056 0x15443a08c51021b 0x9160368ab0827f 0x58c0a942518102) (w 0x14e0c08053036e 0x18042c68207036d 0x6063208643058e 0x16340db80eb1255)))))) (q (q (q (q (q (w 0x47c32186010812 0x47e273800d0c82 0x95636d863d0811 0x1022029c053031d) (w 0x7841e184a7093a 0x15a40758502831f 0x72c0e8815281d7 0x7460de851e8397)) (q (w 0x7861cb860d0811 0x102212bc42f0861 0x93405c8083011a 0x2e64ee87e4811b) (w 0xb0410380c30525 0xa44148962849b 0x4cc126425b8aae 0x74a126c2ab041e))) (q (q (w 0x9140d7825d80e6 0xb0416a8121023a 0x183c4dc411d841a 0x1f42090c44d08aa) (w 0xc5445041af8a6e 0x6b412185cd05ca 0x9862b68408848b 0x9a6038807703a5)) (q (w 0x74a135c0d1020d 0x6bc1d840418082 0xaac49c41af84ce 0x99e0a98159119a) (w 0x6dc28e8b4711ed 0x12dc13382070186 0x99e2ec800d0556 0x1dc136c21503a5)))) (q (q (q (w 0x99e133807780e2 0x50c0b581f70321 0xcb419984071122 0x74a0fbc40905da) (w 0xe5c19680f505ea 0x7de25b81f7061a 0x5ac46680f1194d 0xda41b2850902b2)) (q (w 0x1ab2078c36306ce 0xe3c0e9834902d6 0x3c40f0840901ea 0x2340e940f1896e) (w 0x26ca0b5c20d13ee 0x7dc10380c3057e 0x8540fe80f102d6 0x99c2ec82ab096e))) (q (q (w 0x102203bc077001a 0x19340f781db0366 0x8344fe40f1801a 0x1c920d9c2910c9a) (w 0x20e40a28107010a 0xee4008408581ba 0x1e40b5c16b0023 0x7f4410808503c3)) (q (w 0x17644ee82ab042a 0x9bc2bc802c810b 0x319c05c82730aa2 0x1f643ab805d1836) (w 0x2143ee87db0512 0x21c03b86e10006 0x287c2d98c66805b 0x5dc16c88df1812))))) (q (q (q (q (w 0x1e44fe81910c9a 0x5640a28721041a 0x246c41082710382 0x1f343e580dd105a) (w 0xb4001862901be 0xb2464c87ca80ef 0xc03b8537035e 0x5c43e34077805a)) (q (w 0xc01680770fb6 0x64c05a806a805b 0xb02016c02d0ca2 0x9c43938077841a) (w 0x5c60c9806a810b 0x6be106807902a5 0xb40fbc00d0499 0x159c08c88cc805b))) (q (q (w 0x76c204827105da 0x3432681ef01e2 0x1d9446e85a481e3 0x36413a860f1576) (w 0x21fc2d0821f046a 0x3f208cc537043a 0xfe413a8121098a 0x1482090c5370eae)) (q (w 0x6d41c085ef02fa 0x8745b984990af2 0x7be0bb852283b7 0x83403c824d8322) (w 0x48411981db0e3e 0x113422a811902b2 0x13a43c487bb0c52 0x14dc07887c307ee)))) (q (q (q (w 0x76e01687b90006 0x83443f81590499 0x20a42f7423380f2 0x15a126c21d1686) (w 0x364069824d04e6 0x30c45a1871f0466 0x1eec07887c303b6 0x8743da84e90f12)) (q (w 0x15e001802d0f72 0x11240d98c310e3d 0x3c601680031972 0x48426080d3003d) (w 0x93200fc537080a 0x78c00f8b43143e 0x1f0c1e3884304a6 0x1e243dd862901e2))) (q (q (w 0xb43dc821d09d2 0x1ed402b87b30006 0x9d40a5401f805a 0x15e3ab887f07f2) (w 0x3c612b86cf17e9 0x9345a182731575 0x146402b80d301e2 0x94c01081e30602)) (q (w 0x1ecc42183190426 0x1e243dd821d016a 0x13a400187b90a6e 0x3043e18651097a) (w 0x2aea00fc02d003e 0x154409f8c51139a 0x81c06b40f1843a 0x17e4326829113fa))))))) (q (q (q (q (q (q (w 0x56c0ae80f10f86 0x874633882903d6 0x138c3c487bb0c52 0xc29b801f0f6e) (w 0x7e0fb802d0f72 0x1d241ea870705b5 0x20ec189812b132e 0x74136402d883a)) (q (w 0x13a43728165026a 0x2fc496401d8a16 0x874405882d017f 0xa408d40d793ba) (w 0x37408383e50aa2 0x35c08dc21d08a6 0x35e00f80030a16 0x28340d483db15c5))) (q (q (w 0x1f642a8805d123e 0x35c14480b9003a 0x1c8200ec01f0006 0x12144fe8b73041a) (w 0x19344c982ab13f2 0x5b416c87c70fa2 0x7400f85d7001a 0x2e6103800080bb)) (q (w 0x35e64c811b0fa1 0x35c14488790f8d 0x7c285801d00ba 0x17606e8106803b) (w 0x5c4016c00d0059 0x6b200ec01f003a 0x82c05d40d7844e 0x740fb40bb8102)))) (q (q (q (w 0x1b407a8062803b 0x1022031c31b02ca 0x10c020411b966e 0x1edc02b85ef01a2) (w 0x168c10285510c1e 0x12641c2853d036a 0x30c45b982c3089a 0x1efc3dd8145075e)) (q (w 0x1e243e183f7043a 0x148c01d81288083 0x23c20489691536 0x1fc4fb80b30772) (w 0x8340318ae703a6 0x102090c21504d2 0x48438f814505de 0x34314821504d2))) (q (q (w 0x743da89dd003e 0x1e5c0f786e48083 0x10600e801f0082 0x130430a8b311925) (w 0x1aac66181010b5e 0x148c0f18b410e56 0x210c3e180d901a6 0x1043d982d710f2)) (q (w 0x7c2858629043a 0x743da87890f76 0xb600f802d0083 0x235433282611365) (w 0x6343d982110026 0x142c006864b0e9a 0x74020801f0bae 0x1edc36d811e8027))))) (q (q (q (q (w 0x1004242813f0ca2 0x148c0f18b41009a 0x21e414d80d901a6 0x1f0c01687b31086) (w 0x175c28586290026 0x1043c487bb003e 0x802009c01d0f7e 0x762c68169055e)) (q (w 0x287a009c01303ed 0x139c171401f83a2 0x4cc17282f8805b 0x47e11282828083) (w 0x2b622980ad020d 0x41e30a81c50c21 0x1332036c06d04b9 0x229c46841218e72))) (q (q (w 0x106411181131122 0x1064205800d0616 0x12dc00983cd0bb2 0xd9418783228227) (w 0x299c19783290e0e 0x3417584190626 0x4ae5dd85a88253 0x52e14f81e70c71)) (q (w 0x4ae14d86310255 0x2a0a0aec1830a99 0x2dc458b89eb007a 0x5ba0b8c3cd0832) (w 0x10220b7c7fd0a66 0x16ec1bf4183895e 0x222a0d4c3d30e8a 0x6ce3ab83f904ea)))) (q (q (q (w 0x1f120dac0cb1705 0x27ac04941c58dee 0x4540db41d190a2 0x340b8408f811e) (w 0x20820b8c1b50892 0x2ec04741db8982 0x2ca41068a270546 0x341d083af0e5e)) (q (w 0x20c04081d0811f 0x2c079810b025a 0x5143978b2902d6 0x23540ed808f0996) (w 0x1f8c40982910892 0x6d40b887c1001a 0x114c1c387c08017 0x143e04083890a))) (q (q (w 0x6244f5412d88a6 0x5c61d08387144e 0x19ac0c4c2711429 0x2b3c3fe41d180c6) (w 0x1cbc09687f103a2 0x114c3e0844916e6 0x2c40c80831026 0x1bca041c1b50fc6)) (q (w 0x1064592412d851a 0x2c40c84530f82 0x74622481b50fc6 0x28a40e9805b0549) (w 0x74425b82ab042a 0x114c3e080831036 0x6d43f1800b1032 0x28a417a88ca8017)))))) (q (q (q (q (q (w 0xf4c1bf81a90b86 0x112420e80cd0152 0xd202dc00b0182 0x141c0d48a2911d2) (w 0x111458180cd0152 0x15442f68449083a 0x204c06088190fe2 0x1294005881b00b6)) (q (w 0x194405a40358016 0xd6005803500b7 0x2c01a8659120d 0x7945e685908017) (w 0x319c3a34035853e 0x1fc03989fe8107 0x83404881431452 0x6dc4288adc80e7))) (q (q (w 0x3cc0858115025a 0x5143978b2902d6 0x2c46a808f099a 0x1fe3f1800d1026) (w 0x1cc4288079038d 0x13340a2872f0122 0x204c005808f096a 0x3403f8a810fc6)) (q (w 0x1324242838680e7 0x2c6441b407f8016 0x2b3c2ac8489091e 0x8340b881851416) (w 0x201c03f81450e5e 0x204c0b788130f4e 0x26c4508407f8ffa 0xb1a048c4c90912)))) (q (q (q (w 0x514397820d04ee 0x9cc13a86a10122 0x1fc3e0882d04e2 0x201c00587fd17de) (w 0x4a203fc8130f4e 0x24654389eb095e 0x2ca410680bb12a5 0x28441d083af0e5e)) (q (w 0x2d6006882d04e2 0x172409c81370829 0xc4c5948b3d0166 0xb1c42885710102) (w 0x2d40a2872f041a 0x2443e0882d04e2 0x18a432d807f0bb6 0x1f8c40980731032))) (q (q (w 0x12dc1c3407f801a 0x1cbc1068a268103 0x85450883a1075e 0x20640980810f82) (w 0xaac10a81fd03c1 0x206404081450e5e 0x206c2ec87e300e6 0x20843e0407380fe)) (q (w 0x32240c840818122 0x25a40c0800f0076 0x74036811d03a6 0xaac10a820d00c6) (w 0x2040a2872f096e 0x1fc40d85d900e6 0x3e00687e3043a 0xee13982750d35))))) (q (q (q (q (w 0x198c3408067028d 0x1ff45f7803b0d3e 0xefc1e28023146a 0x1e9c40383e107ca) (w 0x9d4139841d097a 0x1f0400580dd105a 0x129406088190032 0x37407f80fd001e)) (q (w 0x206c00780190f82 0x2c02d800e8017 0x3e00681b68017 0x2412011c00d10a1) (w 0x344b4405b801a 0x1b6006896e80c7 0x161a039c00d0dcd 0x3401e407f801a))) (q (q (w 0x2060068092807b 0x14a048c00d0301 0xdfc204400d801a 0x81c01182c480a7) (w 0xa4432a809380b6 0x32c43a40b38196 0xae0158a2c816b 0x612005c1b50015)) (q (w 0x2ee2448a8b1362 0xb1a00acb7b0029 0x336412829b0312 0xd7c085c35b09ed) (w 0x1c4c40d411588be 0x45208ec00b0fa6 0x1f4c0b688070f4e 0x27ba08ac4e30016)))) (q (q (q (w 0x47408a412d8602 0x2c3e9881b025a 0x206422d80050fe2 0x116c3fe816f0016) (w 0x2c3e9881905ae 0x1cbc10680cc822b 0x1f0400287f116e6 0x12f4232848d0cb6)) (q (w 0x206c303800b0fa6 0x2fbc0d940059026 0x206c40387a701ba 0xc43e0844f08ae) (w 0x124c4ae40cd8c0e 0x17b400587d3019a 0x7ec1a540cd9036 0x42c2f688070f4e))) (q (q (w 0x206c2a8853309c6 0x3343f8812d0e26 0x33640d800b0fa6 0x5341e085ed15c5) (w 0x206c40387a70da6 0x181c01887c109d2 0x21ba085c00b0fa6 0x42c08ec57d0926)) (q (w 0x1f4c01887c108ae 0x204c40d86070016 0x278427582fe8217 0x1c740fa8089021e) (w 0x210c14d8aa5149a 0xd4c087c8af0846 0x201c3d387c117ea 0x210a096c7e30892)))))))) (q (q (q (q (q (q (w 0x184c13a81379632 0x1e9c09684570bda 0x1fc42a8881b100e 0x1f4c085811d1026) (w 0x14066881b0016 0xbfa066c813022a 0x43c17582a900aa 0x113c10c87c10846)) (q (w 0x143f180cd0856 0x1640981150892 0x206406080610fc5 0xb5c3fe800b0fa6) (w 0x204c00587d31032 0x124c09b40559036 0x250c3f840cd84ea 0x206c2f686070062))) (q (q (w 0x43e60387c08217 0x1400587d30216 0x18a002c0551026 0x194404886430b1a) (w 0x87464b40558bae 0x42e15582548123 0x40208ac5510c31 0x402024c7a10092)) (q (w 0x27d410e8253008e 0x9d4048411d81fa 0x130408e833c825b 0x121c40387a708aa) (w 0x47600587d30916 0x45431488070259 0x476409811d022b 0x1cbc00e80630cd5)))) (q (q (q (w 0x1e840248043028a 0xa8200ec7fd100e 0x1a3c35a86130be2 0x87442184fd147e) (w 0xc0c2d3812d0aa2 0x112400e83830746 0x1f042a88455089a 0x2c3e986291932)) (q (w 0x2c3e98401100e 0xc43f8811d022a 0x20644098c990f82 0xf0a00ec00b0fa6) (w 0x42a024c0050ca2 0x1432884ff076e 0x1f0406e83c11916 0x12ac00587d30092))) (q (q (w 0xb5c002801d0fc6 0x7600587d30ffa 0x12600580b71031 0x2de19e89f501f9) (w 0x1154226848b0982 0x9cc3b2410b860a 0x13142d785a30c26 0x11342a880fd07fa)) (q (w 0x45615c810b08aa 0x45406988d709ed 0x4562718551060a 0x1f8c08ec651031d) (w 0xc40b787f1022a 0x142c40988070f4e 0x1f4c00e80490c0e 0x86208ac0050016))))) (q (q (q (q (w 0x2c7c3a18b4713c2 0x1f8c15586510956 0x112408a87c11932 0x1f4c00e80490a16) (w 0x186208ac0050016 0xae42a888070122 0x18a430380310fe2 0x1400e88130092)) (q (w 0x1f4c08a810f022a 0x34c04540058016 0x88455d401d81fa 0x1260a2885e8063) (w 0x16c04980c300c5 0x22e103800e80b7 0x207a040c0230101 0x4bc11580391742))) (q (q (w 0x43e2c58c0c8073 0x7fa08ac0c11031 0x23c42dd85bf13d2 0x1f5c44280b4825b) (w 0x4de0038004816b 0x16a028c0510fa9 0x195409641398196 0x109c00b87ff08fe)) (q (w 0x213c0308858825b 0x1440968427045a 0x1f0a030c00b000a 0x1440b680610166) (w 0x2052030c00b000a 0x18600280610166 0x1f5a059c425128d 0x1e3404f412d8ba2)))) (q (q (q (w 0x23043e4409f8f9a 0x181c1f6847d012a 0x27c2df87cd0f1a 0x23ac21388fb110a) (w 0x5c00587c70f96 0xb4204fc00500c2 0x87447c80211772 0x184a0a1c48d199a)) (q (w 0x3f42a88145010a 0xfbc17880d10fd2 0x32c00b85ed01f6 0x21621382410b7e) (w 0x536106807915d9 0x1d461c83af0e4e 0x210c14d80850892 0x1f62042c0170fb6))) (q (q (w 0x5ae16f82f11336 0x11f445488cb0fb1 0x5ae303816b01f6 0x1c41758c7b0661) (w 0x3ee213867301f6 0x12442f680cd01ed 0xeb40a68722819b 0x52407d8075019a)) (q (w 0x16ec3ee8087090a 0x16f42df816b0742 0x30f45aa84270482 0x1403080850aee) (w 0x73409c4085813e 0x1ccc0858c30819b 0x2e64407803f035e 0x3de04383d90196)))))) (q (q (q (w 0x6bc39981450039 0x32c5cc880f007e 0x33407b808707b2 0x27c0028061010a) (w 0x740bc8138803b 0x3a00ec005010a 0x7400140858a3a 0xaa00ec005000e)) (q (w 0x2fbc01d892d0d0a 0x5c3e587cd016a 0x20b410e800b000a 0xac04a812c8057) (w 0x1f2c3e6878d07ca 0x1ecc22980dd002e 0x2c4758061003a 0x2e00587c7000a))) (q (q (w 0xa6c0a280770e3d 0x1d5c53180fd04e2 0xee302805a8057 0xea015c0cb0056) (w 0x1194065802b068e 0x2c030801d000a 0x115c5ed895c8057 0x155c5ed403b8bda)) (w 0x9d401d88270c22 0x17b43ab8bef04e6 0x77 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,101166882275464),(1,112),(2,16643981365),(3,2040033),(5,1008872294812663861),(6,6863017554519419576372),(7,12483674284),(8,14631444625),(9,17114497145),(10,981903480452644999),(11,2040039),(12,15101255893),(13,16711622708),(14,14295171125),(15,311995045965498104521129697326),(16,3557179397),(17,1564844),(18,572014334193319983),(20,4630945797),(21,1008872294812753973),(22,139103724937421),(23,959379433189441681),(24,1360489753949740826835653264544003888588881924),(25,1031448024625938645),(26,38387564232378273640103983),(27,139102516093015),(28,76473081477296377740558469),(29,21104030014092485154287799374115676180),(30,9335052419175995318471),(31,139649050722388),(32,1031425478731112500),(36,6509699079),(40,136903559970902),(41,1126023615995297996),(42,1148544913673797822),(43,37782843023089891016867844),(44,558504631467393044),(45,2097336),(46,563009333559468085),(47,468429891147636781),(48,8322482229),(49,1548462),(52,14647012041997536010246),(53,1013427578130604118),(54,12483698833),(56,1122439),(57,1139531663682142356),(58,14832804046),(60,1187977),(63,1040453574210543748),(64,122057334636676),(65,18777576767993062588794186793142927404),(66,999903582559240334),(67,67),(68,986405426315788420),(69,12483698862),(70,8043717261626612711559),(71,9335169459982902763601),(72,567511831259029548),(73,17181409464),(74,2576175538829649066693219771400258),(75,16980090932),(76,139103590605013),(78,21103725760616361769645689262204665860),(81,262474421304599456974683562005),(84,123709823860951),(85,68727664648261),(86,4612140935321770827796),(87,139654957113470),(88,4169432591650964299855),(89,139104932864213),(91,262470492037476332792856182790),(92,101166680948872),(93,555408117558433722567942185758991324012610),(94,262472003489934794403223273493),(95,4575269958573808328754),(96,2072801),(97,1450159),(98,139102718173317),(99,16980074548),(101,2039993),(102,16711139430),(103,279807698249713506401535770640),(106,1135024762164027444),(107,846779546632224820),(109,32039855012066195602448405),(111,6980034645),(112,544994935452770340),(113,10000425012),(114,3910989000341916581895),(115,117107988783156),(116,69827176079407),(117,139103590695085),(118,14295408692),(119,117107988668468),(120,171523084407761884530588577301552198680580),(131,68727664771117),(132,11602018595224461899340979998153704421901963272258),(134,4649056922773817245740),(135,140203236384934),(136,127008761372783),(137,17114521721),(138,136354542354552),(139,122609976574048),(140,170161290326080238218503587162152415698980),(141,1148544913740873932),(142,17114603733),(143,67076786659347),(144,2515281263460686172177734709035040),(145,9298122900026627661908),(146,1144053407936053374),(147,69827176570927),(148,1040451375120163021),(149,465521070044987214965206810687),(152,3288498193),(153,1548340),(154,459422143277867012),(155,15100477493),(157,314474553079809161884552847426),(158,125908847075475),(159,311998673001220384184714305582),(160,11074052148),(161,38387305946432196494065717),(165,69825297031215),(167,213861857525859),(168,69826572509246),(169,101166882259080),(170,14295531572),(171,68177841971287),(174,38387970060748993486766124),(175,4575346525265165926444),(176,1315106069726666756),(177,11611185204),(178,15503515783),(179,15369281588),(180,15503581351),(182,8322211925),(185,117112150016204),(186,1026915284114505781),(188,141303955308640),(191,139096744730711),(193,122609976590540),(195,9076838540037728886919),(197,11879637157),(198,1139477233024032821),(200,96768164659336),(201,123703179010133),(202,468430992672464943),(203,136903559790678),(210,1806001728584532012),(211,752701700024880471325580558352),(214,846777896962129972),(216,9372081023009688633412),(218,2040023),(221,1112490274037334068),(223,68177841807427),(226,9372081013107238641757),(229,130304477339784),(231,846777896961998900),(233,9798992004),(234,314474553079809162984198832194),(235,1026943325017047140),(242,3355828239),(243,7449518127),(248,120410818969748),(249,16778747956),(250,123709958037649),(251,2089012),(252,4685981957011966451797),(257,314470926044023834573554679852),(262,1450129),(263,1515572),(264,1013432525932642388),(265,56631493320757),(267,1315106069726666773),(268,15101280465),(269,4649056934868109639724),(271,68723436593188),(272,549493036447866899),(275,12550823988),(276,15973802119),(277,127008962683013),(279,959370087072161844),(280,31435797993673398306627605),(285,490925348289355796),(286,12685107252),(287,139104933036084),(289,846777896022474804),(290,74357129229045707612389428),(291,1022420481855488052),(292,14429610036),(293,77380587620352029118365748),(295,9076811514592278274183),(296,96768634265735),(299,53882311630898),(300,120956615032884),(301,2535581007852366363111262236590098),(303,17114800180),(305,499771),(306,1112492474402897972),(308,1196169),(309,671105071203491925),(315,860257356205662311),(318,455606669324576698553827295284),(323,2039920),(324,1008859098793811989),(325,127002116603991),(327,1040455223410819208),(332,1842008532686258180),(339,139102516609076),(340,123709353992340),(342,139100570148916),(344,77378041429181272033124453),(356,1135033558257049705),(363,139103723774005),(364,138552828133500),(366,1769950940997263366),(368,14430150789),(370,10000318516),(371,1459212463857246212),(375,3557031941),(377,127002116743255),(382,3732329835106637126115377539620916),(387,1468229559387799623),(399,9371959417022582866041),(402,1144045712361316558),(414,15053020595190753755202),(417,68726724984883),(418,69825498636292),(419,572010484828905493),(422,1148548762098589886),(424,9372054001961546662086),(437,572025875709927444),(447,137454054760658),(451,14899929301),(466,436900846203306001),(472,1139537163924217958),(483,2555893127110266504453782480896053),(485,14351972260597132320786),(508,68723436593172),(513,1567320846489067604),(514,57181517570055),(516,14631420108),(518,999917878962077846),(521,1139533865389334624),(523,468430992672546863),(527,139104932864215),(542,53332153114644),(546,15101255815),(587,7181500464),(588,311992929939422362203222278210),(626,1639378441399312433),(646,14295408774),(647,2515281263461055152098503842873376),(657,434214),(659,69827377405997),(663,9372054001961546399910),(670,508963938873499696),(676,567511832869642290),(678,4575269945379467411500),(686,68726255427661),(713,98531513050719486512644174),(739,69825900986415),(763,4612190472168892964884),(779,138555176222816),(783,1416267480067650652310865052586768851905495086),(799,68725651234869),(817,1787965337157812228),(820,1823994134176776196),(823,2435051291319650533380),(827,3318029),(828,120960709206164),(829,3318043),(832,3318049),(834,3252517),(843,1769972931565568044),(845,1783483730447679532),(847,1819512527466643500),(848,1842030525603495980),(852,3350833),(868,3252551),(872,14942340130748496445506),(873,14610298737421724516418),(874,14942268070955837972498),(875,14647120165776485146642),(876,14757823148216879308818),(880,126459139006569),(881,14942295096402295554124),(882,127008962699430),(884,123709958037712),(885,80273342496875),(890,8523726907),(896,4169459613798752854093),(902,567511831259004972),(906,563017030140862524),(917,5838544903),(920,544994935452770372),(928,563012082606710829),(932,1013429777422925957),(933,138555177050236),(939,4026966036),(969,1135032458745421929),(971,1026937271394050132),(1014,7181500496),(1040,5704687648),(1042,69827377741886),(1043,6308946005),(1044,6912622599),(1046,5704745013),(1052,1134986279256858657),(1053,127008694296791),(1055,120960574783635),(1056,1130524467246309524),(1057,507957),(1070,262472306053458114634320543810),(1074,4464621033075656753200),(1078,1040450275608510614),(1081,990910679573217485),(1084,56080931921940),(1085,122060287959175),(1087,3557064724),(1093,262470492037476332793191841836),(1109,135802438254779),(1111,15101239429),(1112,69825498669118),(1113,563017030140936269),(1118,118761551667348),(1126,4026966052),(1127,130857387729111),(1130,16980336855),(1131,418872699906048006),(1134,57181517258799),(1136,69827377856604),(1149,136905708183736),(1151,32040297616812779986280454),(1165,5704687652),(1166,4685950410921437724716),(1167,563009333223923732),(1186,563017031214342189),(1189,123709823836368),(1211,38387859393796452441759781),(1214,563017031214735420),(1220,69827377725500),(1221,1842018981268070406),(1226,4686017992406457950253),(1230,110621398472192531379150926),(1231,495453140528439334),(1236,572024230469156911),(1238,1026943868463816800),(1240,123314603042287727034376258),(1242,69826371133531),(1243,8275537589216073184804686313168962),(1246,4686022496006420889647),(1247,62129588469808),(1252,307042076661112988414421516332),(1254,507923),(1255,53332421550148),(1256,572010485097603104),(1270,572019282063188035),(1271,572019281996062790),(1273,8523227183),(1274,1842008535035191302),(1275,114361021636741),(1283,508960089911697440),(1284,62129588469840),(1289,16912310332),(1290,572025879736918076),(1291,3910984495093021786156),(1297,8389484636),(1314,3837386691975785865248),(1316,468429892825489444),(1320,8523702366),(1322,309519165997544756919495245870),(1324,279807395833728110513388732462),(1328,4501496501875354517541),(1343,6530692399777882890320),(1346,4169459613796068098093),(1347,127008492937429),(1349,122408425186410819356295234),(1350,119688342092277903713206338),(1362,123709823844559),(1373,2150190453584585924434242635448324),(1375,468430992672694351),(1378,55531511914501),(1383,572025879736934494),(1386,103366441558065),(1402,17114833109),(1412,508966138433806372),(1426,120960776315013),(1435,140203236540623),(1437,123314344747336099095494722),(1440,30830043577577798159613956),(1441,563000534513369133),(1447,127008962683044),(1448,129757741752484),(1449,47834259144711),(1462,129757741859029),(1464,139102651064525),(1465,62128917299217),(1475,50583239565331),(1477,572025879535558743),(1500,6510305367),(1509,53332421533776),(1510,508963937866604583),(1511,20605326119329653072614739004164243522),(1519,17114554581),(1520,4169459615997977272337),(1521,7896165820435117408342),(1527,69825901010991),(1532,572019281593229374),(1534,4686022496006420889679),(1545,572013234078015492),(1548,5704687624),(1560,62128917282833),(1565,69827377856572),(1566,4686036006804967399511),(1568,2150190453584585937947240675246101),(1576,68726724976693),(1579,21104030036377521739939958046908498002),(1587,508963939410526255),(1591,2435145868011806728196),(1592,30830043577577798159638532),(1608,1139533859148005463),(1617,508963937866588197),(1633,51682885386247),(1637,8523571287),(1645,269902968640626434002379194434),(1651,1842040421409570860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4401d817900b5 0x5c3ed82890fba 0x2c01587b50196 0xc00e8061000a) (w 0xdfc10c4005826e 0x761a388788017 0xd2015c8ff0a45 0xd1201ac21d03ce)) (q (w 0x8dc3d987c5004e 0xee10e882d119a 0x25da030c29d1085 0x9c0698abb0386) (w 0x1410e88cd046e 0x6f45424027810e 0x27e05d8ace80ef 0x53c2dc8bcb0795))) (q (q (w 0x13e205ac1610d06 0x1aa436640bb8aaa 0xec43ff40f78412 0x42e57a87d481f7) (w 0x2d0c086c10d1085 0x202a096c21d0c7e 0x3043e141378182 0x52606087d48273)) (q (w 0x8da045c0c30115 0x44c3e5414d8686 0x44c3ea414f9002 0x131405a416b903a) (w 0x23344c480d901a6 0x149c10e85ed0eae 0x1b6419c899c816b 0x2e2c3ee416f8dae)))) (q (q (q (w 0x336c31f41718a82 0x874620417998a2 0x1f34089880e8303 0x62664887e4830b) (w 0x53202cc21d00b1 0x1d5a0a6c2750476 0x15340c7c8cd042e 0x13a0d4c69b0d0a)) (q (w 0x1840d441af81f2 0x16941d489c88353 0x27cc01a85f3091e 0x52e2bf80e90296) (w 0x6a20d9c0230109 0xd6442e414b8296 0x27cc01a85a50a7a 0xa7c2f986390afe))) (q (q (w 0x15fc0a58035824e 0x26c42d541278352 0x29842d5414b94b2 0x16cc21b41a99796) (w 0x6a42cd84c509ee 0x8240a5833705ce 0x15f4318862d16e6 0x1a5c35286a10d86)) (q (w 0x33c54589b68297 0x4040a580490e02 0x23340828523008e 0x1a7c015854d0cf6) (w 0x34c421829d0d42 0x87402c80dd01b2 0x13bc1b040cf824e 0xeb42d585b90136))))) (q (q (q (q (w 0x1a7c4458a590daa 0x166c2ce80a48137 0x1f417385b309ee 0x18b404d8337086e) (w 0x1a84361857d0c62 0x2f8203ec69f0cee 0x169204dc88b14b2 0x16e2050c5a30142)) (q (w 0x26c2f98633017a 0xe240af85b88137 0x26c19c83a70daa 0x134050855309da) (w 0x11c080814700fa 0x100c08285230096 0x1bb433d8681119a 0x1a8434f802b0a9a))) (q (q (w 0x3640698843053a 0x12e10e805901ba 0x8c203eca610469 0x5243e3409b8b6a) (w 0x33c02581268143 0x29609c87b48097 0x16c43578279046d 0x2fe44d488b10da2)) (q (w 0x130c07e40bd833e 0x8dc67389b0819f 0x33c31985b10be6 0x67c05e81dd0b52) (w 0x7b205ec57f0e02 0x13940808047008a 0x77c02740458242 0x3e42618bcd0b52)))) (q (q (q (w 0x27d43648307008a 0xcf436984f70dfe 0x18e406d85ad0da2 0x1c045fc89a91162) (w 0x143a022c0dd0afe 0xc1c03e862f035e 0x1b2436b809b04f2 0x1b4c06d86af13ea)) (q (w 0x34c06e86d1067a 0x16942d483a3136a 0x1140f181e903ba 0x15fc0cf8701017a) (w 0x49c025857f006a 0x11623f8678806b 0x42a025c7d70f8a 0x37402580130226))) (q (q (w 0x140b5805901a2 0x44c05787e6809f 0x19ba03ec16b0142 0x13a04dc10305de) (w 0xf541344035806a 0x864252840b0662 0xc4c2ed841d1076 0x20ec10c828e809f)) (q (w 0x1fd408987c8817b 0x8ac09e81d2819f 0x1e603c819081b7 0x12d425788bd0811) (w 0x2a1c5b8811681f3 0xd601a80028207 0x148c60c802118e1 0x121454387bb023e)))))) (q (q (q (q (q (w 0x1f340c2821d0c66 0x6842a085430fee 0xd600280350a8a 0xf9422884c10405) (w 0xa417789cf07c6 0x1ee4014c0dd026a 0x1429c86e10132 0xd400180c10fb6)) (q (w 0x75a04cc7ff010e 0x2dc429181770dca 0x4160028539150e 0x5a41ce84b50365) (w 0x1b94467832501d6 0x44c014879709ce 0x41608280050a72 0xe640148a870f85))) (q (q (w 0x4143c988cf064a 0xa600281130a72 0x12d425781290811 0xa40014105950e) (w 0xa604c8087006a 0x40c05280210269 0xc0028539043a 0xa3c0328c188207)) (q (w 0x6441d80a50432 0x26401481030fca 0x31ba014c087006a 0x30642918021028a) (w 0x2a1c3dd811f1042 0x4dc10e84850fba 0x15142a187f714a2 0x1f12014c0870052)))) (q (q (q (w 0x61410e81050436 0x14014814f0226 0x10242df81868053 0x7c41f980db00e6) (w 0x8e413880d108fe 0xbc40758159119a 0x1f2c273802d169e 0x14e40014065843a)) (q (w 0x19600280650f92 0x1943d980bf0075 0x1f340438035043a 0x28431480290faa) (w 0xb408d403b8052 0x1f4429c80cf09ce 0x143eb801317be 0xa43e587d50076))) (q (q (w 0x862014c087006a 0x7d437488af0112 0x21e414580d1090a 0x3ec00e818905b2) (w 0x1e201ac00507ee 0x6240ac8839041a 0x12140488055119a 0x1cac02681010802)) (q (w 0xa6c0bb81e31682 0x210c06c80d30a46 0x20740df815710f2 0x6341fb80fb006a) (w 0xd32014c0050052 0x1d5a01dcb370b16 0x1ee2026c87f0382 0x13406880dd008a))))) (q (q (q (q (w 0xe6404240558ffe 0x233c1a88169073a 0xc4c2ed84e70dca 0x1dc270811080cb) (w 0x15540ad88cd09f2 0x8c03287b70f2e 0x13406e81050006 0x15400281130372)) (q (w 0xb420440558052 0x64411481750b1e 0x30c0b4826903a6 0x1cc0f88039107e) (w 0xb623f81b90522 0x233401cc15917c5 0x1ce08587d680cb 0x34406e802d0f65))) (q (q (w 0x3ec16b8029009a 0x2ea016c00500aa 0x1fcc0ad80030f26 0x2d4c03a85b301b6) (w 0x5dc5a0810f0086 0x21e406c80d30a46 0xb643d58199043a 0x1f5407d8035103a)) (q (w 0xa402a802d000a 0x9c03b815c8053 0x87401285770dea 0x143446a8014804b) (w 0xf6408980250096 0x1429b8b710832 0x164c1d780f6802b 0x15042a187ed092e)))) (q (q (q (w 0x5419d819d0342 0xa400180050a6e 0xebc261809a802b 0x1fb408f882901ba) (w 0x15142a18a510f76 0x140438537004a 0xa40018027843a 0x134386402d802a)) (q (w 0x6142a487c4806b 0x54089821d005a 0x14dc0124015800a 0x1cc3e680050006) (w 0x1f42016c0150052 0x140098125004e 0x560148015005a 0xdc009817f0249))) (q (q (w 0x56002801507ee 0x103407980c503a5 0x106408b803d10f6 0x15dc001402796e2) (w 0x20b402685c702ba 0x9c05280dd043a 0xb609b87dc804f 0xdc09c4027804e)) (q (w 0xde20980a10326 0xfdc03e8005004e 0xa400a8005006e 0x1f9c00c87c4802b) (w 0xb2401240278226 0x202c28580050006 0x30c2012c0150052 0x154c39881a711ae))))))) (q (q (q (q (q (q (w 0xa8400f819b031e 0x26c419e80d3000a 0x84c42184170162 0x1acc35289f51772) (w 0x84334868705ba 0x20540698405043a 0x5ac40587ab00b2 0x94002850b0592)) (q (w 0x1f9200fc0150052 0x2074009801f023a 0x560028015004a 0x27dc0e9806f0119) (w 0x1f32008c01100da 0x148a00fc7f7020a 0xfe401580ff008e 0x17b4074836b004b))) (q (q (w 0xdac00f80248053 0xf600a85ed01d2 0x12e29f805d0f75 0x17b4074803d004a) (w 0x2d2012c01506d6 0x196c1638271142a 0x18a425e86070bba 0x12d40c1403d800a)) (q (w 0x106407c8386809b 0x1c84106803c80ab 0x404421829b0092 0xc02a8523008e) (w 0x184293801f0056 0x34406e85ed01d2 0x16e200fc015004a 0x40401e84e102de)))) (q (q (q (w 0x5dc023820d0a5a 0x1c0c14d85230e3e 0x176c18988430092 0xac34b81a50d36) (w 0x7c02587b90f66 0x874293806101d2 0x34c06e80150bda 0x1d5a00ec01d004a)) (q (w 0x7e10e8185006a 0x1f12012c005003a 0xd60028113020a 0x87c2f8897d0071) (w 0x1d04032403984e6 0x814053403d84ea 0x1c8403d8145075e 0x794031802f025e))) (q (q (w 0xe401e810d03b2 0xec2048075030a 0x2f7c0a7821d0556 0x1ecc3e880050fae) (w 0x9406880dd006a 0x1400e814f002a 0x1304511812c804b 0x2d043958cc30202)) (q (w 0x364069852303c6 0x87443c80871086 0x7600a801d004a 0x27a012c0130f89) (w 0x1a7c00180050a6e 0x8742e380870d42 0x1baa017c0610a4e 0x1214592883f10f6))))) (q (q (q (q (w 0x12c20c844904e2 0x1f345118a1314a2 0x7c017c607005e 0x153c5b6401f800a) (w 0x138427185a5019e 0x14dc0ca81e711ba 0x20a414c4035800a 0x21c10e8ca31362)) (q (w 0x2d4201cc0050a6e 0x3c462880cf0a9e 0x4640ac80390302 0xd40968455089a) (w 0x3640028185010e 0xbc00f800301a6 0x2e1c12d83e4803f 0x17448d80ad0bee))) (q (q (w 0x4c3e281c501ba 0x181c10e802f003e 0x7e00e8015000a 0x5c424688b30285) (w 0x1ad2017c4bd0bda 0x68c11082a10cc6 0x115405b40358a8a 0xf1c096848b0982)) (q (w 0x84c4218087006a 0x5f410e80211772 0x7c017852302f6 0x1f5a00ec015003a) (w 0x9c01287c7023a 0x9e3a4807e803f 0x4c3f3804f0fad 0xbe0a7801f07b2)))) (q (q (q (w 0x7401780290029 0x643dc4029800a 0x4143da402f8f96 0x9a01ac7db0f8e) (w 0x20ec189841d0422 0x5cc02940278032 0x108c1548aa51082 0x9c3d9803988e6)) (q (w 0x37400e8035005e 0x15a013c02901a2 0x154410e85c70042 0x14dc4f6857703aa) (w 0x87410d4029800a 0x140a68029003e 0x2fbc04e40298006 0x15dc4f68945043a))) (q (q (w 0xa406980d90bda 0x9c29b8015003a 0x37400f8003000a 0x5400280270052) (w 0x112406d401f803a 0x10c52a89ad11c2 0x332c01584930276 0x3a414e8c1305e6)) (q (w 0x1f6c3c887b51086 0x251443c80d901ba 0x2a013c0050bda 0x112421184d71082) (w 0x2d4c52a83bf11c2 0x332c01584850926 0x3a414e81231826 0x181c10e80871086)))))) (q (q (q (q (q (w 0x142f6894507ee 0x36406e80d1004e 0x5400e801f10f2 0x155c37186868017) (w 0x244466861302c2 0x2d4c21785af128a 0x78c5a0813f025a 0x87404388430a46)) (q (w 0x34c06c80dd0016 0x5400e801f10f2 0x84018400b8006 0x84c5f78527053a) (w 0x17b410e80871086 0x53404887568043 0x116419a8178804f 0x27d435986ed0542))) (q (q (w 0x95c01380dd05ba 0x148c0be817b025a 0x87404388430426 0x5400f800b0042) (w 0x14dc3fb400b803a 0x2a41d0883b0fda 0x37448f84491296 0x1f3400c87bb0006)) (q (w 0x1fb200fc53f000a 0xcc1d087eb0a72 0xc224848509ae 0x4744078a2314a2) (w 0x7c0c987bb0846 0x54002800b0fba 0x21cc2044005803a 0xe1c25a84af00ea)))) (q (q (q (w 0x3a005c419079a 0x91c281400f8186 0x760028154802b 0x99415e823d0019) (w 0x1400d85e70bd2 0x7240e580148037 0x56002816702a6 0x16a00fc005018d)) (q (w 0x8632d8005041e 0x89c0a98015001d 0x4cc02081ad00e2 0x56002820f02ce) (w 0x92446a801f0021 0x8f406b4027800a 0x5b40284029800a 0x5600a80028057))) (q (q (w 0x90a017c005039d 0x140764031800a 0xd600280e68067 0x25a01dc00501dd) (w 0x14124403d800a 0x10e002824a8083 0x962023c0050265 0x1412f4049800a)) (q (w 0x14e00282648097 0x285a02ac00504f9 0x141564057800a 0x16e002891c80b3) (w 0x35202ec005045d 0x141534061800a 0x19600282fc80c7 0x7ca036c00501c5))))) (q (q (q (q (w 0x1411f406f800a 0x1ce00282e480e3 0x39203ac0050375 0x141074077800a) (w 0x1ee002814080f3 0x7da03ec00502c5 0x14122407f800a 0x16002800c810b)) (q (w 0x2062006c047005d 0x65c3e9402f8c2e 0x9601287c08113 0x2363e980130fad) (w 0x74a009c013063d 0x134170841910f6 0xd60228b71006a 0x198a022c48f0749))) (q (q (w 0x41c02d8a8d00ee 0x2b142f689890aba 0x13402d89cc809b 0x1362f68989020e) (w 0x8e02380230581 0xc203bc0790171 0x2460e9807b80f6 0xee0e9803b00f5)) (q (w 0x56403dc0530109 0xebc24281211492 0x5146188b73008a 0x1eec3db80110e3e) (w 0x10400f803d0f12 0x1e5c3df87c311aa 0x1cc0484011802a 0x2c03c8010810b)))) (q (q (q (w 0x18a430380208017 0xcc006400b8016 0x4602e803a801b 0x2c3da80350041) (w 0x18a4010400b8c52 0x41c02d88248043 0x17b42298715009a 0x15dc0844035810e)) (q (w 0x281c0228bce8077 0x5141d7857713a2 0x13600a87250fd2 0xee04384e30075) (w 0x2734080806700d1 0xebc503812b151a 0xec393814516e6 0x1ca201dc08700f2))) (q (q (w 0x13401d8a09075e 0xf43038087004e 0xee00a86e10006 0x59403b800f0001) (w 0x10400f8269010a 0x3f2000c03d00f2 0x2cec08080671316 0x21c0a28c31008a)) (q (w 0x84000803a801f 0x2afc53f400b8016 0x1bd414d80830582 0x138c2bb899502a2) (w 0x1f743ec80010fb6 0x1e44d687e1007a 0x2e0058021002a 0xee03c80630041)))))))) (q (q (q (q (q (q (w 0x8c00782510e41 0x7c3e880850116 0xd402382d900b2 0x1f343e4803b0f66) (w 0x5400587c700f2 0x204c04784ca8017 0x514013872e801f 0x20403e807a803f)) (q (w 0x7c007848501ea 0xf402c80850012 0x2c3e987e300f2 0x2e0da80098042) (w 0x142007c2870011 0x1774044878d012a 0x3c00a87cd0f92 0x26004800b0f8e))) (q (q (w 0xb62005c0611031 0xc2007c3f702fe 0x11c039802300fa 0x1704006401f80f2) (w 0x3601d80cb11f6 0x32c32a804300e1 0xb6401e800f0f82 0x3400483f702da)) (q (w 0x209c3db400f802a 0x48c3e04021802a 0x12341fb802103f2 0xc006800f0c0e) (w 0x30f43f440218012 0x2b3c3dc4035802a 0x5c01a848d03f2 0xc006800f0042)))) (q (q (q (w 0x863f0800f8012 0x187c055805f00ad 0xee29c80de806b 0x5b42f683c118ad) (w 0x1f6c299857709c6 0x1ed401d87e3002e 0x3c3ec8009001a 0xe2004c0150042)) (q (w 0x64052400d8066 0xdc005400f897a 0x1d2a005c3f7097a 0xdec0414017883e) (w 0x5406087f28033 0x3c05181308043 0x3e34b86a50412 0x524007801910c9))) (q (q (w 0x138c63389ef0aee 0x8400189950a66 0x12f401686f50012 0x240108533133e) (w 0x3e04380030aee 0x524060804f0ffd 0x2408a8009001e 0x3e0048149002e)) (q (w 0x1e402380410109 0x4200bc009088a 0x15dc3e580790452 0x30ec0ea82710aea) (w 0x1e34004806b0a72 0x5c3e485510f9a 0x4600a800f0006 0x1f2400786590561))))) (q (q (q (q (w 0x1f4c06580890006 0x5400b80090022 0x3c0058008801f 0x343db400b8bba) (w 0x5400780090326 0x64c25e8034801b 0x17b44de8bfd0012 0x14e4007800b0aa2)) (q (w 0x1e456a40118006 0xc2a089bf0c6a 0x4200bc00b0bda 0x154461d8ccb04c6) (w 0x5c007800b0006 0x154429c8c3b04e2 0x21c0058003001a 0x45405980a48017))) (q (q (w 0x2425e816d005e 0xb02006c00b001e 0x3e023800304ee 0x22c58481590051) (w 0x340018551001e 0x1f4002400380f2 0x1e4011801f0356 0x170c0c5852e800b)) (q (w 0xadc03788ab0052 0x1ff400280c30116 0x1e402380930006 0x5400586290fe2) (w 0xc00380088007 0x1652284988007 0x72004c003102d 0xc0128003007e)))) (q (q (q (w 0x5140028b728017 0x9c0a7873309c6 0x14e4228844b0002 0x2440e87f50076) (w 0x5400187af101e 0x30c401387328003 0xc004881d0002 0x154413580648003)) (q (w 0xec04680010a72 0x1fd400583d90012 0x54001881b00f2 0x14c12782188003) (w 0x2c2416f81590656 0x2f418a814f0362 0x154403c8269010a 0x2bc40e87f5102e))) (q (q (w 0xc00a8047083a 0x3244368800800b 0x11240ac804901c2 0xf5403680550062) (w 0x154403c8047000a 0x2bc40e87f5102e 0x4c00a8003083a 0x1f9c00583d90326)) (q (w 0x1fc001881b0002 0x1d400d850c8003 0x1f1401f88fb084e 0xc000804b0196) (w 0x10f40688064800b 0x3343fa85330196 0x6d4002802b0fae 0xc000804b050e)))))) (w 0x402587e7002a 0x80070006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h12 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h96 h100 h116 h120 h122 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4153,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u78 Z287 78),(R u96 Z1530 96),(R u78 Z2375 78),Z3473⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1782,(R (R Z2588 u116 116) u122 122),Z3817⟩,⟨Z968,(R u37 Z1969 37),Z2823,(R Z4046 u120 120)⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R u100 Z2257 100),(R Z3206 u122 122)⟩,⟨Z373,(R (R Z1577 u15 15) u32 32),Z2413,Z3525⟩,⟨(R u78 Z707 78),(R u100 Z1853 100),(R (R Z2619 u59 59) u179 179),Z3908⟩,⟨(R u21 Z1052 21),Z2011,Z2875,Z4094⟩⟩,⟨⟨Z87,Z1328,(R u101 Z2316 101),Z3260⟩,⟨(R u65 Z434 65),(R u96 (R Z1653 u80 80) 96),Z2439,Z3635⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u121 Z2938 121),Z4121⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R Z2355 u14 14),Z3319⟩,⟨(R Z484 u14 14),Z1729,Z2488,Z3703⟩,⟨(R Z906 u20 20),(R Z1931 u166 166),Z2773,(R Z4027 u20 20)⟩,⟨(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3099 u116 116) u122 122),(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4157,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1203 u20 20) u32 32),Z2206,Z3166⟩,⟨(R Z296 u69 69),(R u96 (R u78 Z1538 78) 96),Z2385,Z3496⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1787 u36 36),(R (R Z2593 u116 116) u122 122),Z3823⟩,⟨(R Z983 u91 91),(R Z1983 u167 167),Z2832,Z4081⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1271 121),(R u100 Z2266 100),Z3211⟩,⟨Z382,(R u96 Z1588 96),(R u79 Z2417 79),Z3551⟩,⟨(R (R u78 Z719 78) u80 80),(R (R u100 Z1865 100) u116 116),(R Z2642 u116 116),Z3912⟩,⟨(R u85 Z1061 85),Z2025,(R (R Z2884 u64 64) u184 184),Z4098⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u122 122),Z2329,Z3291⟩,⟨(R u65 Z443 65),(R u96 (R Z1657 u80 80) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u121 Z2942 121),Z4125⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1462 21),Z2361,Z3325⟩,⟨(R u78 Z502 78),(R Z1735 u36 36),Z2541,Z3746⟩,⟨Z924,(R u101 Z1935 101),Z2797,(R Z4031 u20 20)⟩,⟨(R u21 Z1143 21),Z2156,(R (R Z3104 u116 116) u122 122),Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1219 96),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R u96 (R u78 Z1542 78) 96),Z2394,Z3503⟩,⟨(R u78 Z650 78),(R u100 Z1798 100),Z2601,Z3868⟩,⟨(R Z1038 u116 116),(R u101 Z1988 101),(R Z2853 u120 120),Z4085⟩⟩,⟨⟨(R u65 Z64 65),Z1296,(R u37 Z2284 37),Z3231⟩,⟨Z391,(R u96 Z1634 96),(R u79 Z2424 79),Z3604⟩,⟨(R u79 Z761 79),(R (R u100 Z1869 100) u116 116),Z2646,Z3916⟩,⟨(R u85 Z1066 85),(R Z2034 u36 36),(R u57 Z2925 57),Z4102⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2340,(R u96 Z3300 96)⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2469,Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),Z2764,Z4016⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z3026 121),(R Z4129 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),Z1500,Z2367,Z3353⟩,⟨(R Z509 u76 76),(R u100 Z1752 100),Z2553,Z3754⟩,⟨Z930,(R u101 Z1939 101),(R Z2802 u120 120),Z4037⟩,⟨(R u85 Z1157 85),(R Z2167 u122 122),(R u57 Z3112 57),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1231 u120 120),(R u100 Z2251 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z353,(R u78 Z1546 78),(R Z2408 u15 15),Z3519⟩,⟨(R u78 Z703 78),Z1810,Z2613,Z3901⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z2860,Z4089⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R u96 Z1643 96),(R u79 Z2428 79),Z3611⟩,⟨(R u79 Z770 79),(R u37 Z1879 37),Z2658,Z3991⟩,⟨Z1076,(R u100 Z2050 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4117⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1433 96),(R Z2351 u14 14),(R u96 Z3309 96)⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1698 65) 101),(R Z2484 u80 80),Z3670⟩,⟨Z883,(R u37 Z1908 37),Z2768,(R Z4023 u20 20)⟩,⟨Z1129,Z2117,(R u121 Z3037 121),Z4133⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1524 u14 14) u32 32),(R u78 Z2371 78),Z3417⟩,⟨(R u12 Z576 12),Z1756,(R (R Z2563 u58 58) u178 178),Z3769⟩,⟨(R u27 Z953 27),Z1958,Z2812,Z4042⟩,⟨(R u85 Z1168 85),Z2181,(R u121 Z3132 121),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1182,Z2197,(R u121 Z3150 121)⟩,⟨(R u78 Z288 78),Z1533,Z2376,Z3488⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1783,(R (R Z2589 u116 116) u122 122),Z3820⟩,⟨Z969,(R u37 Z1970 37),Z2824,Z4047⟩⟩,⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),(R u100 Z2260 100),(R Z3207 u122 122)⟩,⟨(R Z375 u136 136),(R u96 (R u79 Z1582 79) 96),Z2414,Z3545⟩,⟨(R u78 Z714 78),(R u100 Z1857 100),Z2636,Z3909⟩,⟨(R u21 Z1057 21),Z2019,(R (R Z2880 u64 64) u184 184),(R Z4095 u120 120)⟩⟩,⟨⟨Z88,(R Z1336 u122 122),(R u101 Z2317 101),Z3261⟩,⟨(R u65 Z437 65),(R u96 Z1654 96),Z2444,Z3641⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u121 Z2939 121),Z4122⟩⟩,⟨⟨Z139,(R u21 Z1452 21),Z2356,Z3321⟩,⟨(R u78 Z491 78),Z1730,(R u57 Z2490 57),Z3704⟩,⟨Z920,(R u101 Z1932 101),Z2777,(R Z4028 u20 20)⟩,⟨(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3100 u116 116) u122 122),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1204 u20 20) u32 32),Z2217,Z3167⟩,⟨(R u79 Z331 79),(R u96 Z1539 96),Z2387,Z3498⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1788 u36 36),Z2594,Z3825⟩,⟨Z1016,(R u101 Z1985 101),Z2849,Z4082⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1280 121),Z2276,Z3225⟩,⟨Z383,(R u96 (R u79 Z1589 79) 96),(R u79 Z2418 79),Z3598⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1866 100),(R Z2643 u116 116),Z3913⟩,⟨(R u85 Z1062 85),Z2026,(R (R Z2885 u64 64) u184 184),Z4099⟩⟩,⟨⟨(R u1 Z100 1),(R Z1340 u122 122),Z2330,Z3293⟩,⟨(R u65 Z446 65),(R u96 (R Z1658 u80 80) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),(R Z4010 u120 120)⟩,⟨(R u85 Z1106 85),Z2086,(R u121 Z2943 121),Z4126⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1470 u157 157),(R u78 Z2362 78),Z3327⟩,⟨(R u78 Z503 78),(R u100 Z1749 100),Z2547,Z3747⟩,⟨Z925,(R u101 Z1936 101),Z2798,(R Z4032 u20 20)⟩,⟨(R u21 Z1144 21),Z2161,Z3105,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1220,Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R u78 Z1543 78),Z2399,Z3505⟩,⟨(R u78 Z651 78),(R u100 Z1799 100),Z2604,Z3872⟩,⟨(R Z1039 u116 116),(R u101 Z1995 101),(R Z2854 u120 120),Z4086⟩⟩,⟨⟨(R u65 Z65 65),Z1305,(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z400 u80 80),(R u96 Z1637 96),Z2425,Z3608⟩,⟨(R u79 Z763 79),(R (R u100 Z1870 100) u116 116),Z2648,Z3917⟩,⟨(R u85 Z1068 85),(R u100 Z2042 100),(R u57 Z2926 57),Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2341,Z3302⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1677 1) 37),Z2472,Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,Z2765,(R Z4017 u20 20)⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),(R u121 Z3027 121),Z4130⟩⟩,⟨⟨Z179,Z1507,(R u78 Z2368 78),Z3359⟩,⟨(R u79 Z551 79),(R u100 Z1753 100),Z2557,Z3756⟩,⟨Z932,(R u101 Z1940 101),(R Z2803 u120 120),Z4039⟩,⟨(R u85 Z1159 85),(R Z2168 u122 122),(R u57 Z3117 57),Z4146⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,Z2252,Z3199⟩,⟨Z367,Z1553,Z2409,Z3521⟩,⟨(R u78 Z704 78),Z1811,(R (R Z2615 u59 59) u179 179),Z3904⟩,⟨(R u21 Z1046 21),(R u101 Z1999 101),Z2862,Z4090⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3240⟩,⟨(R Z405 u80 80),(R u96 Z1645 96),Z2429,Z3612⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1880 37),(R (R Z2671 u20 20) u36 36),Z3992⟩,⟨(R u21 Z1077 21),(R u100 Z2055 100),(R u121 Z2935 121),Z4118⟩⟩,⟨⟨(R u65 Z127 65),Z1435,(R Z2352 u14 14),(R Z3311 u120 120)⟩,⟨(R u12 Z474 12),(R u101 (R u65 Z1703 65) 101),(R Z2485 u80 80),Z3694⟩,⟨Z901,(R u37 Z1910 37),Z2769,(R Z4024 u20 20)⟩,⟨(R u21 Z1130 21),Z2122,(R u121 Z3039 121),Z4134⟩⟩,⟨⟨Z247,(R (R Z1526 u14 14) u32 32),Z2372,Z3447⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140),Z1758,(R (R Z2565 u58 58) u178 178),Z3795⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),Z2813,Z4043⟩,⟨(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121),(R Z4150 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4155 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1192,Z2201,Z3155⟩,⟨(R u78 Z291 78),(R u78 Z1536 78),Z2382,Z3491⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1785,(R (R Z2591 u116 116) u122 122),Z3821⟩,⟨Z972,(R u37 Z1972 37),Z2826,Z4048⟩⟩,⟨⟨(R u1 Z41 1),(R u57 (R u27 Z1251 27) 57),Z2261,(R Z3209 u122 122)⟩,⟨(R Z376 u136 136),(R u96 Z1583 96),(R u79 Z2415 79),Z3546⟩,⟨(R u78 Z717 78),(R u100 Z1859 100),Z2639,Z3910⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2020,(R (R Z2881 u64 64) u184 184),(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1337 u122 122),(R u101 Z2320 101),Z3262⟩,⟨(R u65 Z440 65),(R u96 (R Z1655 u80 80) 96),Z2450,Z3642⟩,⟨(R u12 Z795 12),(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z4004⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2940 121),Z4123⟩⟩,⟨⟨Z141,(R u21 Z1456 21),Z2358,Z3322⟩,⟨(R u78 Z492 78),Z1732,Z2511,Z3742⟩,⟨Z922,(R u101 Z1933 101),Z2778,(R Z4029 u20 20)⟩,⟨(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3101 u122 122),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1213 96),Z2218,Z3168⟩,⟨Z333,(R u96 (R u78 Z1540 78) 96),Z2388,Z3500⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1796 100),Z2598,Z3854⟩,⟨Z1026,(R u101 Z1986 101),Z2850,Z4083⟩⟩,⟨⟨(R u65 Z62 65),(R Z1282 u91 91),(R u37 Z2278 37),Z3226⟩,⟨Z386,(R u79 Z1595 79),Z2420,Z3602⟩,⟨(R (R u78 Z721 78) u80 80),(R (R u100 Z1867 100) u116 116),(R Z2644 u116 116),(R Z3914 u120 120)⟩,⟨(R u85 Z1064 85),Z2027,(R u57 Z2923 57),Z4100⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1352 27),Z2332,(R u96 Z3294 96)⟩,⟨(R u65 Z449 65),Z1659,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R u121 Z2944 121),Z4127⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R u78 Z2365 78),Z3328⟩,⟨(R u78 Z504 78),(R u100 Z1750 100),Z2548,Z3749⟩,⟨Z927,(R u101 Z1937 101),Z2799,(R Z4033 u20 20)⟩,⟨(R Z1154 u151 151),(R Z2164 u122 122),(R u57 Z3106 57),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1222 96),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z344 79),Z1544,(R Z2404 u15 15),Z3506⟩,⟨(R u79 Z656 79),(R u100 Z1800 100),Z2607,Z3899⟩,⟨(R Z1040 u116 116),(R u101 Z1996 101),(R Z2855 u120 120),Z4087⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z401 u80 80),(R u96 Z1639 96),(R u79 Z2426 79),Z3609⟩,⟨(R u79 Z765 79),(R u37 Z1873 37),Z2649,(R Z3982 u20 20)⟩,⟨(R u85 Z1073 85),(R u100 Z2044 100),(R u57 Z2927 57),Z4115⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2343,(R u96 Z3303 96)⟩,⟨(R u12 Z463 12),(R u37 (R u1 Z1678 1) 37),Z2482,Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1906 37),Z2766,(R Z4020 u20 20)⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z3028 121),Z4131⟩⟩,⟨⟨(R u100 Z180 100),Z1518,Z2369,Z3372⟩,⟨(R u79 Z556 79),(R u100 Z1754 100),Z2560,Z3757⟩,⟨Z934,(R u101 Z1941 101),Z2806,Z4040⟩,⟨(R u85 Z1166 85),(R Z2169 u122 122),(R u57 Z3118 57),Z4147⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2254 100),Z3204⟩,⟨Z370,(R u27 Z1566 27),Z2411,Z3522⟩,⟨(R u78 Z705 78),(R u100 Z1845 100),(R (R Z2616 u59 59) u179 179),Z3905⟩,⟨(R u21 Z1048 21),(R u101 Z2000 101),Z2863,Z4092⟩⟩,⟨⟨(R u65 Z70 65),Z1317,(R u101 Z2310 101),Z3258⟩,⟨(R u1 Z415 1),(R u96 Z1647 96),Z2435,Z3613⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 (R Z1888 u5 5) 37),Z2700,Z3996⟩,⟨(R u21 Z1078 21),(R Z2061 u120 120),(R u121 Z2936 121),Z4119⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1438 96),(R Z2353 u14 14),Z3317⟩,⟨(R u12 Z475 12),(R u101 (R u65 Z1704 65) 101),(R Z2486 u80 80),Z3697⟩,⟨Z903,(R u37 Z1911 37),Z2770,(R Z4025 u20 20)⟩,⟨(R u21 Z1131 21),Z2135,Z3052,Z4135⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u96 Z1527 96),(R u78 Z2373 78),Z3449⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1763,(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨(R u27 Z956 27),(R u37 Z1960 37),Z2814,Z4044⟩,⟨(R u85 Z1170 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z3138 121),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2205,Z3158⟩,⟨(R u78 Z293 78),(R u96 Z1537 96),Z2383,Z3495⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1786 u36 36),(R Z2592 u122 122),Z3822⟩,⟨Z981,(R u37 Z1973 37),Z2829,Z4049⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1268 121),(R u100 Z2263 100),(R Z3210 u122 122)⟩,⟨(R Z377 u136 136),(R u96 (R u79 Z1587 79) 96),Z2416,Z3550⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1862 100),(R Z2641 u116 116),Z3911⟩,⟨(R u85 Z1060 85),Z2021,(R (R Z2883 u64 64) u184 184),Z4097⟩⟩,⟨⟨(R u1 Z91 1),(R Z1338 u122 122),Z2325,Z3263⟩,⟨(R u65 Z441 65),(R u96 (R Z1656 u80 80) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2941 121),Z4124⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1461 21),(R u78 Z2359 78),Z3323⟩,⟨Z495,(R Z1734 u36 36),(R u121 Z2516 121),Z3745⟩,⟨Z923,(R u101 Z1934 101),Z2796,(R (R Z4030 u20 20) u120 120)⟩,⟨(R u21 Z1142 21),Z2152,(R (R Z3102 u116 116) u122 122),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1216 96),Z2219,Z3178⟩,⟨(R u79 Z334 79),(R u96 Z1541 96),Z2390,Z3501⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1797 100),Z2600,Z3866⟩,⟨(R Z1037 u116 116),(R u101 Z1987 101),Z2851,Z4084⟩⟩,⟨⟨(R u65 Z63 65),Z1288,(R u37 Z2281 37),Z3227⟩,⟨Z389,(R u79 Z1599 79),(R u79 Z2421 79),Z3603⟩,⟨(R (R u78 Z723 78) u80 80),(R (R u100 Z1868 100) u116 116),(R Z2645 u116 116),Z3915⟩,⟨(R u85 Z1065 85),Z2031,(R u57 Z2924 57),Z4101⟩⟩,⟨⟨(R (R Z113 u11 11) u131 131),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2335,(R u96 Z3297 96)⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),Z2467,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z2753,Z4014⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122),Z4128⟩⟩,⟨⟨(R u100 Z174 100),Z1496,Z2366,Z3351⟩,⟨Z505,(R u100 Z1751 100),Z2551,Z3752⟩,⟨Z929,(R u101 Z1938 101),(R Z2801 u120 120),Z4036⟩,⟨(R u85 Z1156 85),(R Z2166 u122 122),(R u57 Z3111 57),(R Z4144 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4164 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1225 96),Z2250,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z349 u69 69),(R u78 Z1545 78),(R Z2406 u15 15),Z3517⟩,⟨(R u79 Z657 79),(R u100 Z1801 100),Z2610,(R Z3900 u20 20)⟩,⟨(R Z1041 u116 116),(R u101 Z1997 101),(R Z2856 u120 120),Z4088⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R u96 Z1641 96),(R u79 Z2427 79),Z3610⟩,⟨(R u79 Z767 79),(R u37 Z1875 37),Z2652,Z3984⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u57 Z2928 57),Z4116⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1431 96),Z2346,(R u96 Z3306 96)⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),(R Z2483 u80 80),Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1907 37),Z2767,(R Z4021 u20 20)⟩,⟨Z1128,(R u121 Z2109 121),(R u121 Z3036 121),Z4132⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1521 u14 14) u32 32),(R u78 Z2370 78),Z3378⟩,⟨(R (R Z562 u76 76) u91 91),Z1755,(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨Z936,Z1957,Z2811,Z4041⟩,⟨(R u85 Z1167 85),Z2170,Z3129,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2255,(R Z3205 u122 122)⟩,⟨Z371,(R u27 Z1571 27),(R u79 Z2412 79),Z3524⟩,⟨(R u78 Z706 78),(R u100 Z1846 100),(R (R Z2618 u59 59) u179 179),Z3907⟩,⟨(R u21 Z1050 21),Z2009,Z2871,Z4093⟩⟩,⟨⟨(R u65 Z71 65),Z1322,(R u101 Z2311 101),Z3259⟩,⟨(R (R Z429 u11 11) u137 137),(R u96 Z1650 96),Z2437,Z3632⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3998⟩,⟨(R u21 Z1080 21),Z2064,(R u121 Z2937 121),(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1444 u76 76) u91 91),(R Z2354 u14 14),Z3318⟩,⟨Z479,Z1712,(R Z2487 u80 80),Z3701⟩,⟨(R Z904 u20 20),(R u37 Z1913 37),Z2771,(R Z4026 u20 20)⟩,⟨(R u21 Z1132 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3084,Z4136⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u78 Z1529 78) 96),(R u78 Z2374 78),Z3469⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1765,Z2586,Z3816⟩,⟨(R Z959 u20 20),(R u37 Z1961 37),Z2815,Z4045⟩,⟨(R u85 Z1171 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u121 Z3143 121),Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
