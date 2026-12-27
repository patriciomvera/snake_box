import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550856883) (lf 69825364353055) (lf 286736)) (node (lf 10403111059) (lf 2105533) (lf 132506789159081) (lf 786467)) (node (lf 88255274378863047984037892) (lf 745551) (lf 1007667) (lf 16107724912)) (node (lf 1433763) (lf 1761491) (lf 3227907) (lf 1433763))) (node (node (lf 4630585349) (lf 34088551858214) (lf 8634112179769926238370) (lf 286748)) (node (lf 30238650327059) (lf 13758963909) (lf 7584194661) (lf 100066832859176)) (node (lf 56628003282983) (lf 6241755205) (lf 17114800375) (lf 14362173526)) (node (lf 15906250925) (lf 51682885648406) (lf 3309861) (lf 15906250925))) (node (node (lf 4764917767) (lf 1548349) (lf 1892455) (lf 17046683676)) (node (lf 963870385950048390) (lf 56630687883271) (lf 62129856897071) (lf 12080382004)) (node (lf 127005875364007) (lf 7449731143) (lf 1007707) (lf 136354743648356)) (node (lf 11879702695) (lf 16846135515) (lf 3178821) (lf 11879702695))) (node (node (lf 9740205138888510980100) (lf 69823216672815) (lf 136904835916005) (lf 16643981342)) (node (lf 303139) (lf 44535120453641) (lf 8855513644349823500462) (lf 136351656640566)) (node (lf 128104447402149) (lf 53331750395977) (lf 69827176546366) (lf 128104447402149)) (node (lf 132503030849705) (lf 1826911) (lf 3211615) (lf 132503030849705)))) (node (node (node (lf 1204357) (lf 33538661720085) (lf 122610177982670) (lf 548880)) (node (lf 1220629) (lf 565315) (lf 9150634525732254580904) (lf 15435874339)) (node (lf 99517145063557) (lf 1794253) (lf 67076786634802) (lf 117661166649416)) (node (lf 1925307) (lf 14430134419) (lf 3326211) (lf 1925307))) (node (node (lf 11074084997) (lf 105015642742935) (lf 59380406698052) (lf 12214255644)) (node (lf 47830836371463) (lf 15369609413) (lf 7315693645) (lf 117659019165736)) (node (lf 56628540203047) (lf 14027432133) (lf 17114783975) (lf 139652339056726)) (node (lf 15906349229) (lf 122609976533143) (lf 3326247) (lf 15906349229))) (node (node (lf 13355786375) (lf 33538661785629) (lf 60480052543526) (lf 12080021534)) (node (lf 10067542152) (lf 127007486189767) (lf 69826438291503) (lf 15772057652)) (node (lf 8486322024707295297670) (lf 4058707078566841466894) (lf 17114816731) (lf 131956831289446)) (node (lf 16040452263) (lf 14967070875) (lf 3227975) (lf 16040452263))) (node (node (lf 11342520453) (lf 12819325111) (lf 132506789404873) (lf 12080021539)) (node (lf 1351843) (lf 43985364631560) (lf 62129789829200) (lf 14362001475)) (node (lf 1044931881915957412) (lf 53331750363153) (lf 9445881521099734106334) (lf 1044931881915957412)) (node (lf 16174686381) (lf 53332690001999) (lf 3342691) (lf 16174686381)))) (node (node (node (lf 1335431) (lf 32988905898004) (lf 6510329948) (lf 786448)) (node (lf 12147925139) (lf 1614019) (lf 909419) (lf 1335403)) (node (lf 125905692565637) (lf 1925327) (lf 2023603) (lf 13422649416)) (node (lf 4094042157) (lf 14765670548) (lf 3178773) (lf 4094042157))) (node (node (lf 13221666949) (lf 1107989974220161174) (lf 59380406452260) (lf 14362001436)) (node (lf 10256777031044682629126) (lf 1630279) (lf 132507057823949) (lf 15771959336)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 16577781943) (lf 1925216)) (node (lf 4228259887) (lf 1108003719927611542) (lf 3260715) (lf 4228259887))) (node (node (lf 13356032135) (lf 12685107381) (lf 128108608413863) (lf 13422362654)) (node (lf 12483518610) (lf 127007083520135) (lf 140203907735783) (lf 13087719478)) (node (lf 26940786663433) (lf 14966972615) (lf 7315628093) (lf 16108052592)) (node (lf 1450033) (lf 6510321755) (lf 3293515) (lf 1450033))) (node (node (lf 9887797121270329483268) (lf 17114325167) (lf 128108608430249) (lf 548899)) (node (lf 1351717) (lf 128107132035269) (lf 132507192107241) (lf 15301640259)) (node (lf 1044931881915941000) (lf 132505178595529) (lf 9445881518900173848766) (lf 1044931881915941000)) (node (lf 3691421747) (lf 53332689936415) (lf 3211631) (lf 3691421747)))) (node (node (node (lf 873787397950718084) (lf 846776247694688404) (lf 1859683) (lf 16107044880)) (node (lf 1220741) (lf 1613893) (lf 1958123) (lf 16644333688)) (node (lf 8412526037914533249156) (lf 1679437) (lf 1859795) (lf 139651399532616)) (node (lf 7315365933) (lf 1761367) (lf 3326235) (lf 7315365933))) (node (node (lf 1543577607) (lf 1531963) (lf 1062977070778040484) (lf 876572)) (node (lf 14429642887) (lf 56630687899719) (lf 1067481769849749676) (lf 12080144436)) (node (lf 100616656707719) (lf 5436465223) (lf 16712122600) (lf 126459138850916)) (node (lf 7449468967) (lf 6376087635) (lf 3211583) (lf 7449468967))) (node (node (lf 40134925950983) (lf 34638576148511) (lf 9076843046387410583718) (lf 15435874334)) (node (lf 414364153013288972) (lf 7896134315035445444742) (lf 140203907735727) (lf 125356540198966)) (node (lf 26391030841352) (lf 53331750412361) (lf 7248511036) (lf 136355548954736)) (node (lf 62125695639569) (lf 6510321693) (lf 3277139) (lf 62125695639569))) (node (node (lf 5570207763) (lf 1564849) (lf 136904835899561) (lf 13422362659)) (node (lf 55528894308389) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 876611)) (node (lf 1433773) (lf 1728595) (lf 17249018097) (lf 1433773)) (node (lf 3691405331) (lf 69825364451359) (lf 3187075) (lf 3691405331))))) (node (node (node (node (lf 155655) (lf 12282388627) (lf 105785658228184424664121374) (lf 1335312)) (node (lf 12013723795) (lf 2105521) (lf 136904835670185) (lf 1335392)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 811091) (lf 16644595832)) (node (lf 1532079) (lf 1794259) (lf 3252619) (lf 1532079))) (node (node (lf 2483200005) (lf 34088551858198) (lf 1876069) (lf 1335324)) (node (lf 47830836371475) (lf 125907840344261) (lf 7584194637) (lf 11274838056)) (node (lf 30239321546759) (lf 7315497029) (lf 16712130791) (lf 15772336214)) (node (lf 12684992677) (lf 47834259308566) (lf 3211559) (lf 12684992677))) (node (node (lf 4765048839) (lf 33539064504349) (lf 61029808365607) (lf 286750)) (node (lf 1237141) (lf 98531217785703672605851654) (lf 69826572574799) (lf 125356405981236)) (node (lf 127005875298439) (lf 5302181903) (lf 1007675) (lf 139653278580836)) (node (lf 12819243183) (lf 14832853147) (lf 3227973) (lf 12819243183))) (node (node (lf 11342520455) (lf 69823216672799) (lf 128108608659657) (lf 17046683678)) (node (lf 319523) (lf 44535120437257) (lf 9372026984762365821102) (lf 139650191573046)) (node (lf 128104984289445) (lf 62127843418185) (lf 69827176415294) (lf 128104984289445)) (node (lf 16174686383) (lf 53332690034775) (lf 3318163) (lf 16174686383)))) (node (node (node (lf 1335429) (lf 32988906012708) (lf 139652943790286) (lf 1597456)) (node (lf 29139004465171) (lf 581699) (lf 9150666052579047833768) (lf 15436374118)) (node (lf 125906229469349) (lf 1925325) (lf 2056439) (lf 13422559304)) (node (lf 1053944579064430754) (lf 14698569875) (lf 3350935) (lf 1053944579064430754))) (node (node (lf 13221568645) (lf 135801968320663) (lf 59380406698020) (lf 548892)) (node (lf 47832447049751) (lf 13758931077) (lf 7315693613) (lf 11275075624)) (node (lf 56628540137479) (lf 14832771277) (lf 17114783959) (lf 15301640288)) (node (lf 15906218125) (lf 1108007568553951430) (lf 3162411) (lf 15906218125))) (node (node (lf 10134610055) (lf 4094074925) (lf 56631426072614) (lf 12214255646)) (node (lf 32437673631771) (lf 113812943986823) (lf 110620845065368920025317422) (lf 131953475846196)) (node (lf 1384489) (lf 14027448519) (lf 17114816699) (lf 136354877866086)) (node (lf 16040583343) (lf 14698569883) (lf 3162443) (lf 16040583343))) (node (node (lf 13490004101) (lf 17114325179) (lf 132506789404841) (lf 12080930868)) (node (lf 1368227) (lf 43985364615176) (lf 62129789829168) (lf 14362894422)) (node (lf 8560081976655523119240) (lf 62127843385361) (lf 9445881521099734106302) (lf 8560081976655523119240)) (node (lf 16174686377) (lf 69825498701911) (lf 3178861) (lf 16174686377)))) (node (node (node (lf 1597575) (lf 103366241173668) (lf 53332622934096) (lf 15301640208)) (node (lf 1220755) (lf 1630403) (lf 876643) (lf 1925283)) (node (lf 125906229436549) (lf 1794243) (lf 2056419) (lf 15772221512)) (node (lf 7315267629) (lf 14094467220) (lf 3227925) (lf 7315267629))) (node (node (lf 13221798021) (lf 1107986125593821334) (lf 130307766132901) (lf 786460)) (node (lf 12282159251) (lf 47834058006599) (lf 132507057823917) (lf 131952670539816)) (node (lf 100617059377319) (lf 14832738445) (lf 16577650871) (lf 16107044960)) (node (lf 7449485359) (lf 1108007568553853078) (lf 3309867) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 12685058221) (lf 9076870068535266394310) (lf 14362001438)) (node (lf 14631002258) (lf 127008023109831) (lf 132507192058063) (lf 109963377180726)) (node (lf 26391030841380) (lf 16040714439) (lf 8188166236) (lf 16644923512)) (node (lf 62125695688745) (lf 6241869853) (lf 3342667) (lf 62125695688745))) (node (node (lf 13691617421) (lf 140200551866551) (lf 136905372803301) (lf 1597475)) (node (lf 29140078370853) (lf 114912455598217) (lf 141303419347177) (lf 15302418532)) (node (lf 483373) (lf 132505178579145) (lf 9408965512754617893054) (lf 483373)) (node (lf 3959857203) (lf 69825498701855) (lf 3285391) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 103366241058964) (lf 6913040483) (lf 16643981328)) (node (lf 1482901) (lf 55530505183301) (lf 1925347) (lf 17046683683)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 1859763) (lf 14362083414)) (node (lf 7315234829) (lf 47834326425623) (lf 3178789) (lf 7315234829))) (node (node (lf 2617319431) (lf 4228358203) (lf 1044961022799544484) (lf 1925148)) (node (lf 14429905047) (lf 47833655336967) (lf 1957999) (lf 13087703092)) (node (lf 127005875314855) (lf 6376005711) (lf 17181909224) (lf 15301697636)) (node (lf 4228243471) (lf 4501428942933745877018) (lf 3244351) (lf 4228243471))) (node (node (lf 40133315338245) (lf 69823216705591) (lf 9076870068535266164902) (lf 876574)) (node (lf 34636696870935) (lf 8486430125394151096454) (lf 140203773452495) (lf 126456051843126)) (node (lf 26391030824968) (lf 62127843434569) (lf 2089087) (lf 139654083887216)) (node (lf 11215841098488869093392) (lf 6241755165) (lf 3293523) (lf 11215841098488869093392))) (node (node (lf 10134659219) (lf 2105535) (lf 128108474212521) (lf 13423108168)) (node (lf 55528894341157) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 1597547)) (node (lf 1417379) (lf 6107619411) (lf 3162371) (lf 1417379)) (node (lf 12282405043) (lf 69825364418639) (lf 3219847) (lf 12282405043))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 140202699612375) (lf 12080021520)) (node (lf 14161240211) (lf 140750240579760) (lf 9150666052579048063176) (lf 15301640227)) (node (lf 95119098552453) (lf 1695949) (lf 811059) (lf 17046683715)) (node (lf 1925295) (lf 1728659) (lf 3260675) (lf 1925295))) (node (node (lf 4630683653) (lf 30239925518358) (lf 59930162520101) (lf 11274616860)) (node (lf 47832446984211) (lf 15369576645) (lf 7584194605) (lf 13087604776)) (node (lf 56628540153895) (lf 7315628109) (lf 16712130775) (lf 131955757547606)) (node (lf 11611185293) (lf 51682885550102) (lf 3227943) (lf 11611185293))) (node (node (lf 10134560903) (lf 4094124085) (lf 61029808136231) (lf 1335326)) (node (lf 10134659209) (lf 98531217821735768159698950) (lf 69826572574767) (lf 126455917625396)) (node (lf 6715398561535624495238) (lf 7449862223) (lf 8523833435) (lf 15435915366)) (node (lf 16040468655) (lf 14967070931) (lf 3342661) (lf 16040468655))) (node (node (lf 13490004103) (lf 69823216607263) (lf 128108608659625) (lf 11274616867)) (node (lf 417827) (lf 43985364631620) (lf 1974385) (lf 13422362691)) (node (lf 128104447385737) (lf 62128917192781) (lf 69826371108926) (lf 128104447385737)) (node (lf 11879686313) (lf 69825498701915) (lf 3228003) (lf 11879686313)))) (node (node (node (lf 1597573) (lf 32988906012692) (lf 53332690051153) (lf 13422362640)) (node (lf 29139004465157) (lf 680003) (lf 9150666052578913616040) (lf 876579)) (node (lf 125905424130181) (lf 1695939) (lf 2023651) (lf 125357748158536)) (node (lf 1417261) (lf 14832787605) (lf 3178761) (lf 1417261))) (node (node (lf 11074117765) (lf 855784546461073558) (lf 55531914428452) (lf 1597468)) (node (lf 47832446984199) (lf 15369543813) (lf 7315497005) (lf 125355600674856)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 17114783927) (lf 15435874400)) (node (lf 1433647) (lf 999917328870719638) (lf 3195179) (lf 1433647))) (node (node (lf 11208417415) (lf 4094074909) (lf 60480052314150) (lf 548894)) (node (lf 50029859676187) (lf 127008023060679) (lf 110621361578709332567638062) (lf 139650057355316)) (node (lf 26940786663461) (lf 14966989007) (lf 1144052309766652090) (lf 139653412798566)) (node (lf 16040452239) (lf 9224371956933029675162) (lf 3195211) (lf 16040452239))) (node (node (lf 110512261111941) (lf 12819292335) (lf 136904835915977) (lf 12214255651)) (node (lf 1466531) (lf 110514274869385) (lf 62129789599792) (lf 786499)) (node (lf 1044928033423917192) (lf 62128917192721) (lf 9445881521099733975230) (lf 1044928033423917192)) (node (lf 1080961229026328744) (lf 53332690001951) (lf 3309933) (lf 1080961229026328744)))) (node (node (node (lf 1335443) (lf 103366241173652) (lf 6510329936) (lf 15435874320)) (node (lf 12147925139) (lf 1728707) (lf 1007723) (lf 16107044899)) (node (lf 6641602578041397330052) (lf 1925339) (lf 2056403) (lf 131954818023496)) (node (lf 4094009381) (lf 120960373522580) (lf 3211543) (lf 4094009381))) (node (node (lf 7231862348606289805445) (lf 1107989974220062870) (lf 128108474179749) (lf 15301640220)) (node (lf 14429642899) (lf 56630151028807) (lf 132507057627309) (lf 139649252048936)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 2039929) (lf 16643981408)) (node (lf 4228243495) (lf 9076798001593970114710) (lf 3326251) (lf 4228243495))) (node (node (lf 1122313) (lf 103916332548268) (lf 9076870068535266394278) (lf 786462)) (node (lf 14631256219) (lf 127008023044231) (lf 132507192058031) (lf 117659958689846)) (node (lf 216195324652584968) (lf 16040845519) (lf 8188166204) (lf 17046683755)) (node (lf 26941055115281) (lf 6510321741) (lf 3178833) (lf 26941055115281))) (node (node (lf 1204243) (lf 140200551833775) (lf 132506789388489) (lf 1335363)) (node (lf 55528357437477) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 15435874371)) (node (lf 385059) (lf 114912791199944) (lf 17249067257) (lf 385059)) (node (lf 3557187603) (lf 69825364451415) (lf 3342703) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 106993846205060452603936802) (lf 17046683664)) (node (lf 12147925125) (lf 11953832472922519257092) (lf 2056427) (lf 17046986878)) (node (lf 1368103) (lf 6241787981) (lf 1728691) (lf 125358687682646)) (node (lf 11879686309) (lf 52232641372183) (lf 3195173) (lf 11879686309))) (node (node (lf 4764803079) (lf 4501284810151336230938) (lf 1062975421309026468) (lf 16107044892)) (node (lf 118209782145171) (lf 56629748359175) (lf 69826572574823) (lf 109963242962996)) (node (lf 127004935774343) (lf 7449747535) (lf 2056315) (lf 15772450916)) (node (lf 7449600047) (lf 14967087323) (lf 3277119) (lf 7449600047))) (node (node (lf 40134925950981) (lf 69823216705567) (lf 9076870067985174806694) (lf 1925150)) (node (lf 52231030431767) (lf 8486466157489704943750) (lf 140203773452463) (lf 15772074038)) (node (lf 97318121824421) (lf 62128917192783) (lf 69827243532351) (lf 139654620758136)) (node (lf 11216124826914795126800) (lf 12839366271999406604316) (lf 3178845) (lf 11216124826914795126800))) (node (node (lf 10403094675) (lf 1548465) (lf 136905372803273) (lf 14362001443)) (node (lf 55528894275589) (lf 1044949476249731208) (lf 1007715) (lf 1925315)) (node (lf 1532077) (lf 5839151123) (lf 3187075) (lf 1532077)) (node (lf 12550840499) (lf 52232641437727) (lf 229392) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 33538661834773) (lf 140202699579599) (lf 12214255632)) (node (lf 7748434236364146507923) (lf 1597507) (lf 9150666052579048063144) (lf 15302156388)) (node (lf 125905692598437) (lf 1679555) (lf 679987) (lf 17047249022)) (node (lf 1532067) (lf 14698602707) (lf 3293443) (lf 1532067))) (node (node (lf 4630814725) (lf 34088551759894) (lf 59930162274341) (lf 12080021532)) (node (lf 30238650327047) (lf 13490495621) (lf 62129722466349) (lf 109962437656616)) (node (lf 56627600613383) (lf 7315496973) (lf 16712130743) (lf 136353804124246)) (node (lf 15906218149) (lf 118211661586583) (lf 3309863) (lf 15906218149))) (node (node (lf 11208302727) (lf 4094124061) (lf 60480052543558) (lf 11274616862)) (node (lf 1237129) (lf 118211393167559) (lf 69826438291535) (lf 12080472116)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 8523833403) (lf 15772467302)) (node (lf 12819226791) (lf 16846151899) (lf 3211591) (lf 12819226791))) (node (node (lf 110512261111943) (lf 11732696719070832476190) (lf 136905372803303) (lf 11275624488)) (node (lf 811043) (lf 40136872591368) (lf 62129722499121) (lf 13423370312)) (node (lf 792726454291169416) (lf 62128917192777) (lf 141304358887647) (lf 792726454291169416)) (node (lf 132503030833321) (lf 53332690034719) (lf 3309923) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 29140413874196) (lf 53332622934096) (lf 14362001424)) (node (lf 1243008891726479364) (lf 811075) (lf 893035) (lf 1925155)) (node (lf 125906229502117) (lf 1794255) (lf 2023635) (lf 126457259802696)) (node (lf 3288703013) (lf 14765670596) (lf 3326221) (lf 3288703013))) (node (node (lf 11074183301) (lf 1107989974220161190) (lf 486444291670442020) (lf 13422362652)) (node (lf 10256632915856606773254) (lf 8412634141899923931268) (lf 110016382146554406048989228) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 16577781975) (lf 876640)) (node (lf 3288719399) (lf 1108007568553951382) (lf 3244331) (lf 3288719399))) (node (node (lf 13355901063) (lf 4094009373) (lf 131407277777095) (lf 1597470)) (node (lf 10404369013426501148690) (lf 118210990497927) (lf 110621361574202983892762670) (lf 12214362166)) (node (lf 22542605918217) (lf 16040730831) (lf 8255283261) (lf 16107044971)) (node (lf 8781505959783715618958) (lf 1810525) (lf 3244363) (lf 8781505959783715618958))) (node (node (lf 13490266249) (lf 17114325175) (lf 136904835915945) (lf 12215148598)) (node (lf 1859747) (lf 128106595147913) (lf 62129655382064) (lf 1597536)) (node (lf 1044931881915957384) (lf 101553901350691461298487312) (lf 9445881521099197104318) (lf 1044931881915957384)) (node (lf 1466419) (lf 69825498701903) (lf 3342701) (lf 1466419)))) (node (node (node (lf 1597587) (lf 99517749035156) (lf 6510313552) (lf 1925136)) (node (lf 12147925125) (lf 1859779) (lf 1941739) (lf 16107462768)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 2056371) (lf 136352864600136)) (node (lf 7315234853) (lf 14765555860) (lf 3277079) (lf 7315234853))) (node (node (lf 1105927) (lf 9076653868811560468630) (lf 1062977070778040516) (lf 15435874332)) (node (lf 12282159239) (lf 43435608825863) (lf 1080994218401956012) (lf 100067638165556)) (node (lf 127005338443943) (lf 1695823) (lf 17181909238) (lf 17046683744)) (node (lf 3154436111) (lf 6376104027) (lf 3178801) (lf 3154436111))) (node (node (lf 22541129293831) (lf 1564735) (lf 8781695141208057757862) (lf 15301640222)) (node (lf 51129237069845) (lf 8486466157489772093634) (lf 140203907735759) (lf 12214599734)) (node (lf 22542538801160) (lf 1712209) (lf 8188035132) (lf 17047576702)) (node (lf 62125695672361) (lf 53332555702301) (lf 3227987) (lf 62125695672361))) (node (node (lf 1543675923) (lf 1564861) (lf 132506789388457) (lf 1597603)) (node (lf 29139809902597) (lf 936859236700815496) (lf 9445818464107209818288) (lf 15436636262)) (node (lf 10994736881380318609442) (lf 131955422773452) (lf 17249067249) (lf 10994736881380318609442)) (node (lf 3959873587) (lf 52232909938719) (lf 3252619) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 15504023779) (lf 245788)) (node (lf 1237015) (lf 11953940561512599404548) (lf 1941613) (lf 98967321215016)) (node (lf 30239724216359) (lf 7315529805) (lf 1126035161941164210) (lf 126458199326806)) (node (lf 11879686285) (lf 51682885648454) (lf 3227941) (lf 11879686285))) (node (node (lf 2617434119) (lf 12685107379) (lf 1062977070777794724) (lf 16643981340)) (node (lf 118209782145159) (lf 56630687948871) (lf 62129856897103) (lf 117659824472116)) (node (lf 100617059360903) (lf 6375989319) (lf 1040507) (lf 131956697071716)) (node (lf 4058562945784431820814) (lf 14832853203) (lf 3350935) (lf 4058562945784431820814))) (node (node (lf 40134926016521) (lf 34638307647519) (lf 132506789404901) (lf 16107044894)) (node (lf 1335331) (lf 1646665) (lf 140203773255855) (lf 131953610063926)) (node (lf 92919941079177) (lf 53331750412305) (lf 69827176546398) (lf 92919941079177)) (node (lf 11879702697) (lf 14832845004) (lf 3342685) (lf 11879702697))) (node (node (lf 12013707411) (lf 17248526513) (lf 136905372803241) (lf 14362632278)) (node (lf 88253503491431971867082756) (lf 647235) (lf 1007699) (lf 16107044931)) (node (lf 1925293) (lf 12470404365078690807826) (lf 3195139) (lf 1925293)) (node (lf 12148170899) (lf 69825364418591) (lf 245776) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a3afc2b9073d 0x8d23b0c2bf07d2 0x8c2116c22d0a22 0x14fc2b1423583f6) (w 0x62a3b2c2630ec7 0x158a135c26b04e2 0x101c1d5476789fe 0x141411247698a56)) (q (w 0xae41d2476b8896 0x1dbe1f987648edb 0x5dc130811f0441 0x160c2cd85af0202) (w 0x142bd85810afa 0x144428d84548b37 0x1dce25e85608ee3 0x1dd628785150ad1))) (q (q (w 0xe823bbc5010445 0x7c411147798a0e 0xeba3bec0ab0ef7 0x14fc2ab477f8a56) (w 0xeb428783b28f03 0xece1538392875b 0x106c2234783813a 0x1e1e04d83908f0b)) (q (w 0x14ea3c4c5fb0b99 0x11ec21b478b8906 0x1e3e16683b08f1b 0xe7c3c8c4ff0abd) (w 0x1e5616783ac8f27 0x189a057c595015d 0x144410a45958136 0x1e660f2818a8f2f)))) (q (q (q (w 0x6de0dd81b70441 0x1ca20ddc1f1041d 0x1af23cdc5210a4a 0xf84209479d8136) (w 0x1e8629385388f3f 0x26c36647a38906 0x1e9e04d86ca8f4b 0xc0c2d985e30ba1)) (q (w 0x149429b47a982ee 0x1eb629385368f57 0x1e4a3d7c0950031 0xa121a1c343068e) (w 0xb3c00c434783d6 0x5dc2c585b48f27 0x1ec61c083908b6b 0x10b23d9c52d0461))) (q (q (w 0xca417d47b58a0a 0x6740c5432985f2 0x1a643818018833b 0x1c0e1f584148d33) (w 0x1e4a3dbc2730315 0x3ac0b647938526 0x147411947b981d2 0x16cc0bb47bb8a1e)) (q (w 0x1ef629085368b67 0x5ba3dfc4bd0ac9 0x5c209ec471027a 0xe823e0c1e50206) (w 0x77c0b747c38ece 0x7f4060818b009a 0x1f063e087b90106 0x193e322864f0031))))) (q (q (q (q (w 0x8ca3e2c0b9016a 0x3ac076866f0a66 0x12040f5816e8f8f 0xf6412685568f93) (w 0x1f360f8820c8f97 0x2743d747cf849a 0x1f461e0851e8f5f 0xeba3e9c2ad0725)) (q (w 0x3e410547d58702 0x1f66152843a8faf 0x10523edc5010aad 0x1e242f847dd86ce) (w 0xa6417247898606 0x1f860f882208fbf 0x142d785f70b01 0x10ec0d384b68fc7))) (q (q (w 0x3e40a947e5886e 0x1fa61e783948fcf 0xb923f5c4a109dd 0x7c410547ed86ce) (w 0x1fc62fb85ce8fdf 0x85a3f9c4fd0855 0x162c2c447f583f6 0x162e100851e8b13)) (q (w 0x1b7a3fbc2010315 0xc5a3fcc6d90942 0x13e427a834b096a 0x152c0c547fb8526) (w 0x1ffe0f882248ffb 0x12400c36d0829 0xa122c0c5830b02 0x12e22c1c1c70382)))) (q (q (q (w 0x200e27a84f9065a 0x154a402c5b50be9 0x1fdc11848078646 0x84a3fbc0eb0282) (w 0x4dc0c5480983f6 0x1f8e3f181769017 0x5da406c369082d 0x141411045af8b5e)) (q (w 0x204627e8428901f 0x62a2e7c5cf0605 0x12842ac481384a2 0x205e0178214902b) (w 0x183240cc1a30429 0x158a40dc36706da 0x15ec002481d8a02 0x12743fe457b8afa))) (q (q (w 0x1ff61f084108afb 0x83240fc2ad0875 0x93410648218fb6 0x209629f87ca9047) (w 0x1ad2413c0890729 0x14e2414c6a907d6 0x154a415c4510a46 0x92c2aa482d8942)) (q (w 0x2ac1d2482f894a 0xe7a419c3ed1063 0x94c409483589fe 0x20de1ec840e9027) (w 0xe4a41cc299072d 0x1414215483b8702 0xcb427a483d841e 0x140c223483f89f2)))))) (q (q (q (q (q (w 0x157a421c3a31083 0x13740c54845897a 0x7ec40b8808908f 0x2f41c483b0902f) (w 0xe041d848498a66 0x213620d84489097 0x5f40fe81170425 0x13c028823282fb)) (q (w 0x2146078821a909f 0x1eba429c5030895 0x11b429c47af8526 0x21560e3814688db) (w 0x215e28e87bb0462 0x215242cc1250899 0xec41198231109e 0x12f4224484f8176))) (q (q (w 0x216e1ff876490ab 0xeea42ec09b042d 0x157a066c37b019a 0x2ec3e3485f8a7e) (w 0x1552427c84f10c3 0xac422e48638942 0x1d8a433c4bb10cb 0x1144119486984ae)) (q (w 0xac1c944518762 0x21b6015839690d7 0x21be29184610a71 0x852438c4670a75) (w 0xdac17548738136 0x21de0a0822e90eb 0x8ba43cc8530745 0x1d8a43dc52d04de)))) (q (q (q (w 0x70c0ce487d87fe 0x70e04d8392833b 0x15aa43fc4bd10bd 0x2206294845d0a26) (w 0x2202441c51b0425 0xe040e1488189ba 0x221e0e2856a910b 0x11522c4c5890009)) (q (w 0x14fc2a948898a52 0x223602f82ea9117 0x197a447c2b90745 0x1132448c6df0156) (w 0x13440a348938572 0x14b42b5822f09b2 0x1ede13a87b6912b 0x15aa44bc113042d))) (q (q (w 0x72411748998976 0x8d40e382329137 0x14c443b489d83f6 0x206640c821690ef) (w 0x227e00480070181 0x228608e82570459 0x2142451c4bd09d5 0xdac27748518482)) (q (w 0x229e20d844a914b 0x14b411a48a98572 0x15f42b548ab84de 0xe4c1528116915b) (w 0x128432f48af842e 0x22ce026822e9163 0x2172430c21d10c1 0x95245ac0e901da))))) (q (q (q (q (w 0x15aa45bc1790306 0x107c22948b98a2e 0x22f629f85609177 0x15c42b684d90af9) (w 0xc0c3f885c2917f 0x15bc28585708fe3 0x7ec0ff80c08adf 0x153624e854c8ae3)) (q (w 0x138216ec29305b9 0xa4c16b44e18932 0xb6e14982da85af 0xb62210c2970841) (w 0xa4415742d98526 0x5160758144855f 0x51a0a4c0eb0291 0x1264271414781d6))) (q (q (w 0x12de24b84b689c7 0x45a25cc4970971 0x3a408a411781d2 0x4660748118822b) (w 0x8d208dc0e90235 0x149429c48c18a4e 0x676074819c9187 0x4b2257c48f095d)) (q (w 0x38c098412d81c6 0x4be071812e8263 0xa7a1bfc28d06fd 0xa2c162429f8512) (w 0xb0e14582c2858b 0x133207fc0e101fd 0xa2414e44cd8922 0x133e24884ce853b)))) (q (q (q (w 0x1072265c4910995 0x384080441d8926 0x4f6033813c8203 0x1fea3fbc5310fed) (w 0x61c0be47fb82fe 0x215e287885682fb 0x10421a1c3fb0685 0xfdc06648c587b2)) (q (w 0xfde10e884e819b 0x122cdc0e10b35 0x15fc00245878b0e 0x162c280048aff) (w 0x5da2c2c5ab02ed 0x16c40bb45ab8b5a 0x16b62e5830282ef 0xc0a2d8c5cd0605))) (q (q (w 0x174c18145cb8ba2 0x17362ed837e8607 0xdfa2e8c5d706fd 0x179420e437f8bb2) (w 0x175e2f4841c8ba7 0x161220ec5e70839 0x17e42d645858bf2 0x16762fd859c8b5b)) (q (w 0x16aa2bfc5fb0afd 0x17ec2d845ab8bf6 0x164e2fb85928b63 0x16922cfc5f70b3d) (w 0x17dc2e145a58bee 0x17262fb85c88b87 0x174a2e8c5f70ba1 0x17cc00245d38bee))))))) (q (q (q (q (q (q (w 0x5de2f98176800b 0x172a2c3c5e30b0d 0x178c2e645cb8bc6 0x16662df85988b9b) (w 0x163a2d4c5bf0b51 0x1bf400c458f8b7e 0xc3618680188b7f 0x6214ac2950031)) (q (w 0x19cc00c42918522 0x176e37d80188bb3 0x62143c2870031 0xa5c00c42938526) (w 0xc1e1838018852f 0x62189c3130031 0x1bcc00c45e38d4a 0x179e37380188bcb))) (q (q (w 0x622f4c7070031 0x1bac00c45f38e02 0x17e636880188bef 0x622fdc6f70031) (w 0x1aec00c46738dde 0x182e30580188d4b 0xc5a00cc62d0031 0x19dc18b4017802e)) (q (w 0x3600683168c5b 0x18b2009c013062d 0x1a4c2df43178d26 0x108607784208b7f) (w 0x176a2ecc0df0bb1 0x19d414345db8d22 0xa5e0778296850f 0x10722ebc0e70bad)))) (q (q (q (w 0x39c2e9441d81ce 0x178e33385e28ba7 0x179a2f2c6870bc9 0x1a742f445e78cf6) (w 0x17ce34b85f28bd3 0x17e22fbc67f0bed 0x1a2c2fd45f98cde 0x18b634186728bf7)) (q (w 0x182a339c66b0d49 0x188c00c46038c06 0x182e3fb822c8033 0x1f021fbc53307ed) (w 0x3e441e467783f6 0x156424f843c8d4b 0xe5c1c983cf0a32 0x1b4607c84308d77))) (q (q (w 0x1b9e07c87b50415 0x1bae0fa81f30fc5 0x1bbe108820d01ee 0x85c40c8029022d) (w 0x4c00b86988de7 0xa4237bc753001a 0x88a37dc0b70166 0x98c3be46fd8156)) (q (w 0x42c0ff82168e03 0x1d4e3db87b28e0f 0x178a3dac2990725 0x13d23e0c0930132) (w 0x16023fbc46b09a2 0xe841d2837d0576 0x1b2c25e86c4907b 0x1bec14982f8909f))))) (q (q (q (q (w 0x85a463c0b3016e 0xe1414848c98212 0xe52465c3970f0e 0x14043eb48cd8532) (w 0x12ec2b048cf90c6 0x234e04f83b091a3 0x5f40fe802f0425 0x10ac27e855282fb)) (q (w 0x235e1b382ea91ab 0x85246cc0f10859 0xc0a0bec1fd02fa 0x213246dc35d06ca) (w 0x7e411148dd824a 0x238601982ae91bf 0x1592471c1250895 0x1da2472c26307e6))) (q (q (w 0x12f422348e7858e 0x48c11248e98836 0x3400985e891d7 0x127c27448ed8eae) (w 0x23c612e856291df 0x384073842b0d09 0x1fa604487e891e7 0x1bc447ac4a10851)) (q (w 0x155247bc289051e 0x218a47cc48f092a 0x5dc2de48fb8a7e 0x15ca2dec23b04ce) (w 0x7dc28448fd84de 0x24062a1855691ff 0x14ac2b94903848e 0x13040908448920b)))) (q (q (q (w 0x6c40d98560920f 0x7742c285b69213 0x242e2d685d483bb 0x243629782cd0755) (w 0x9414e85890b89 0x7ec10a429d8512 0x2446249842a921f 0x9bc1428253117d)) (q (w 0x141422549138aee 0x245e0d88220922b 0x246607180e102ad 0x112a212c4250a11) (w 0x6bc426491b8082 0x106c215491d8366 0xcfc1a28446923f 0x246e01f891a9243))) (q (q (w 0x10c2491c4d109f1 0x157a492c321064a 0x15ba493c4950922 0xb34229492989a2) (w 0x24b626884691257 0x157a497c41b1235 0x24c61f78415067a 0x1552488c48f1221)) (q (w 0x1552499c4ab0322 0xcc14849359022 0x12ac3f98932926f 0x24e601181569267) (w 0x3400b80130bc9 0x24f61c0878e9277 0x158249bc0e9126d 0xcbc1ef493f8a8e)))))) (q (q (q (q (q (w 0xa4a4a1c3931283 0x17b42574945802e 0x17d426545ed8b96 0x25262a08556928f) (w 0x252e23484d108a9 0x253626a814108a9 0x9bc48981e9117d 0x17da489c5770a5a)) (q (w 0x1c8c00b800d0026 0x25461ac8414929f 0x22ba4a9c5130ae5 0x1e0c0ff80951032) (w 0xb3c05f83b0915f 0x9ac45f49558a66 0x9ac45649578aee 0x22b62bb81e903c6))) (q (q (w 0x55a4acc41b0859 0xd04225495b824a 0x2576092841b11ba 0x22b423484d1107d) (w 0x24324afc57709a2 0xcbc157490d8702 0x2544b0c3910726 0x2fc0a349638012)) (q (w 0x259e1f9841092cb 0xaba4b4c013126d 0xe441c9832f001a 0x1d5c00b88ec92d7) (w 0x234e15888d291db 0x13aa3fac09d0fe9 0xf8420a496d899e 0x25c61a9857292df)))) (q (q (q (w 0x25ce0f481e30315 0x1d5a4bac3690829 0x25de24c849d0ad2 0x624bcc517042d) (w 0xb3c4a2497b813a 0xe043c14945858e 0x25ee04a897a92fb 0x25fe17d832906ed)) (q (w 0xe4a210c49b0841 0xdb42774981812a 0x1f1c42b49838942 0x13821d3c21d074e) (w 0x12f432c47c78396 0x26161c4829490af 0x8924c3c4d90ad5 0x13324c4c0e301ca))) (q (q (w 0x10a2402c129100a 0xeaa4c5c29b0952 0xad4172498d8562 0x24864908414931f) (w 0x111a4c8c12b0449 0x24844c9c33d0672 0xa2414784289243 0x265e1f88414932b)) (q (w 0xeaa4ccc133045d 0x11a4229499b880a 0x14ac496499d89a2 0x267e27f8556925b) (w 0xb6a415c82b08a9 0xfb4208435386a6 0x268e1f686469343 0x14ea4d2c2a5022d))))) (q (q (q (q (w 0x11f623e89a78af2 0x13aa4d4c09f0459 0xf3c3c049ab8942 0x26be28e81c2935b) (w 0x22b629484d11159 0x1ef24d8c04905b5 0x2ec1d747bd8aea 0x26d61f988c49367)) (q (w 0x26de05d87bb0761 0xa52227c44f09c1 0xd4416d49b980ca 0x26f61d883af1377) (w 0x26fe0198435022d 0x270601982810435 0x45a4d2c2a71349 0x1d7a4e1c2171032))) (q (q (w 0x8b408e89c590a6 0x1d8c3b68257013e 0x128444549c78572 0x272e1f684149393) (w 0x226a4e6c41f0871 0x2542f1489b8396 0x22cc46049cf813a 0x21ea459c1fb0a4e)) (q (w 0x1340a348b99172 0xd0e1a183489183 0x23d21a4c4c30566 0xe041c748f58836) (w 0x274e40c89be93a3 0x51a4eac2a5071d 0x2fc42541c18382 0xe3c018839093af)))) (q (q (q (w 0x8540ff893693b3 0x27761ca89db8436 0x142203ec07d050d 0x277e147828d03e2) (w 0x19324f0c4d90add 0x1f24f1c3a30156 0x111c37a407d8132 0x1c142b484bb09a2)) (q (w 0x23dc37f85090a7e 0x23de147828d0516 0xf2c1e1807d0721 0xa3414589e28797) (w 0x2656250899493c7 0x1ba24f2c53f0a11 0xb2422949e793c6 0x27a629484db0593))) (q (q (w 0x15a24f5c10b0435 0x1b3a4f6c52909a2 0x14bc49549ef93c6 0xa3414583a29257) (w 0x27ce0ae845493e3 0x1c124fac3690c11 0x10441f083f30efe 0x27dc4d086e893ef)) (q (w 0x25624fbc3cf0dda 0x27dc32649f981f2 0xf2c0698081010a 0x21629783b08103) (w 0x1aea1e5c1a70229 0x1ec437446bb854a 0x32203ec07d13c6 0x14bc3c749e380de)))))))) (q (q (q (q (q (q (q (w 0x20403e86ce8f1f 0x206152839280fb 0x27de1d783510761 0xe4a4fdc525075d) (w 0xe424fec391065e 0xb4c3b449439286 0x28061c083aa93ff 0x280e1d5804f075d)) (q (w 0xec2502c5250702 0xa2c1cf4a07809a 0xffc43f4a09851a 0x15a43e3856c9417) (w 0x283615284368f8f 0x5ba507c0890419 0xf0c0694a1180c6 0x277c35c83810f0e))) (q (q (w 0x1c14374800f0a7e 0x1dfc1e480d29427 0x284c05c800f0702 0x1b3c03e89ef0dd2) (w 0x34e1e7841080fb 0x280a168c2d105f1 0x1ba21e4c50b0a2a 0x934315450b93e2)) (q (w 0xe5a4f7c1f1041a 0x284e04d89f1854a 0x2440ff8389010d 0xe140404087816a) (w 0xd341a7856e942b 0xa3c14689e4942f 0x28661b584ec93cb 0x14e250dc3871405)))) (q (q (q (w 0xfb4326446f88de 0xe243c7464d9412 0x28761b884f88713 0xa1a50fc14b0911) (w 0x2012510c0b9016a 0x150c453844701f6 0xa2c4f28509085a 0x1be4338828d05fe)) (q (w 0x7c44ca828f0512 0x15dc47b42ff8d9e 0x108c29e81f107c2 0x1bfc17f86f50a52) (w 0x277c29f8705132a 0x1bb420882ff8d9e 0x104437646f5879e 0x1f4a402c3cf0df3))) (q (q (w 0x14ac1d78a210132 0x20141f089e70702 0x1b3c4ef853f0e0a 0xa1a37ac6f50de2) (w 0x1b943c18a210f2a 0x21c20b860906d2 0xf84376807d0702 0x1f636789e70df2)) (q (w 0x18261e786f50d72 0xef437ac2db0755 0x1be64fe83df061e 0x18aa3cac38111cd) (w 0x1f6376807d07b2 0x1f4e1c086090721 0x1f435c808913dd 0xbfc1cf46cf8d9e))))) (q (q (q (q (w 0xa9437887d30dd2 0x18241cb828d0516 0x1f603e86b90d9e 0x1f437289f505c9) (w 0x1f637682890516 0x2742144c09b0f61 0xe1c1d7428d854a 0x182604c80c885ff)) (q (w 0x1b3e29980bb0fa9 0x146421d83cb086d 0x1b960498a148797 0x142a378c11d0895) (w 0x8b2285c09f0176 0x1bc17e47d384de 0xac01880c8900b 0x11c02489b691cf))) (q (q (w 0x14cc3ea48f78a66 0x193420886e907c2 0x1bb431583d900fa 0x452285c07d0a16) (w 0x1de411241a5834a 0xebc16a89848c57 0x138a326c52f075a 0x7f410941c5838a)) (q (w 0x77c3cc49858216 0x2656298822e8f33 0xb624dbc52908a5 0x277e22a84570a5e) (w 0xc9619283b70605 0x162a49ec52f1279 0x9843d4458b8a62 0x6e409649e584b6)))) (q (q (q (w 0xb924f3c4470896 0x128c1b185530642 0x8c2c4832493df 0x82c2ab820d0aaa) (w 0x1bae375820c864b 0xe1e29583871335 0x266e28780930725 0x20624fac24b0aad)) (q (w 0x23ac0804a15812e 0x16bc2c3859f015a 0x65c2ac4a218b66 0xe8a511c24b0416) (w 0x289605682250086 0x18c03487070bb1 0x28a615883a4944f 0x176444bc097112d))) (q (q (w 0x28ae0fd80b70166 0x21524ccc26d1331 0xec242ac0e701c6 0x26b41ca4a2d8176) (w 0x26b604d82150482 0x22aa04ec09d1191 0x1762464c87b009a 0x2172517c0b70166)) (q (w 0x25c2ec4a3183f6 0x128446a40918122 0x1e041e78786812f 0x904296869b0a1e) (w 0x1f0a519c1fb042a 0x95c13a869b07fe 0x22a43c1867884eb 0x5043448a2f01c6)))))) (q (q (q (q (q (w 0x28ac3428275045e 0x27c32180bb0cfa 0x1f0e51981fb113a 0x28ae2b983e10741) (w 0x28ac34d83ff0741 0x9d43e1851506f2 0x190c04f81fb1136 0x28cc44e80bb0cfa)) (q (w 0x504136822e84eb 0x26c13a41418a62 0x1f0e04d890e84eb 0x9d434780df1026) (w 0x1e463c883a084eb 0x85a44ec965045d 0x2ac321490f8a3a 0x19b2321c2750cda))) (q (q (w 0x19f432182751312 0x19f61c080808c87 0xb924b2c09b13d5 0xf842b74a2f8646) (w 0x273251ac4bb1467 0x15d43d54a37893e 0x14fc1f5855e9473 0x28f61ec84169477)) (q (w 0x204c13e813702cd 0x176403481090436 0x24434780df016a 0x25d43004a3f85aa) (w 0x28fc34083af07c2 0x28fe16686790a5e 0x199448c805f0c01 0x18061668679147e)))) (q (q (q (w 0x27f451fc3bd07bd 0x18041d5809b0512 0x24451346018a5e 0x190c1c08600944f) (w 0x190e1c288ae8c03 0x22be2bb84d11005 0x1c1a4c2c2511309 0x1b42ec8707812a)) (q (w 0x42c23d817100ce 0x1a3c06f89850f32 0xf841b388368bb3 0x215434d85730d02) (w 0x145c31086010d12 0x72404882170a22 0x176433c810b026a 0x17660318a268123))) (q (q (w 0x17640b381c70121 0x37c4c287990216 0x204c4b240918d1e 0x24634780df0122) (w 0x5c40b48047144d 0x1e64048869508ee 0x1a3c06f810b130a 0x246402a80c88123)) (q (w 0x19b44c4809f0136 0x246048866504ea 0x14fc2a087890999 0x12a4346867102ea) (w 0x11241a088f30942 0x24434280e70896 0x37e07186010d12 0x37c28483790385))))) (q (q (q (q (w 0x244342842d0532 0x24607380e101ca 0x384105824d0c41 0x24607280910cd2) (w 0xb0a06fc4d71439 0x22441c40e18b8e 0x3961f5841081c7 0xeca073c0b50711)) (q (w 0x2644a141758702 0xe2619884b684eb 0x174a1d9c28f0839 0xa3c2eb441d851e) (w 0x174e1c089fa8b8f 0x275a2ebc52308d9 0x5432145d98a66 0x188604d88ca8c03))) (q (q (w 0x2702321c52912bd 0x14c422840318062 0x19960c7893288a3 0x116a1a4c3fb0691) (w 0x258a22bc4570a1a 0xc2c321445b870a 0xd261ad83488c87 0x25a2334c0f90375)) (q (w 0x246c3f1466d802e 0x82c0d8823b00ee 0x1f841128153041e 0x8ee048812503e2) (w 0x8ec0a981910415 0x83a11dc12503e2 0x1f40f8823b003a 0x106c0928157043a)))) (q (q (q (w 0x8ee46e849101f2 0x83a338c5c70a11 0x494112467981fa 0x1a1609288a88d03) (w 0x14440e189d310b9 0x1a2604d85370a1e 0x1122346c1250c55 0x1a3e0d981b1101e)) (q (w 0x27f40198435055d 0xa5221ac09b0386 0x147401486f300c6 0xae4223469581d2) (w 0x233234dc41b088f 0x1bce1cf82e506f2 0x4b23c4c73d1275 0x2d42f4403b8076))) (q (q (w 0x1784201412d8172 0x1ebc1c844038b62 0x2940fc82248bc3 0x75c0ea836e8fc7) (w 0x204c13589e083ab 0x26c4e1480f84a6 0x204c09b86f89073 0x9f418a889f02ce)) (q (w 0x2c4ec80c91286 0x7ec2888069000e 0x1e0c04d81090436 0x1ca04ec09d0a3a) (w 0xf6440646f98666 0xa441ef839490ab 0x1db2465c3070626 0xfb439448cd87da))))))) (q (q (q (q (q (q (w 0xfac33148f387e6 0x1562479c8f30ca6 0x1a54465491987b2 0x247a34ac0e90136) (w 0xf642fe49338942 0x257e1f6865c9277 0x59a4b1c8f30821 0x2cc3164135826a)) (q (w 0x12843f9886292cb 0xae4453872a8fe7 0x10c6250843092d3 0x1e0439b880f0e66) (w 0xa0414c8943077a 0x1cac1e780f10482 0x188442e82150726 0x3c0ff83850e0e))) (q (q (w 0x27434187310136 0x1cb4499872a801f 0x1374078810b0e66 0x9f40e7816709b2) (w 0x1a0c398881304ee 0x106c250842e839f 0x4f43e4872d0e66 0xe4c21a87990532)) (q (w 0x14740fe867701e2 0x27ac10a821b0e56 0x12c3418731039e 0x18c06480b9009a) (w 0x274007862d0136 0x4f642d87368097 0x2e438d86550096 0x18c06480b70dae)))) (q (q (q (w 0x274007862d0136 0x5bc5088694801f 0x116a025c10b013a 0x42c0b7804b00de) (w 0xb744bf404b84fa 0x1e6409a818a839f 0x250c465831500c6 0x944076851d03fe)) (q (w 0x26c10d821704a6 0xa544654135813a 0x4dc40181ce885f 0xc54187818b0392) (w 0xe1422d80b51286 0x2741288281085e 0x574081810b01d2 0x57c064804d02c2))) (q (q (w 0x15c20e7c09b026a 0x73c10a89db110a 0x26c0af80c9009a 0x25c392404d826a) (w 0xfb445888d4839f 0x195a0e7c1cf0822 0x73e0e7871d1342 0x1e1c1e780f1001e)) (q (w 0x27f408582af0f92 0x18c06480b9009a 0x7fc28e83930522 0x4d4074809d042a) (w 0x15b447945718136 0x19de28a850f07c2 0xe8434ac3d90c61 0xf3c3c383790cee))))) (q (q (q (q (w 0x23143184707839e 0xde433b83a1101f 0x2e438387c9086a 0x9dc08580f1001e) (w 0x594064809f0502 0x4d402685710096 0x1f240e744358136 0x10bc1e7845b016a)) (q (w 0x59406484350c42 0x42c02685710096 0x3c09a80e901e2 0x211a007c09b013a) (w 0x12e294845d0932 0x1361b683690e29 0x4c00680170c05 0x6e4276409d8c2e))) (q (q (w 0xee41bf4135835e 0x11402483ac82cb 0x15141fa855e839f 0x105418e841086ff) (w 0x10be04886ee8773 0x1221ac0910af5 0x2442bf40058122 0x15ee04885888ae3)) (q (w 0x161a2bfc0910b01 0x2442d945818122 0x162604885b48b0f 0x16122d7c0910b5d) (w 0x2442d545858122 0x5de04881768b57 0x1ea22d9c0911079 0x2440ee45b58122)))) (q (q (q (w 0xa76048829c83bb 0x27922dec0910b79 0x24437546218122 0xc9604883248cef) (w 0x1022048c0911441 0xd642da46eb877a 0x1c1e23c87a08ddf 0x10a62da829b0851)) (q (w 0x169e2c085a7025d 0xe823d0c3bd0815 0x1dc411947a98152 0x1c7407c86a8907b) (w 0x120c0378170908f 0x163621a858c8907 0x168608085810b41 0x1d32458c36709d9))) (q (q (w 0x18b2465c5210a46 0x1cc400b800d0026 0x25fe2bd83029267 0x261611285050891) (w 0x16d2107c0f9041d 0x5a24c4c5410952 0x202a4e0c16f0052 0x2ec118480b81d6)) (q (w 0x275e28e850f13a7 0x27962d685dd07b9 0x82c10680230b41 0x157c19d84e88b43) (w 0x15c405749eb8986 0xfa41f185ce815f 0x23b4295897693f7 0x2641cb48ed801a)))))) (q (q (q (q (q (w 0x14fc3b94977854e 0x284607c815a8ee7 0x126c24b84631419 0x28863be865c943b) (w 0xb62513c24d0c75 0x117c22a4a418092 0x12640b189f29487 0x14422941638936)) (q (w 0x24dc0b189bf08aa 0x144428e81ff0726 0x12640bf821b042a 0x172416141638936) (w 0x2ec11949bf8b9e 0x7c4092822093e7 0x291e21c873c948b 0x2832524c3f30cb9))) (q (q (w 0x56a506c49b092e 0x11d4078871300be 0x125c0e88437087a 0xc54188809d0936) (w 0x21242df4a4b8616 0xae436e894f0bb2 0x56417381250562 0x17c18a83110616)) (q (w 0xa6415282ad0e26 0x27435881d11496 0x176618583150622 0x149450283810de9) (w 0x6140bf81ec8deb 0x16d22ecc73d0bb2 0x4943ff4a05894a 0x15d4290856a9497)))) (q (q (q (w 0x3e442e86c88a43 0x4940e8815301e2 0x15ac288852d0dba 0x127424c82790d62) (w 0x84c3644a4d8bb2 0x4940a980f101f2 0x84e288852d0dba 0x84c2b983990811)) (q (w 0x9fc0e883150622 0x127424c82790d62 0x2272527ca4d0bb2 0xbea44ec8ab03f6) (w 0x56422580550562 0x253c44e86dd024a 0xd5c40d86c9149e 0x61448f84ef01f2))) (q (q (w 0x108c22084870836 0x84c2bb87510942 0xc5418583111266 0x9e42908a4d04fe) (w 0x1ac42ec849d0932 0x26d431d421383a2 0x84e10987570cba 0x1cc2243c2b111d1)) (q (w 0x4943f342138426 0x8bc46082308a43 0x1a26344853a8bb3 0x1cc244ec7831071) (w 0x74425084ef06da 0xc2c18a8311013a 0x230610981eb0ea2 0x1c4c474c47b1419))))) (q (q (q (q (w 0x2ac32e4a0d8eda 0x1c8c36e8a0d149b 0x15bc295852d07c2 0x127424c873d0ad6) (w 0x230413c82130506 0x283650c87129183 0x228c25088e90e79 0x7ac3a888c10eae)) (q (w 0x74450681d10426 0xc2c18a8311013a 0x84c0f58751097a 0x1972109c8c10eae) (w 0x14a42b5473d90b6 0x11c423481ec9147 0x1c4c1b486169183 0x14a439e875691d3))) (q (q (w 0x10da39ec5310dba 0x13ba506c49b092e 0x74449984a111d2 0x1e2402f8a1091d3) (w 0xc2c234845f0e26 0x291a508c3150622 0x56c50cc0f101f2 0x27424b81d100be)) (q (w 0xc5424d81eb0d62 0x1152523c30b0622 0x1cf649587230e7a 0x126424d8a470e26) (w 0x54a523c2130e8e 0x744523811d1432 0x126c0f586b1092e 0x84c50e87469433)))) (q (q (q (w 0x115c0ae8438943b 0x1c4c1b582e50562 0x12645068299143a 0x84c3a3849b092e) (w 0xc2c18a8311013a 0x1c4c1b587ea82bb 0x5744748788892f 0xc2c18a8a190ea2)) (q (w 0x126c39e415d8622 0x2934112473d8932 0x47409d86dd03e2 0x57449587230e7a) (w 0x126424d82130e8e 0x6140bf8a1903da 0x744508809c82bb 0x1d1c18a83110616))) (q (q (w 0x6140bf81ed0426 0x1d5a0f6c6b102ba 0xe941f083ff0ae6 0x1fae05283a08e7b) (w 0x74404e8471092d 0x11943c481eb0ea2 0xc2c18a815d03da 0x57610987470622)) (q (w 0x1c4c04e805f02b1 0xc54188830b03a2 0x265409d86b1023a 0x9e40ae86c903f6) (w 0x5fc46082130e8e 0x2761098747030a 0x27422982b10e79 0x27c05d87230cba))))))))) (q (q (q (q (q (q (q (q (w 0x126424e8531046a 0x84c3a382790936 0x15ca04ec15d0d92 0x216c3ab85290812) (w 0xc541888499093a 0x1c8c04e86dd0732 0x1974109874704f2 0x1e044518756813b)) (q (w 0x58c1e7824104fe 0x574364809b0512 0x27413c8499093a 0x32204ec2130e8e) (w 0x20e20aec0b50126 0x2074110416383f6 0x7b63dd83ae830b 0x84e0ca81990855))) (q (q (w 0x18213cc2b91389 0x2b443c40618b1a 0x49413c427f8582 0x3fc2cf85ae892f) (w 0x1636055876c81ff 0x61239ec0bb0459 0x95c4d44789824a 0x23060288a0690f3)) (q (w 0x247a474c0f10415 0x26a6250892b81f2 0x14da4e2c53f0aa9 0xf6431d4a078a46) (w 0x113446982248c77 0x29243ab48d3824a 0x28461b184ee941b 0x5c250cc3d1081d)))) (q (q (q (w 0xfac4e348d991b2 0x287608e884c938f 0xe7a523c1f30415 0x292615c837b07ea) (w 0xdba2f5c5850bd5 0xb04453436f9216 0x48c2bf4127824e 0xedc2a942c18b5e)) (q (w 0x9142aa490b8a82 0x29462da8a4f8a86 0x13a2529c4c50b5d 0x1fca52ac4ed0326) (w 0x16ac2d14a5781e2 0x154c18e84e88b47 0x14b42b94a598946 0x168e2d1812e94b7))) (q (q (w 0x126424e852d11f9 0xba415c874691fb 0x297e29787d494bb 0x28823bbc7770aad) (w 0x13f42244a2184ae 0x1042530c4bd108a 0xfac31dc7310c76 0x23f2531c7570e62)) (q (w 0xe6418a83110812 0x28a402548fd94c6 0x1a4c0bf811d043e 0x4943a3849b0312) (w 0x2ac31587790446 0x1d1e32e873107da 0x28a653188fd0dba 0x1b24514800f0d61))))) (q (q (q (q (w 0x28a61f183028d93 0x1ac2532c0ad0afd 0x298c47e86dd0e8e 0x10d42c8808e8d63) (w 0x1d1e526862a8b23 0x1c4c025836d14b9 0x1540378a410c2e 0x5fc3a3811d02ce)) (q (w 0x126c18881890d26 0x1ac45318399013a 0x7c4398820b01e2 0x27636488fd0dba) (w 0xc4424c84090add 0x289c04e417f862a 0x28840bf85770ea2 0x23f436e8a630732))) (q (q (w 0x4ac13f409d8d92 0x1cc44af809c82ff 0x6261ab82f6813b 0x1c8c24c849d1209) (w 0x9fe31d83e1013a 0x1cc41c0877f1419 0x18ec1f0809d0e46 0x23b413d827e8933)) (q (w 0x19742df83f30eae 0xf8424c80b9016a 0xc2c04e87230c76 0x27639883150622) (w 0x9fe1a2833b09d9 0x4c2185c34110bd 0x4c60ab815b035e 0x99a0d7c04302ad)))) (q (q (q (w 0x13a43a743118b72 0x6460c884ee862b 0x1efa24cc26f0461 0x116224dca611142) (w 0x3ac0c5449d8286 0x8c4119826904da 0x7449c45b9813a 0x74011815a8b7f)) (q (w 0x125424985088c2f 0xce41a084e88c77 0x1a4e2a388f08cbb 0x3e40f880f30b35) (w 0x134420f89b68b37 0x14b424c46b188be 0xece2e583b28d93 0x16ba36ec2b30572))) (q (q (w 0x291a389c1d703a6 0xf40d74723848a 0xfc01c8156835f 0x69201cc1af0746) (w 0x1262016c43d005a 0x3ac11741a58a2e 0x6942b941af81da 0x3cc1248210834b)) (q (w 0x4942ae86708933 0x290a2aec2250446 0x19c6294841f09a2 0x1cc6296826f0ad9) (w 0x237a3a3c45f086d 0x107c3a34751814a 0x9ae04e826a8e8f 0x182a0c5c09d0315)))))) (q (q (q (q (q (w 0x274401460b813a 0x1f9604e87e48eaf 0x672401c09d1025 0x2743db419d813a) (w 0x1d4e04e87528f6f 0x4a006c09d0019 0x27400b4013813a 0x204e04e896a802f)) (q (w 0x25ca46fc09d12ad 0x27445648ed813a 0x23c604e8944915b 0x19b23ccc09d0f31) (w 0x274457466d813a 0x27604e880a915f 0x2be2858077015d 0x1a7434b86710d15))) (q (q (w 0x13ba405c0eb0d0e 0x23f627484cf03a6 0x19ca47fc54311fd 0x21ec2fc4905801a) (w 0x235442885589273 0x16d412c840290a3 0x15dc39949458c42 0x2146250885092af)) (q (w 0x24124afc1f11449 0x24e2482c0170026 0x3b4005801101d6 0x9bc45f4939802a) (w 0x5c2f148bf8a5a 0x246c4f3496b801a 0x279e280820a92e7 0xaec1d14a0d8aae)))) (q (q (q (w 0x289e25d856e9443 0x25aa510c0ad1441 0x9a40c5496b8026 0x290626084ec84d3) (w 0x1f8c3a881b5025d 0x9a61368268825f 0x13aa521c1970415 0x16942e74a47898a)) (q (w 0xc7618e82e4949b 0x26660fd89991005 0x115252ec01b0b01 0x204441644d589aa) (w 0x24264848a469023 0x1122523c52308dd 0x298e2608a618252 0x23ba502c4a31409))) (q (q (w 0x6e42b04a678976 0xbf41a582dc8ac3 0x11e429c4a6985f2 0x8940da85bc94d7) (w 0x17ae2f584ae94db 0x179a27dc37309f5 0x5a2537c0b3016e 0x14ea538c0e901d6)) (q (w 0x3dc2cd447988f2 0xe8404f849a8b37 0x8bc2c185d88937 0x1ee43cc816e8b07) (w 0x20f204ec06f013a 0x134c16447b98a62 0x20f622f89cc8593 0x82a1afc35f0829))))) (q (q (q (q (w 0x1640ac49cd81e6 0x225e0fd889694e7 0x253253ac3210539 0x11a4164494d8a62) (w 0x7b629981ec8593 0x272030c50b00c1 0xa2c4df409d88e2 0xa3e14786dc8517)) (q (w 0x1a3a36ec48f1409 0xc097468f8252 0x4be249828e8007 0xb9c1b1805d12fd) (w 0x16ac070428f85ca 0x25fe0c685ae81c3 0x26fe286851b0461 0x3bc34e84d11111))) (q (q (w 0xbc1cb488981d6 0x3b40758232940b 0x4c607b813094ef 0x29e620f84630fb1) (w 0x63e0cb818f09dd 0x5a44e081a70235 0xdec2a283ba9383 0x9242c343bb87ea)) (q (w 0x7cc1064a7b8486 0x117428d899494fb 0x1d9c15884bb04ae 0x14c41d083a50f22) (w 0x12ec432839e8f23 0xe92432c5650ece 0x29fe05682250086 0xa42540c09f0f21)))) (q (q (q (w 0xaa418b8013002e 0x170414f42a9855a 0x3e407980909507 0x2a1610e807d03e2) (w 0x2a1e18283090811 0xfd4544c37b0741 0x1646285859087eb 0x13bc27684a714a5)) (q (w 0x129e2e7871306c6 0x1c4e2bf80a90b65 0x294e2c880230415 0xe823f5c37d0fd5) (w 0x2be2c880af06fa 0x2a2e130811f0fc1 0x2a3604980990c59 0x1fac2ae81b50b11))) (q (q (w 0xdf405287e30ea2 0x6540f886690b36 0x23aa0cac1bb0f9a 0x7c40ca855d815a) (w 0x1b9c0718210832b 0x16244a340e381f2 0x182e134860a91d7 0x251e045808d0b01)) (q (w 0x1952547c0ab0ca9 0x251c53d4a918efa 0x29ee0f887d6928f 0x227628785111139) (w 0xa7233cc08d0cf1 0x17ca0fac21103ea 0x97c2d1429d8126 0x28cc13c4a9394fe))))))) (q (q (q (q (q (q (w 0x2a5603787c89467 0x2a5e287851d045d 0xe7a346c0ab0d19 0xa643684a998a06) (w 0x195442d86d69537 0x28d651a8842953b 0x197a54fc291071d 0xc5c14a4aa190b6)) (q (w 0x2a8e12d8586862f 0x105a552c85b0cad 0xffc32a43d787ae 0x2aa64bb8162954f) (w 0x16424d1c9a30821 0x13fc24d4aab8fd6 0x13fc3af449b908a 0x26bc4394845908a))) (q (q (w 0x26160928984935f 0xf5a556c09b0729 0x28c389436586ca 0x7d437343d78b66) (w 0x1e120fac0f90fae 0x1d522d9c4bf057e 0x6f42654713924e 0x13fc3b389278abe)) (q (w 0xe84020828a8ecf 0x107c2454041873e 0x127c078843d087e 0x2234277815b0532) (w 0x10fe16f81d900be 0xae428189730749 0x2a5433d488d8ebe 0xdb4301497381d6)))) (q (q (q (w 0x2c0088697155f 0x26414e4ab1802a 0x294e52987cc853b 0xa94037847b05f9) (w 0x29960528a649567 0xc5624784910629 0xba41728021053d 0x2ade04587cc956b)) (q (w 0x294a55cc51308b9 0x2241074a5383e2 0xf2e04c83ca9577 0x4f636b813d0ca9) (w 0x3255ec3e11061 0x15ba1b8c37106e6 0x2af625d8445157a 0x2afe421821f0899))) (q (q (w 0x1d0a03bc0770b21 0xfac4224ac18d0a 0x23864fe88e0908b 0x62a561c0bb0f1d) (w 0x152c4a684530ff6 0x22b445185130a92 0x152e137857709a2 0x1cee39d80f91221)) (q (w 0x1fee3a783670629 0x1c42488c06b0c11 0x134c45d47fb8ff6 0xb0608f82c089a7) (w 0x15fc2e783d30b21 0x32c11e48bb8a16 0xe5c1e5838e8197 0x1c619380708797))))) (q (q (q (q (w 0x2a6211bc0bb046d 0x512193c9930676 0x51622a845300a2 0x253607680ef0a3d) (w 0x26da516c5331459 0x16824dbc4db05a6 0x114a54cc4a50942 0x2b16291841f08c2)) (q (w 0xe5c1c983bf07bd 0x1ac40288670877f 0x273612589cc8ce3 0x2ba563c51d13f9) (w 0xf4418140af9556 0x10fe1b5843e9593 0x2312565c4610875 0x8044764acd87da))) (q (q (w 0x2b462a086dc959f 0x2b4e1ec89030aae 0x1eb2568c54315a1 0x3bc22c4ad58af2) (w 0x19fc29782cd01d6 0x101c202890495af 0x29c60f58a70920b 0x3d448f819302a5)) (q (w 0x1a5c25e85fa81eb 0x540bd8973013a 0xb7c0c380110016 0x113425d8a32923f) (w 0xc8418e4a338572 0x12842738ab4863b 0x217642e866a89cf 0x2b661cb83cf0ab1)))) (q (q (q (w 0x2ec36789bb0761 0x2b624ddc3810a66 0x263a213c299084e 0x27f4157498f9326) (w 0x4ac4978224855f 0x16bc2cf857f0202 0x1f622cfc6910cea 0x1f6607780e908ea)) (q (w 0x167a411c8230031 0x1fbc51189030116 0x19e412683d90f9a 0x93400c459f83e2) (w 0x540448822925f 0x180a411c0110016 0x2c00a805510ea 0x278c33d49938022))) (q (q (w 0x208c33388430572 0x89412b8125157a 0x216c055877d0bd2 0x7c410e867f0182) (w 0x2af600880150016 0x298c341859f0031 0x8ec33389730d2e 0x19ec33e85e50836)) (q (w 0x167e008800b002a 0x1a5c00c83671479 0x540b381eb0d06 0x3ac07480110016) (w 0xe043da899295b3 0xba41f0898c8f6b 0x180c341836912ea 0x2c00a8ad900aa)))))) (q (q (q (q (q (w 0x264e29583810022 0x15bc2b583c71285 0x291446982570976 0x2c00a89930bc6) (w 0x167c1c081f10022 0x2af40f888230a56 0x1d941f9868291a7 0x234e46989938d3a)) (q (w 0x167e0f888230b3d 0x1f723dac7b515b1 0x4941128a4501ba 0x1a5c41187b50bc6) (w 0x167c0f885770d06 0x4400a800b11a6 0x1b7427447b59326 0x11141bd8ab11047))) (q (q (w 0x1a5c1f688310742 0x96412f85770d06 0x2ac3be85e9044a 0x234c3da867f10b6) (w 0x2c32281f10cea 0x2392222c011002a 0x6140928667123e 0x14da3dac26307e6)) (q (w 0x21f432748d38aea 0x1a740d788e584ae 0x17e4430867f1272 0x247e00580150022) (w 0x49c191892f03e9 0x178c07c89f90856 0x106c00880150016 0x21fc1ff8644824f)))) (q (q (q (w 0xb7c09389730d2e 0x2c2fc88610cfe 0x24e434e8011002a 0x27541c4843c824f) (w 0x49c34387d9054a 0x3a40bd891f0a1e 0x21e4421412781de 0x23921c4c4bd0ee6)) (q (w 0x1f66008800b002a 0x27c3b683ff0c9d 0x49c2f387d9045a 0x24e434e88610cfe) (w 0x2c00a84450bf2 0x19aa222c0eb0022 0x111442e47d9916a 0x1912222c0e901da))) (q (q (w 0x19ec3ec81270f6a 0xafc4188644824f 0x167e222859f0cfe 0x11142cf83f10c89) (w 0x49c2f489390fb2 0x49e0058011002a 0x7ac34b84bf09d9 0x3ac074816703a2)) (q (w 0x178c02f86028b3f 0x5417480550b3e 0xad41ac80110016 0x49e3418445024e) (w 0x866335897b0431 0x191215ac3ed0c89 0x14cc11b444587e6 0x10f211bc0eb01da))))) (q (q (q (q (w 0x211434e459f91de 0x544ca887b0bf6 0x3ac008800b01da 0x21a211bc2370cfe) (w 0x193c137869d07e6 0x2c00a8011046e 0x4400580150bf2 0x193e12688ce846f)) (q (w 0x1ed615887df0879 0x19aa3efc2b50fb9 0xa6c2da8a4f110a 0xeac15882e50532) (w 0x1f7c2fb83810a56 0xd140d984450d3a 0x242c27784e90cca 0x2c00a85e50942))) (q (q (w 0xd9c34886750022 0x862222c7dd07c2 0xf641ea85b5149e 0x3b42aa85530482) (w 0x1a4433a80e90022 0xa644c682e48433 0x3bc074849f087a 0x2c2fb838107c2)) (q (w 0x862348c011002a 0xd9c34885550322 0xe044a6853d0fba 0x4400a800b0bee) (w 0xaa42cf4191888a 0x3bc0748337068a 0x6441f386448433 0xe044a685490432)))) (q (q (q (w 0x5400585f70a56 0xd9c3ee84450022 0x13bc0d984e88323 0x1f741b381910d22) (w 0x5400585f70a56 0x10f20c8c4450022 0xad40c841b38552 0x98441141918fba)) (q (w 0x17ec25e88bd04b6 0x19d4008800b002a 0x1ed422e42198d3a 0xc3c18484e3096e) (w 0x864297894d0a9a 0xfac1f785f70702 0x11140c8869d07ca 0x2c00a817b09ca))) (q (q (w 0x3bc07580e90022 0x8dc1b381870302 0x96c49f40ef8fba 0x6460748a788303) (w 0x86c339824d0c45 0x5404480e90482 0x217210cc0110016 0x6442f28219119e)) (q (w 0x49c345809d0bc6 0x61c07480ed02f6 0x5400580ef0cf6 0x64434542198022) (w 0x19ec3438191824e 0x1a9442e423781de 0x49c345809d0bc6 0x2c076801502f6)))))))) (q (q (q (q (q (q (q (w 0x12840c380e90022 0x3bc33d8219046e 0x3b61318a44813b 0x88a04ec09d0d05) (w 0x852077c1f104c6 0x25ba0bdc1fb1006 0xc1c1868933155e 0x279a0c3c09d0626)) (q (w 0x866417824b01f6 0x8de04e8295153d 0x274183831307bd 0x24242da4237846e) (w 0xf6c1e98247049e 0x114c09d848c848f 0x242c1cf42b588ba 0xf8c207430786f6))) (q (q (w 0xe8a19bc3670613 0x93c2aa444589fe 0xe4a127c5890dba 0x7ec46444538132) (w 0x27ac1238862896f 0x91e250853f1116 0x153605980b70bed 0x70a2cfc7db0fad)) (q (w 0xf6432042af855e 0x188e15985ca8bc7 0x19161b083d5082d 0x2812269c2d309a5) (w 0x2ac33146758066 0x1a1e1268a0c8cf7 0x269a348c32b06ed 0xbc1c947b588fe)))) (q (q (q (w 0x1f6e1c087d78066 0x62a3efc1bb0dc5 0x1b8a2dcc5b90402 0x1b940dd85e912aa) (w 0x2241c080f10f4a 0x1cda017c67d005e 0x1f7c36783e1118a 0x3c404487a50c82)) (q (w 0x15417587188fbf 0x32438c861d06d2 0xe4c019812d0532 0x1cdc01787df0702) (w 0xef41a882a8805f 0x14bc1c0864d0762 0xe043eb812c8fbf 0x208e4ac874c8faf))) (q (q (w 0x22144b082990f1e 0x3c408c82050f4a 0xbc3eb87430702 0x243441141198fb6) (w 0x208a3ebc743077a 0x115a422c74301e2 0xd341aa82fb02be 0x19b4422890d08e2)) (q (w 0xa841c887d711e2 0xe04078869d11c2 0x17a222bc0330532 0x14bc1d882d50126) (w 0x208c22b80330702 0x46414c874301e2 0xbe019812d005e 0x224108824d0c81))))) (q (q (q (q (w 0xe041c980f10f4a 0x95c3bd402f805e 0x115e51484108233 0xb02336c3851301) (w 0x29b411147d7848a 0x190447988c49047 0xbe0178737108b 0x21762e788bb1291)) (q (w 0x2b2a18dc31b053d 0xa9c2294879883e 0xe1404a839088a7 0x232c4158ac4870b) (w 0x12d427d482b883e 0xc1418783de896b 0x23c4163800c89f7 0xf642ca8390858f))) (q (q (w 0x2d433948c9879e 0x1d9436648cb8172 0x1596427856491c3 0xe22162c0590589) (w 0xb021c4c44d023a 0x2b3c142484f83ee 0x21c62bc887091cb 0x5461b3815105d1)) (q (w 0x13ba477c3d90c4d 0xfac3b141d783ae 0xebc1e3851e91e3 0x147a03dc07b00fe) (w 0xe4c1e087df0106 0x14bc1c0807b0722 0x14bc269407b883e 0xaa4258874680ff)))) (q (q (q (w 0x134e4bb88ca8107 0x1dfa004c00900f5 0x286c16d407b920a 0x21543024747870e) (w 0x241629989b28fbf 0x19c6358867105b1 0x1b02484c57713d9 0x247e1e78357082e)) (q (w 0x1da249cc357082d 0xd3e1a7834b0eea 0x1b2a3b4c5c31569 0x106c46c47758f7e) (w 0x1a7c0f586c30d8a 0x192413185650f12 0x1adc14c82f305e2 0x14ac299838f0d9a))) (q (q (w 0xeb41d886c507c2 0x247c14684d30f1e 0x12043ba42f38702 0x1b1403782f305f6) (w 0xbee240880485e7 0x1e3a2b2c91b1321 0x1ac4dc47759196 0x236608e88a6900b)) (q (w 0xbce3c482f30d3d 0x158a03fc45f00fd 0xd041724563924e 0xfbe1f783590abe) (w 0x2122afc52b11bd 0x2f4119408585aa 0xbca48dc5330406 0xf84366864904c6)))))) (q (q (q (q (q (w 0x1b141d883ad0a56 0xb3c35b87750172 0x1af41c0800712aa 0x1dd604c886a85e7) (w 0x21ae46580c510d9 0xf3c302880d0d79 0x2036465886b00d6 0x1dbc36687fd0efd)) (q (w 0x203432483cf0702 0x80c1fb47fd8d6e 0x19cc04987b10ffa 0xbcc037806b0f1e) (w 0x102a1fbc3810d7a 0x212416983bd0d92 0x1ff44dd86cf0406 0x24c1c883f705be))) (q (q (w 0x25d2339c3810ce6 0xfdc0e7860507c2 0xfdc3ba867287ef 0x20ea1fbc6c10702) (w 0xfdc46580c50056 0x3163ef86c08057 0x189a1fbc3e70b69 0x84c07f4673818a)) (q (w 0x20b42ac8a630a86 0xbec36584a111aa 0x1b1420d88e30d3e 0x1b0c17b82b1059a) (w 0x19f415383cf123e 0x1adc33986bd09a6 0x232c05d801b0132 0xbca00dc02b0d8e)))) (q (q (q (w 0x26404981870fba 0xe043bf83e10d82 0xe0403d89fd0036 0x240c31340ff8036) (w 0x155c2a981990b56 0x17c42d8854107a2 0x248436386b9099a 0x229c0dc80ff0632)) (q (w 0x156c03d841b0f0a 0x14ac1d882b10d82 0x181203dc3810036 0x1b1416686bd12ea) (w 0x1b0429583b100f6 0x6c1c0877f07c2 0xaa4069838e80f7 0x14ac4fb807b0d86))) (q (q (w 0x1dfc20283e10d82 0x238403dc01b0702 0xfcc36040d38d6e 0x1ec366864901a6) (w 0xa4c06282f280f7 0x57406480990b2a 0x14cc1d8802b0cd6 0x6e03d83810036)) (q (w 0x1f1a015c7a10721 0x15dc494407b8a92 0x34e1ac8996818b 0x8ba07fc1cb09c5) (w 0x61e29685730a2e 0x156427e85651531 0x7c43e6808b0aae 0xce41934199849a))))) (q (q (q (q (w 0xec417789b08397 0xb419a42ef93ee 0xb641a88970805b 0xbce1c587d085b3) (w 0x127217dc2370be5 0x1a5a18cc53105aa 0x27c2224327813a 0x200c0878808866b)) (q (w 0xaa421b435184d2 0x24c04c830c8717 0x676100819c893b 0xa4417d846905f1) (w 0xdcc17e44d38526 0x118441543738542 0x8540ff823689c7 0x1fba089c21b0226))) (q (q (w 0x199c07c85f3925e 0x202c335888908d6 0x156c09388b50d16 0x1a5c008800b002a) (w 0x9bc135866f013a 0x10541e886ee8c0b 0x28ba1dcc3b90822 0xc7618e888b063e)) (q (w 0x10563b181bd10bd 0xc9a04ec09d1015 0x25cc19346279112 0x1c60cd80708cd7) (w 0x15320cdca71064d 0x1104271454d8176 0xd3e203834e89c7 0x2aa2136c26d06a1)))) (q (q (q (w 0x14b42a543519426 0x19be24888ea8a97 0xf5a157c09b055d 0x14c415a43d79412) (w 0x10fe0a5843e856b 0x1422339c00d05f5 0x1fba1d9c63b0766 0x18ee12589c5032e)) (q (w 0x1b7412783dd1115 0x16b42ee83030a7e 0xa5451685f8849f 0x9a411745dd8526) (w 0x1a7e48b81528d2f 0x1ade05a80b90c59 0x217a185c33f0615 0x272a19dc33d0676))) (q (q (w 0xc6c173433d86da 0x251c0dd46b985d2 0x15dc49146bd8fde 0xabc28e88388d87) (w 0x243a157c5d710de 0xa604d87750052 0x1052362c2810ad9 0x6c35f46c787d6)) (q (w 0x1afe1b684168037 0x1762365c2990861 0x141447145d99136 0x13842be85728d9b) (w 0x1bbe434822c89c3 0x162e0c5857d0b15 0xc0a3c2c2030d91 0xc7c2a941cb8396))))))) (q (q (q (q (q (q (w 0x26823c7c3d5081e 0x275c48247c791de 0x1f1c00d47d184de 0x75a00dc6c10c92) (w 0xce420741d7894a 0xd741f4840e894b 0x7ac23586c286bb 0x5c402381488c93)) (q (w 0x11dc08386c182d2 0xc3c03d47c783ce 0x225c2a6823480f7 0x1a7e08f869e8fbf) (w 0x134420f845f0289 0x200c00d47fd8a52 0xc8619088069017 0x15b2403c4fb0dd5))) (q (q (w 0x8f2406c5290a92 0x7de2a381f704b6 0x8f6172886709d9 0x1b42415c08505f5) (w 0x2e404246d18942 0x7e60fc884e9073 0x21263ad847d0e31 0x213e32f847d0ca1)) (q (w 0x1f82433cad50e29 0x29ec120828504ae 0x1a9c092852103a2 0x1484344801a8a43) (w 0x1c3423f88710e1e 0x1b4c2bc853b08e6 0x213a23fc71510ce 0x197a290c7330ede)))) (q (q (q (w 0x148436f46898ede 0x1ef4424847f08fa 0x85406182348a43 0x1eb40fd827b0502) (w 0x209400d45278a4e 0x2124399863d0a4e 0x11fc23e85210f7a 0x11fe550872488fb)) (q (w 0x148631e89b50cbd 0x18ec3b1878f0c41 0x1a3c0df48498a7e 0x9840db84c90252) (w 0x213e12289008993 0x167a133c26707aa 0x278c3594867879e 0xa7433e873f0b3e))) (q (q (w 0x21a61c083b1059e 0xd40b3819f0df1 0x283411280f1023a 0x167c359419f83e2) (w 0x1cfc1538977033e 0x2d405c867d05f6 0x21a404f80c70186 0x31e295863d07b2)) (q (w 0x18f20cfc9a10cbd 0x67e0cf86f987b2 0x1a243ad80c70e4a 0x2a6c1cb40c78e2a) (w 0x15ca344c3cf0aa2 0x93431e48699572 0x5d417d40c7818e 0x5d605c80b5053a))))) (q (q (q (q (w 0xa76295840505fd 0xa2a063c0c70e65 0xdec3c788c9094a 0x1a3453f84ff06f2) (w 0xfb41d083a50ef2 0x8743a7865f1122 0x6c392800f0d66 0x20ea145c733018e)) (q (w 0x3c00d42ff93b6 0x19f2435c0c7094b 0xa744a1467d8f4e 0x85428e817510db) (w 0x13744ae874882eb 0x15042c4856b0606 0x6b425584a90a7a 0x200c13b85590aae))) (q (q (w 0x240c0ba82410502 0x1bfc3a7832707b2 0x14ac39f863d0e66 0x1d220bac01b0f4e) (w 0x88c092809f127a 0x98c1f9881d0442 0x1acc33e81750eb6 0x1ccc145865f10d6)) (q (w 0x21ca063c715018e 0x2ec299823504ee 0xa2e00d817583f6 0xa2c33ecacd0e49) (w 0x1ccc06386df0c7a 0x140450786ba8517 0x167c2ab80f10e7e 0x18f412683d9141a)))) (q (q (q (w 0xa2c39987150d66 0x19f633e87328517 0x574488895505f5 0x18f433e80bb0702) (w 0x1b7c38a828b00de 0xbda063c65f018e 0xbea023c051008e 0x160a05fc0bf017a)) (q (w 0xcc425c428b91ca 0x19f612689c48b07 0x270a25ac1e90969 0x11a456b46bb83f6) (w 0x18bc4da86508dff 0x1d3e1f088c48e93 0x1d2438c826f018a 0x1d2638580c70c5e))) (q (q (w 0x1c223d3c8250c5d 0x23043e9481d959a 0x14b41c080bb1376 0x1c2c3d38719103a) (w 0x1d5a40ec62f0ca2 0x176453788970912 0x258a244c1fb0462 0xf6424485330a5a)) (q (w 0x2064140827704fa 0x1e740fd800f10e6 0x1c2c317881d0036 0x1226063847d0e92) (w 0x92c4e281970421 0xe1433a8294832f 0x1bc1a843858722 0xf3c1ec85950192)))))) (q (q (q (q (q (w 0x6c0ba88f30822 0x231a2ecc4890ab6 0x19ac03781710212 0x13da084c1eb0902) (w 0x160c1c1837186e2 0x17dc3ef83510f06 0x3941e783508cd7 0x8a444d866a8e93)) (q (w 0x2cc05b81fb0456 0x227433f822f1006 0x9f42fb8277112e 0x1f0c12982810e92) (w 0x2cc05b817503f6 0x122406385d90212 0x244435d41758036 0x26c04042298136))) (q (q (w 0x8a413682350a1e 0xdc2007c00f0d06 0x200c1c185831136 0x1e0c50a828104fa) (w 0x225c4398351113a 0x2dc05981090c5a 0x5d434181fb001e 0x3e00d8489018e)) (q (w 0xa141a388ad0381 0x30e06189428213 0x5d644a8515078e 0x12dc43d81091332) (w 0x9bc4ab89131156 0x7ec34187370a5a 0x244c0ba88aa8383 0x94c13481fb0aee)))) (q (q (q (w 0x3ac401813f0266 0x16c425685aa827f 0x112c1a084cd0be2 0x240c27e85410892) (w 0x1d341ec85590aae 0x4fc3aa87050c82 0x200c13481ad10ee 0x7040fd811d01d6)) (q (w 0x198a09fc2530482 0xf6429987291342 0x21ec34e86410d2e 0x7040fd8253027e) (w 0x4fc0178808827f 0x6bc0844175818e 0x9bc2bb84b710f6 0x3c09f81750a5a))) (q (q (w 0x3e00d81fb018e 0x1eca084c1e30509 0xc9c37d82fb0406 0x1a940448688827f) (w 0x233c0bac0f911aa 0x27641e78412835f 0xc9c05c80b50bba 0x1b4c36f86d706ce)) (q (w 0x17720e0c3810bae 0x78e1c089610126 0x78c47380991075 0xe042eb886f010a) (w 0xfcc3de86e2810b 0xc9c04281c10c96 0xf6446a41c18dae 0x103c1ec862883c7))))) (q (q (q (q (w 0xd9c3de86e307d6 0x1b7c36b81c10daa 0x6ba0e0c5d70da6 0x24944f242298942) (w 0x38e43380e28457 0x1ef43ad89b50c79 0x20aa117c7330cbe 0x2ec0424235817e)) (q (w 0x1142042c1c1064e 0x2fe05f82350406 0x1fd211ac5010aa9 0x504401426d8fb6) (w 0x18ba1b8c1fb102e 0x1c3425080f903c6 0xf1e114822e83c7 0x104e38e83670e05))) (q (q (w 0xf1c20987bd0e85 0x214117886f03c6 0xf6431241e38bae 0x1ef4414840f078f) (w 0x2142eb86a706ce 0x21652381e3045e 0x6c193837102c5 0x704523886f010a)) (q (w 0x25604a8236810b 0x78e12b887d0ca9 0x5ec1b880951166 0x1cdc19381fb0282) (w 0x2fa04ac71b0f7a 0x2541c088c304da 0x18cc12687f2812b 0x6c05fc6ab01f2)))) (q (q (q (w 0x704117872b012a 0x21c4042886f148e 0x2560d484b8810b 0x2a220bdc90f0721) (w 0x299c21c41c187c6 0x1d0c20f846109c6 0x1c641b3802f0da2 0x5ea117c7370bae)) (q (w 0xbc117801b0f4a 0x24620bdc2990eb6 0x11bc35a422f849a 0x14e20bdc52302f6) (w 0x5ee291817b08ce 0x6a136c4a11021 0x9b43a143718062 0x1d6c0bd83cf0532))) (q (q (w 0x6a0bdc86f10e2 0x6bc35a426d835e 0x70a0d7c75b0942 0x6bc00d87a5121e) (w 0x281c523802f0af2 0x5ec01788790e86 0xe001808e82f7 0xbea047c82f14a1)) (q (w 0x20ec44f41af8172 0x26c01480310192 0x14dc05f801b055e 0x119c23087330e56) (w 0x21410e85230a72 0x7e411340bf948e 0x7e610e807d0446 0x1932109c2130851)))))))))) (q (q (q (q (q (q (w 0x20e414841af835e 0x1ec44e889d90126 0xbfc00d42278702 0x1f412587d685ff) (w 0x10a61058413843a 0x6be0d780b50c99 0x197c11383cf1391 0x2fa113c871064e)) (q (w 0x89e11380850ede 0x89c224c76f0cad 0x89e042886f017e 0x89e1138a3902f5) (w 0x1ef40bd885b0ca1 0x11b411380850e12 0x148c46944518a46 0x131429f808e88c3))) (q (q (w 0x1f451d84910986 0xc41cb408f843a 0x23c00d8595055e 0xf641e883d50a6e) (w 0x148c1f5840f079e 0x11840bd8a47010a 0x114425080bf06ce 0xa406080c88063)) (q (w 0xabc04d845b000e 0x9b44378085043a 0x291c25080310d52 0xc622882df044e) (w 0x89c0188aa50e39 0x11840bd808510de 0x21c4230817b08fe 0x1fca018c085044e)))) (q (q (q (w 0x2162508935084e 0x1642047c09b0035 0x3418b409b87b2 0x3060ec815a817f) (w 0x5ee00b80130ce5 0x1862113ca570e55 0xf8c50c404d809a 0x2fe00980be84db)) (q (w 0x892157c2290c69 0x2a0a18bc1f10852 0x290c2aa43e38b5a 0xa9c53444298496) (w 0x12842518ab488a3 0x13ec1de86f488b7 0x280c3e0883a88c3 0xefa233c3810a56))) (q (q (w 0x1dda1dfc9cf13fa 0xe441e0856d04ae 0x280c12687c11286 0x14ac1c083af013e) (w 0x94c4ed446d87b2 0xe441e0856d04d6 0x11b400d89cf1286 0x14ac501866708ce)) (q (w 0xa044ed43918702 0x14ac50189cf077e 0x1ab21dfc3910702 0x6bc41d82ad102a) (w 0x9340cc86af0f82 0x199c35183bf0036 0x14ac1c08a0307b2 0x1d3c1c885770d66))))) (q (q (q (q (w 0x12a42e743918d6a 0x234512857f0b42 0x156427f85410116 0x93451185570f9a) (w 0x143c36243bf83e2 0xf061528081135e 0x119e28a85491285 0xefc2ab83391069)) (q (w 0x2b343234339849a 0x105a1c8c3910d52 0xe44312446d86ce 0x23043e08ac68723) (w 0x14b405d87d30d92 0x101c4b5446f8702 0x1a8423787d1080a 0x1aa41e389a288df))) (q (q (w 0x1aac35a839108de 0x18941ec864712ce 0x2243e743918d56 0xfec130824e878f) (w 0x217c45e818114b2 0x158a0c0c53f06fe 0xd6420685b10be2 0xd6615283ca849f)) (q (w 0x7b41d68051074d 0x2542028c0bb120a 0xf6441041ed87d2 0xc3c2028746874f) (w 0x7fe0ff801a8797 0xc86190836305d5 0x6fa206c0b91279 0x40c00d41b7836e)))) (q (q (q (w 0x6fe10b801a8207 0x6a10ac2150035 0x94c00d421784a2 0x86e10d801a84a3) (w 0x9520fdc1fb0035 0x7f400d4253840a 0x42e085801a83fb 0x452087c10f0035)) (q (w 0x81408d4115840a 0x9563c3801a8237 0x6a237c8ab0035 0x221400d41c38386) (w 0x1226441801a88ff 0x6a256c205116d 0x180400d417d82fa 0x138e3c1801a899b))) (q (q (w 0x6a291ca130035 0x276c00d453993ba 0x21e043801a8b07 0x6a2cac9ad0035) (w 0xa2400d45b192fa 0x175e2f0801a8513 0x6a2ecc7af0035 0x225c00d416382c6)) (q (w 0x1806428801a8bc3 0x6a323c7970035 0x8144e0464d90e6 0x19ae44e801a8ccf) (w 0x6a1a8c3510035 0x2ab400d4673935e 0x19b6336801a8d13 0xb225bc4b70035)))))) (q (q (w 0x44c00d402d840a 0x1a5e4bc801a8227 0x6a014c0290035 0x149c00d469d9462) (w 0xe161c2801a8a4f 0xd6200dc3c10035 0x97c2c34205840a 0x16042cb80b104b2)) (w 0x5800a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5963711797206095015914077228802052),(2,17614015394803177156301048845757890564),(4,8523427206779433664659),(6,119860593524869),(7,100612830724148),(9,119860593524871),(11,119860593524883),(12,80273342496796),(13,631424986348878549911893868596),(20,9195003956),(21,1144036914993152148),(22,4787215711312213236697871265628213),(23,17047003262),(24,2040039),(28,391858250309730311),(29,10846928735012546469897),(32,2150187986168168849249794175631432),(35,936859236566360199),(37,631419243840446821342454792354),(38,1080973869248684113),(40,1035949974515802280),(48,2656412220204165152772),(56,1207024624592855044),(59,126113435359428612),(61,77380661402831324217852123),(62,1491011),(63,1085494519158989007),(64,125908175888532),(65,8892371100950639263949),(66,81371444584508),(67,118207835955252),(71,1220660),(72,1182075622925584638699248678375628351238979588),(74,130307430383805),(75,62129185718308),(77,3579087196611078569988),(78,89618654216292),(87,28412966629535994460815364),(95,981900731069595794),(96,508929300297293832),(97,14631452823),(98,1148550411634589886),(99,16107044936),(101,36874525164759746403885085),(102,4501419935184466468893),(105,53331616145439),(111,77380661380308926490812592),(112,2150187981331801415933833607741446),(113,55529364168745),(114,69825498677335),(115,127008023060627),(118,4685936895723972141087),(119,571987392802840598),(122,463926289976598566),(127,1144046262788145343),(128,10773348923201055662084),(129,95119098552372),(132,1153054008510218415),(133,125905424130100),(135,125905692565556),(137,8449455543861774262324),(138,774711505958502453),(139,1026915284316102788),(140,105007051874326),(141,1026915284114505781),(147,1335399),(150,1144032512986611838),(151,30226798351064124178899015),(152,727939572700690847966047551493),(154,62127776063527),(158,139650191327319),(159,77077876324901582950940804),(160,127005875388591),(162,609138438975003871658447847592),(163,1035923583082487942),(164,1035927981531652230),(168,34155733401264832832151591),(174,14429610120),(177,1026921331629785140),(178,1801492083522560018),(186,486444289187291177),(187,1806001728584532012),(189,131956026753228),(190,1026924081684217908),(191,56630687752199),(192,314470926191651833657562775607),(194,572008833883758630),(195,9408911456361728368806),(196,905332389907071057),(197,102266259734690),(199,62127776047141),(200,15369576611),(202,2576128489248662452534512252690452),(203,69822545502228),(204,279805582112849196206541570077),(205,15570641059),(206,860288146155643045),(207,131948912320599),(210,77078097870495644843958422),(215,8855477608954727776388),(217,8707894651365021565092),(219,33247747683392912806502438),(221,30240126828564),(223,97867541938228),(224,53332421566486),(225,14094467124),(226,1144046262788145329),(229,1010191112391524742975638306882),(231,122060220211335),(234,831924723608170158329017245737),(235,62127776047145),(238,33853833920188962826453008),(241,105011884064855),(246,53332153065545),(250,30528181174660752589791238),(251,571990141984759834),(252,32038821863774984626946052),(253,12282388532),(254,12550823988),(255,12013690932),(258,8560320695475669106741),(263,454892702778335252),(265,147019596829555599771721415410341086969902),(266,103366039601204),(267,12685107252),(268,62129185398829),(269,103365100077108),(275,1026911432333852732),(276,62129185398825),(277,2150185510892663882269600275267612),(278,104465886920854),(279,59380137893917),(282,7248248883),(283,80273342496881),(285,463926290647785513),(286,4990044759106894406187790411268144),(291,4685981959761013784605),(295,1416263396513094116433585431682831959747797058),(296,12684992564),(297,103916332482613),(298,14765670452),(307,787367949727834877763980214302),(308,105015642783906),(309,140200551743650),(310,53332421566544),(314,14631452805),(316,463922444504735782),(319,62128782958640),(323,80273342496835),(324,14765711412),(325,5192905997880423025468356443832482),(326,125908847091913),(327,153825243944818340661019213899207897399302),(328,887298196832829572),(329,896305396087570564),(330,950348591616016516),(331,124804368744580),(334,140202431144086),(335,1459221259950268420),(340,125908712800453),(343,1026882841004548124),(346,5030631864864080937448332884230327),(352,2150098843603716459575852614696964),(353,12027736546106405347334),(354,807167736395659413864101257225),(355,8043748802220925706402),(356,9076883578784056991945),(360,8560329692229227577479),(363,1035945575865450695),(364,631424986976031819071848169606),(365,1035941177416278150),(366,1035945575865442438),(375,74357535124984168784773257),(377,9076816019291618295955),(381,131951194325124),(383,968377283910877236),(385,15053020595190753755202),(387,59379735519302),(388,436899747497435216),(389,8523472967),(390,932334193106534532),(392,14462814841979846115358),(393,986377388634980484),(394,16107003984),(395,262459913014059858620387049476),(396,8560329705974398378119),(397,1459221260285812740),(398,69824156344390),(400,549501282114150408),(402,20272877106370138091793196425368715270),(403,1966243),(404,1044947826982305928),(410,83021383000134),(411,4169401060405856100425),(412,17614177718460142926751691112804843549),(413,8523489359),(414,508960090045538321),(417,38387453479846891496267846),(419,1153054008510218409),(420,572019280922140745),(423,1153061706769506511),(424,990902431222399028),(425,1076486768202145926),(430,508960090381541455),(431,53332622827537),(434,62128917159965),(439,2271892347914856037619194541916176),(440,141300465705012),(441,1085495067304075400),(447,69826371084375),(450,8117310575441093902388),(451,140202431144134),(452,55313042229331244914237510),(453,8707908163813708087502),(456,1376296),(467,436882152760778772),(470,122060220711062),(473,2474706541639984282934696663859250),(476,262472608247942957954071117868),(477,572007736318550042),(479,2150163225251320140870488848400413),(483,81917307691037),(484,138003609215111),(485,9408947489558740263112),(491,14647138180724011819012),(497,262473514794756239832709087236),(503,4686022487208381456452),(506,69825095983126),(507,17614238573113873849913672600012554271),(513,2555846082366163931527589801771038),(518,127008023060615),(521,262461726476630302804435681284),(522,8523595823),(526,218259904036963),(528,15436906723),(530,4501496501875354517541),(531,666588274819039269),(532,67073766473773),(535,2150098844208105591415721020260358),(536,62129185521700),(538,1751936540138848260),(543,74962256284648831390654481),(546,67625804152854),(547,495452590436966473),(548,1026890540740517943),(551,8855513643798457016494),(552,70126184003803228830482565),(553,14094508165),(555,1010191112170172821290177101890),(557,11953999126450435334214),(560,9187514498132385390792),(563,17114816660),(566,62128917282889),(567,140200014692404),(572,140754200338601),(574,16711024712),(575,14430011444),(577,1121506819946389668),(579,896286152419237989),(580,124807187562548),(587,3800452665382795665449),(588,238715522013962260),(589,6752080350259691896919),(590,113810326331526),(594,1384500),(595,65799361937179488204363274760380432425),(598,12685008949),(599,13429734148748914294828),(602,9445818460806594502829),(603,140200014569524),(604,130307430383788),(612,572013781216280623),(613,13503521126143398363182),(614,110512194084916),(615,13503584176538181550126),(617,69822882403525879189782660),(618,74357830281905344559308966),(624,42374132432687432042625728914939805858),(625,115462210887732),(627,97927160843879767234625585),(637,1810639),(645,67),(656,131949919076449),(657,125908846977076),(659,16711606324),(668,8117513251717976735796),(677,9408924972660920082594),(678,100615448461398),(686,391843407506776071),(687,9408924967162288111778),(688,572024227046481959),(689,110621398517234025747955790),(690,463924641380319239),(695,1153061708313116862),(696,1769950938648330244),(701,1842008532686258180),(702,1148555905367113890),(703,1787965337157812228),(704,1823994134176776196),(705,887312490618208308),(706,1751958533056086060),(707,1819512527466643500),(708,1842030525603495980),(709,631419243840500862888850063522),(710,3800452665382795665439),(711,3350797),(712,126112335646474244),(713,3252501),(714,945863685833744436),(716,3350811),(717,21103644531929143198848045331077283846),(718,3219749),(719,454914143926263849),(720,2028404386586195586886435954900998),(721,262474118076930293647676858374),(722,3252519),(723,252559716987521837668862312452),(724,3350823),(725,1769972931565568044),(726,14352044320389790793794),(727,1783483730447679532),(728,118210989957172),(729,508963389520404559),(730,262470492037476332793191841836),(732,9076622338665963864214),(734,38085074311364760144543774),(735,22542538678277),(737,3252549),(739,224307217989731),(740,3252551),(741,14942340130748496445506),(742,1824007332880343058),(743,14610298737421724516418),(744,1787978535861379090),(745,136904097587350),(747,8117513257766230212660),(748,896305396288897076),(749,80273342496875),(750,7932829615108083712054),(752,125906363392052),(753,139646433239133),(754,1026900988382969956),(755,900800198816596040),(756,1143994578694602878),(757,277331515939669825596911108140),(758,2271899778577775274351287710793772),(761,5387052824444715573284),(763,963850593599782998),(764,819735405523927094),(765,1035908187637710950),(768,666594874036551732),(769,80273342496784),(770,17114325164),(772,10067443845),(773,1040432130780577942),(779,26391030702085),(784,2576128490155799620174094440783916),(785,1002763471676183598563062243394),(787,127558852305022),(789,423386197419933718),(790,80273342496864),(797,69822679785517),(801,9408924972109419585698),(802,6510190665),(803,135802303709236),(804,1148550411634475177),(806,12617924660),(807,508962286787174429),(814,62129655373895),(818,6778396717),(819,71637415128334463239766069),(820,454893802491289620),(821,1112514465776336948),(822,13154541620),(823,33854018585804027250196524),(824,77077913371533560258347208),(825,13154877492),(826,14765301893),(827,2150098844208105591415719610859524),(828,454892702778236933),(829,1143983580423577623),(830,69826236555293),(832,463901001544704022),(834,3800484190580187258921),(835,50581091942429),(836,120960373522484),(838,3800452665381587591199),(839,56628540219439),(840,131956228104398),(841,69825297080351),(842,117654254493782),(843,137999716352052),(844,1116972980930379896),(845,495452590638293065),(846,12282265652),(847,247725470450524196),(856,1148550411634647238),(859,118207634505824),(860,11953940559863398596612),(862,262463237633904823839481896966),(863,62128917282833),(864,70126183859674299409703076),(865,9408924972660920287408),(867,69825498636335),(868,140200014921878),(869,108309479464996),(870,463909248217538601),(871,14899929271),(878,34156176199688194714189870),(882,15369576595),(883,454900949786730537),(885,122610379309262),(887,824250001341276254),(888,91816133935174),(889,66496380738436621734060102),(891,1117012568181407864),(892,131948912320605),(893,887309742778802308),(894,391847256133091359),(895,1085494517279514710),(896,572004985123282975),(899,136904567087273),(905,17046528094),(913,3959857188),(920,1153061709118423223),(925,125351506649129),(926,118210252169382),(935,14966071325),(936,47832917008403),(937,9408663734191759048854),(939,77380144857964065150337196),(943,463922444504809545),(944,463924093772251215),(945,8523595838),(946,69825297047583),(947,110621398472192531379150926),(948,14647165198473687015494),(949,463909248217432086),(950,463922444504735766),(951,69825498374175),(952,1071984270166614182),(953,69826572509246),(954,14093983877),(956,51682885394454),(957,34088551882774),(958,391847256133115935),(959,1148539965200285846),(960,8523579452),(962,140200014692499),(964,4685936917165052977193),(965,140754200109225),(966,8707894651363880632489),(967,67076719624269),(968,69822218338743175975985174),(969,7933005284632488460420),(970,140202162643145),(972,102266461036706),(973,136905774579798),(975,122602056810576),(976,139652943814862),(977,136902688039081),(979,900789750972612661),(980,423386199231815687),(981,17181909207),(982,17181909175),(986,16712081577),(987,1148522920622260386),(988,8781695141205171814550),(989,116010759012502),(990,2089209),(991,572019281996005438),(994,118207634505758),(995,72846267165479696074121385),(996,1085478022457639048),(997,67076719288349),(998,32989040254996),(999,30240126771220),(1001,140200014823574),(1002,135254830145686),(1004,1335348),(1006,62128917299273),(1008,34088551882790),(1009,47832447107091),(1010,8855482116403384385732),(1011,454892702644117542),(1012,115461875015701),(1013,51682885427219),(1014,508960089106333764),(1015,32989040255012),(1016,11990861078954968186946),(1017,62129185456164),(1019,77380661380311127124476073),(1020,1080989267109191734),(1021,131954817982561),(1022,77077913371533558110601384),(1023,30240126844950),(1024,62128917299217),(1026,950370033166598281),(1027,14967087318),(1029,103915527094324),(1030,9445881510652762874046),(1031,117654254501974),(1033,8412697197792869286036),(1037,109958746873937),(1039,1044961022799282309),(1040,50581561843732),(1041,311992928684886119410523422742),(1042,69825498357789),(1043,120960373522453),(1046,67077793423452),(1047,67077793030189),(1048,423386198426705951),(1049,436896997308817439),(1051,53332622835741),(1052,127008023134343),(1053,14430011540),(1054,1085497268072390820),(1055,9445818464106941358256),(1056,60480052420678),(1057,495452589698629654),(1058,139652339056737),(1059,8412679160296561352741),(1060,2576128492272010163367046256451637),(1061,135254360244374),(1062,60480052568102),(1063,6174498869),(1065,56630419439654),(1066,53331213131793),(1067,1035897740867788830),(1068,495452588557656105),(1069,69824827285535),(1070,65798935919912940940135833984479313924),(1071,8523726942),(1072,14429905059),(1073,67077793423420),(1074,609136323133165828765366542398),(1076,631423777755140872551546732710),(1078,1148536116573552788),(1082,508946894630821896),(1085,140200014921894),(1086,69824827342879),(1087,69826572509278),(1088,77380661335254237378371750),(1091,77380661420849018577494191),(1093,8523710556),(1094,88859848194340627136561192),(1095,463918595878494230),(1097,495452589698654246),(1100,9445881521099733713007),(1101,1108016912255041711),(1104,100615380787239),(1105,9445881521099197178046),(1106,508966136420106257),(1107,56631627399206),(1108,463926292795432998),(1110,1148550411634221218),(1111,77077913376038260336623788),(1112,508967237542551600),(1116,77380661402830222021550246),(1117,262471398731841019023376564228),(1118,8523726910),(1119,77380661380303427321823394),(1120,1108003719927357575),(1121,16712007895),(1122,6510329885),(1123,70125113953013925757911172),(1124,115455231238196),(1126,3800466176181677580310),(1127,508962287257034793),(1128,131400163344446),(1131,508960089106317320),(1132,91816133959750),(1133,123314603042287727034376258),(1134,495452590638030889),(1135,9408947495606255190178),(1137,463924642386993193),(1139,13221675141),(1140,90713736257586),(1142,132503634845858),(1144,69825498636350),(1145,139652338819167),(1146,62129320009796),(1147,118209782030471),(1148,876604),(1149,69826572492860),(1150,906210194089666827543739220009),(1151,53881573171255),(1153,6174498845),(1155,508963389318750249),(1156,1148555360108077278),(1157,7248535643),(1158,127008492937417),(1160,13490110597),(1162,56629546868774),(1165,118209782268051),(1166,56631627227183),(1170,55531578957860),(1173,486445391383273513),(1174,9408924972110828986569),(1175,657599221734023221),(1176,69827176439887),(1177,119860593524832),(1179,108312969494662),(1180,14026547292),(1181,6510321680),(1184,14832844997),(1185,14631452820),(1186,144295676237479092629783422816950273032236),(1189,77078097884011393944461478),(1191,981902380337037398),(1193,9408947493957323702462),(1194,968389382095954055),(1195,141304357847136),(1196,56631627382820),(1197,463901000940683272),(1198,463926292258414633),(1199,391858251249393671),(1200,1026936177184374916),(1201,139652338819164),(1202,824241753930367072),(1204,8412179221155571900454),(1206,906210194089666827543604756526),(1210,53332622778385),(1211,14765596805),(1215,1783520567308533806),(1217,508962289740021777),(1218,495452587550908438),(1219,77380661420849022000152751),(1220,2495006284217980488453061087707180),(1221,55531914502217),(1223,463924642991120452),(1226,1040435979809603750),(1229,16577495187),(1230,77078097884011393944461510),(1231,6174695484),(1232,53332488675359),(1234,905331838540906661),(1236,508963389520125993),(1237,62129789771824),(1242,69825498177565),(1243,9408884439714182652111),(1245,1035946125218472070),(1246,74357424376962982666748038),(1247,124807321936022),(1250,8523710524),(1251,6752080344761731047497),(1253,53332153073695),(1254,29140413947945),(1257,1108003718585311410),(1258,125908847050953),(1259,118211661512887),(1260,14765670533),(1263,589329584920792348176835461254),(1264,9445881516150320775343),(1268,9408884439714182586569),(1271,549501282114150470),(1272,125908846977172),(1273,1108003718115508390),(1274,67076383744045),(1275,1108003719927685270),(1276,463926291520200745),(1277,119687567288493311217205314),(1278,14094540948),(1279,1148544913002610895),(1280,135254830145734),(1281,1108007568553951367),(1285,572019281995948063),(1286,50581561843748),(1288,508966136688746544),(1291,1153061706366836926),(1294,91816603738213),(1295,9150634525732254580777),(1296,391858252457369607),(1297,50581092057133),(1299,1153061707239112815),(1301,631424986976139899957829845014),(1305,77380661150554418940813350),(1306,633902376145341804362129260566),(1307,1044962122512236653),(1309,69826371133527),(1310,6510215197),(1311,14967087308),(1312,508963388110798895),(1314,463904850171043881),(1316,572013783632502857),(1317,463901001746030614),(1318,10884056434532395089986),(1319,7248240693),(1321,2213857015963588902918),(1322,62129789599789),(1325,9408965508355497377975),(1326,1824030971037630470),(1327,127008492937366),(1328,495452590436704303),(1329,508963389318815791),(1330,14647106643980540108804),(1333,136905708314793),(1337,328789163828887559),(1338,3431418694817707868166),(1339,135252212474006),(1341,454896551404675113),(1342,32989308690452),(1343,423386197420032007),(1344,69822218338756372330168407),(1346,17614035657403322253988199937570127876),(1347,14967029965),(1349,571987392802971689),(1350,10000318560),(1351,52782397054999),(1352,432393397144576053),(1353,1182078346348020445500741730946190732085747743),(1354,132504641413286),(1355,116011228913830),(1356,2292182176090692842454464659079174),(1358,100064081739863),(1361,122106193731488467680346156),(1363,69825431593047),(1365,28412966742125985145077764),(1369,125908041670825),(1370,11953940563712092479558),(1371,270246217769000979),(1373,671091873372586025),(1375,4058747614811174461495),(1376,628942453377734638681794732073),(1377,1040449725517078711),(1380,123314344747336098625716290),(1382,53332152672285),(1384,4538408008819061309486),(1385,279807395686100108130711355421),(1386,16712081591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c62728535087d 0x166a1acc7810e51 0xf641df43c184b6 0xfa419c840e877f) (w 0xf642ab8495077e 0xce6126821d00fa 0x187a06ac3c301a9 0x1d943e683bf849a)) (q (w 0x125612688208787 0x8820c0ca3b0301 0x9ec2b945978d9a 0x188445e427b8ad2) (w 0x152420285688c43 0x14440df45698a56 0x14460928596837f 0x144412b8a2710b1))) (q (q (w 0x48c05382248a23 0x12c423a84368247 0x201c00d42a38546 0x6e04784670a46) (w 0x183c00d88550e11 0x202c38d863104e2 0x15dc084401b8cfe 0xdb451e86308213)) (q (w 0x62c084860f0e4a 0x43c0fe871b04d6 0x19fc00d821b042a 0x2154318401b811e) (w 0x12c638484678e36 0x85428e80810c1e 0xf6438d4597811e 0x18c4120801b06b2)))) (q (q (q (w 0x1ef4393401b8b2e 0x165e412863086b3 0x149c38d83590e52 0x1dbc36a45278e4e) (w 0x1c6c1ac87290a4e 0x1f3c31843598ca6 0x6e40de87e08a4f 0x1a8e0e984ed0d43)) (q (w 0x2ad2293c0890a4d 0xf8440746a58cba 0x1a9e137871b018a 0x120423a88470d0d) (w 0x1c7450e87d28d5b 0x15ac4ea854d0976 0x1bac2a483c512ee 0x1a9c38f826f0812))) (q (q (w 0x15362bb80df0a5a 0x22fc2a484b5129d 0x1ab406f854d0e62 0x119c1ec8709001e) (w 0x1c6c2bb867f04fa 0x153630786310e4a 0x1534145c3470515 0x15dc137852d0d4e)) (q (w 0x1af22a6c67f0e4a 0x8843fe811f108e 0x1ba4390825704e2 0x1a9e36a81f10d52) (w 0x1a9c451853d0f95 0x1aa42bb81f10246 0x512353c4d10daa 0x2540d381790912))))) (q (q (q (q (w 0x190c23484f50eae 0x1a9c00d84670e12 0x19fc456852909a2 0x18c438d86530aee) (w 0x7bc32641458c1e 0x88614282570442 0x19fc110817d11d9 0x26220bec01b0aee)) (q (w 0x202c2ab8559035a 0x240c4ae817d0482 0x6c38e83d901ea 0x494374867f0e42) (w 0x3dc00240f58d52 0x97c05086bd01e6 0x7c452287ff0246 0x51438f812501ea))) (q (q (w 0x1c6c32986e90e42 0x3d636a86a90c62 0x1fdc0a2c49f045d 0x5f625281eb0aee) (w 0x1f843ff80a10009 0x199c215811d01f6 0x12c2110c4f5093e 0x19e42b282210902)) (q (w 0x1ba4390871d0836 0x7ac30786530aee 0x5f438f84a503e2 0x13d2110c71b0c62) (w 0x15dc1108477028a 0x12940f586310e36 0xd1c12087ee828b 0x1f1c360860501e2)))) (q (q (q (w 0x12940f5857708ee 0x886318817d0daa 0x213408e8a950961 0x12ec26c82210e3a) (w 0x3d40be871f028a 0x1b5438d86310c1e 0xd207ac7250a9a 0x446088843d0356)) (q (w 0xb2c24e84fb13e1 0x1b940c8880505ee 0x23c0644145854a 0x51416e804f02fb) (w 0xbdc17e84630702 0x1b940c88805054a 0x13c1c680c88357 0xbf4231838105ba))) (q (q (w 0x64440282a505ee 0x832110c6e5028a 0x9343144235846a 0x49405587fe8597) (w 0x93431b86250c3e 0x8cc11a82cb0a4e 0xe0428e850f0112 0x8844f8802d093e)) (q (w 0xb74023804f0356 0xbdc2318145017e 0x14641528ab305fa 0x64440283810706) (w 0xcac1ef402d8dca 0x13e0168383008f 0x8342178505120d 0x18cc397824d0932)))))) (q (q (q (q (q (w 0x516355872d0e66 0x3dc28289070ced 0x3ce108820d01e6 0x1b720d5c1d31481) (w 0x17f2110c5510612 0x6ac11084ef03b2 0x93412286310ec2 0x3ce1ab837901e6)) (q (w 0x18f211ac24d074d 0x8d431b862501e6 0xdc1ab8145062a 0xa54044847508c6) (w 0x13c4bb89f1040a 0x64401683810a16 0xd2c05f404f8dca 0x11ec3c682f9065a))) (q (q (w 0x20141c18519054a 0x2fe01686e50322 0x3b633080ed0dc1 0x148a027c0bf009d) (w 0xe0c016804f008e 0x1c6c11a8630805b 0x6ac11084ee809f 0x17f41ae836d03b2)) (q (w 0x91431b86250c7a 0x13c0a28821046a 0x2242858037079e 0x13e23182d0806f) (w 0xeb417b83bd008d 0xdc03280b9059e 0x2acc27d8690806f 0x13c04081c3006e)))) (q (q (q (w 0x114c37282fb00ca 0xde152802d13aa 0xa4a027c8250eb9 0x19617e82f500ca) (w 0x22420b84950c65 0x27541ab83cf0102 0x1b94229847500ca 0xb40e180370322)) (q (w 0xa8c499402d854a 0x147a01bc5130a92 0x14344a9406583fe 0x2fe07a87288103) (w 0x15aa079c577130d 0x216c33041458f6e 0x21041cf41ab8eba 0x8161f484bf057e))) (q (q (w 0x1dea01ec03d0af5 0x288a01fc7e1007e 0xfc2d342218a02 0xa9612c877c8547) (w 0xb4613085610fc1 0xcec26383fb0685 0xee406983f685eb 0xb9400e803c81a7)) (q (w 0x7dc048403d85d6 0x1f343f7808d01ae 0x14fc3c0863b05a2 0x2a8a048c24d03e2) (w 0x161a06bc2610c76 0x234427b41f7949e 0xc260ec898284c3 0x6c38e84a50722))))) (q (q (q (q (w 0x1ca407a871b0c1e 0x156c34a89628037 0x6e38d801b01eb 0xa4435b82cf1095) (w 0xb433584cd09c6 0xe0423f87d9094a 0x9842508732862b 0x1cdc131853f1116)) (q (w 0x13ec1de83750ada 0x9dc36b872b07be 0x6fc04a865504fa 0xdc42c180bb0d2e) (w 0x258400388e70066 0xcbc1e78381011e 0x6c18a828908fe 0x85c06a808684c3))) (q (q (w 0xa243ec85830522 0x73a043c08f08fe 0x23c05c80c9147e 0x356144847f065e) (w 0x35404382ad04c1 0xe420e7c01b08fe 0x203403d417182e2 0x15aa03dc52b0abe)) (q (w 0x146c10a42618d2e 0x18c4ad839084fb 0x42c1c8431580aa 0x35401480868217) (w 0x187442a86408053 0x49c345432b8e32 0xa6014801a865f 0x2e404385b10035)))) (q (q (q (w 0x1bfc17d43438036 0xd0c0be434789a6 0x1e0419540298052 0x9dc4a183bd00f6) (w 0x23241b8824104a2 0xe0406a82ff010e 0x1ee3ec828908fe 0x1ea026c81b0099)) (q (w 0x73c00d8029011e 0xa62928a6a8037 0x1ee05a80b90d31 0x15dc3ac86bf0c35) (w 0x852043c3d90356 0x221c14240d58a2e 0x1d020bec26b0316 0x5f4087861b0612))) (q (q (w 0x12941c8873503fa 0x3a432380d50f7a 0x21c31f41ab8436 0x1ef439a86e10356) (w 0x21e326801b03f6 0x12ec26888dd0e95 0xd3437582548357 0xe440d5827b09ee)) (q (w 0x43c0d381030e82 0x1b842bb88ed02fa 0x191c00d83990eb2 0x21c10d80e901aa) (w 0x19340fd81fd0a3a 0x2a1c1a68374810f 0x21a0d5c27b09ee 0x256432c40878f7a))))))) (q (q (q (q (q (q (w 0x1cb20e7c41107da 0x73c10ac6d711ba 0x18d45668656839f 0xa6433942778e56) (w 0x134425d80f1039e 0x43c081839104ee 0x3540fe857702fa 0x191c00d864d03f6)) (q (w 0x187a0e7c21b01d2 0x73c1ec86290dfa 0x23b4142825703de 0x19340fd81fd0aee) (w 0x85400d821b01d2 0xe4413b84bb09a2 0x15dc0be810f0206 0x7ec32380d503fa))) (q (q (w 0x6c10d80e90c9a 0x6ac1788672839f 0x69c0e784f509ee 0xe642bb88ed02fa) (w 0x3a406a86470036 0x6ae32681fd0436 0xe520cfc19f0e65 0x18040e7c3cf0d96)) (q (w 0x67c0e78096842b 0x43e078810f04ee 0x17c38589a50ce5 0x73e078814b0182) (w 0x1f7401688010c19 0x184210ac21504ee 0x43c0788215039e 0x193400d851d0356)))) (q (q (q (w 0x67c25283910436 0x43c302857307c2 0x86c06a86470036 0x73e0d5864d0a3a) (w 0x10dc3f283310d11 0xc540608614842b 0x1afc30340c180aa 0x1afc30a427b8dae)) (q (w 0x27c11281250e5a 0xf3c13d80c100a6 0xb5c10a82a9079a 0x14d41cc802d0916) (w 0x3c400381170722 0x9dc1e7860080a7 0x67c02981130a72 0x137c2b380d1094a))) (q (q (w 0x5f426e81c9039a 0x35413e86470316 0x7bc00d821b01d2 0x7fc0fd81fd0a3a) (w 0x73c0d580870c9a 0x147410d801b021e 0x1932029c1ab0c9a 0x4f400d408783f6)) (q (w 0x147446484108183 0x14c06088f30c9a 0x14e043801b0732 0x13e450b802d06e9) (w 0x9ac26c8757107e 0x21e02982511016 0x34609386270d15 0x85c06888ed010d))))) (q (q (q (q (w 0x952043c55b00a6 0x285c3758409078a 0x10cc0df826081a3 0x2a1c06884f70972) (w 0x202c13584d913c2 0x14c128801b0732 0x14c10b88ed010e 0xcf430f40878fb2)) (q (w 0x34620883d91276 0x1cb408e82b11101 0x2ac346862b074a 0x34606886550dae) (w 0x3561f483fd0ca9 0x1b5c39680ab1309 0xf6435f410f8caa 0x43c1f6861f0bfe))) (q (q (w 0xf842b784bb09ba 0xe44405819f01a2 0x9443ec826b094a 0x21e00d8053010e) (w 0xf642ac835d15a5 0x43e2f1841081a3 0xf6430f885b0c51 0x23cc087801b01ca)) (q (w 0x21c060801b0732 0x18fa043c0530502 0x26d432540c1959a 0xf6c20140e58c52) (w 0x140c2ab839f07a6 0x216422584bf09fa 0x1bca087c1250572 0x1caa089c3fb0676)))) (q (q (q (w 0x76405888a50942 0x27c44d8a2a8163 0xbc29e846f0a5a 0x7ec3c0899f0aae) (w 0xae43b485ce822f 0x18bc3f9820506ce 0xf441a886370c7a 0x45c1e783d907aa)) (q (w 0x9a4120850b11f2 0x6c34e80f104a2 0x1f644058141094a 0x4f604381fb00a6) (w 0x1bcc2e080d50b59 0x5f600d850b156a 0x67e25b896508dd 0x67c39b84bd0711))) (q (q (w 0x1784016870b0572 0x3c412087f30e56 0x504396801b0d3a 0x21c0fd87d91016) (w 0x4f6029813d0e66 0x21ec54b85950e6d 0x14c3ec825104d2 0x23640d5c08703f6)) (q (w 0x1a740b1872b0066 0x50439682b9094a 0x7ec02987d91016 0x21c09e84e5001e) (w 0x4740d540338036 0xb9c0c9829902aa 0xdbc4e2805f0bda 0xf3c1e9811302fa)))))) (q (q (q (q (q (w 0x67c39b8781063a 0xae401984230bc2 0x142c39786330e5a 0x1a7407883910482) (w 0x1f644058141094a 0x139400781fb00a6 0xce00d8087027a 0x271c01784b70709)) (q (w 0x45c1e783d90c6e 0x4f4272800f0066 0x9a434e82410036 0x1f64405814104a2) (w 0x3e04381fb00a6 0x3a019c0630721 0x1a041c8400f811e 0x15d439b405383e2))) (q (q (w 0xa6014865680bf 0xeaa029c67b00a5 0x14940148381090e 0x14d432a83eb06b2) (w 0x1b5a014c87f07c2 0xffc13183590d9e 0x21fc1f0802907e6 0x1b5a014c5350ee6)) (q (w 0xd62043c03100a2 0x21fc1f08087154e 0x1c2a043c0290a6a 0x44e395802d1126) (w 0x45e52282630ca9 0xa41c8800f010e 0x4f6156883a810f 0x5063b788250c3d)))) (q (q (q (w 0x192a0aac00f010e 0x21fc1f083f300a2 0x55404380290062 0xa451d83588053) (w 0xa629a84bd010e 0x1cb400788250c6d 0xa601480518062 0x231430f858d0c51)) (q (w 0x2b543d5835911e6 0x11f43de85350af2 0xa429080510052 0x1b5c53d872a810f) (w 0xe4456a8087001e 0x15e429d84730f6a 0xb2c342863482ab 0xd642398155049a))) (q (q (w 0x1ed43d5853b0722 0x14d4007857915aa 0x146028802908fa 0xa402880870e65) (w 0xe442398ac08053 0x2b543da853b0dc6 0x1d3423e875b0af2 0x1463de80310052)) (q (w 0x272c01487bd0cc5 0x1b8c3d6805f06ce 0x21e02880290f7a 0x1c6424182830f15) (w 0xb4043871882ab 0x14400789a90e86 0x1ef401880290e9a 0x1d34007839100a6))))) (q (q (q (q (w 0x14e3de80310052 0x8e42da85410199 0x17a403181670f32 0xe3c04c83cf0c82) (w 0x47407d899b0726 0x262c531842b0532 0x128447a88a90b66 0x11e428787430836)) (q (w 0x3c197850b0a6e 0x1440298755005e 0x1ef401880290e9a 0x18c466805e80c7) (w 0x198c05580310e9a 0xbc0aa80290f7a 0x18e02987bd0052 0x9b409a8a4d0075))) (q (q (w 0x16cc14d82b905d2 0x1c641b388f51152 0x1c1c3d1805f0e86 0x1d5428586e30f5a) (w 0x1ef401880290e9a 0x18c029814b00a2 0xbbc3ba812c8077 0x13441b40518702)) (q (w 0x174c3c9864107c2 0x15e4197812d1096 0x1440ae87ab00be 0x1ef4014879b1186) (w 0x14d401d83590062 0x27f423083de8053 0xe0404c845313b2 0xc429a803b06b2)))) (q (q (q (w 0x215438c40298052 0x190430e873712aa 0x2154369403b8dc6 0x1b5c028c6290c0e) (w 0x212c3e9879300a7 0x177405c852b1182 0x1bbc029405f865e 0x230442583e10f26)) (q (w 0x2e402f803b1406 0x14e0ae832f0bba 0x1b5a031c8250c51 0xec029853301ca) (w 0x57419785dd00be 0x17e443085dc8077 0x14c41c803a80a7 0xf0c195403b82ba))) (q (q (w 0xe440f5816680bf 0x3364ba85fc810f 0x3c3e6824d0c5e 0x5563e78632825b) (w 0x17a0b1c16d0721 0x187a02fc00f0112 0x1f34195824d07e6 0x554007808900be)) (q (w 0x3243bf800f0112 0xea02fc03b0172 0x2e40648089025a 0x32202fc05f07c2) (w 0x2e4319800f078e 0xe4202fc03b00be 0x1e2408e863d0f92 0x187c13181850f7e)))))))) (q (q (q (q (q (q (q (w 0x2243e786410c6e 0x14ac1d683e1001e 0x440ae87931096 0x20e402f80b90192) (w 0x2aec41d405f8076 0xbe4240839103e2 0xd1c19782910526 0x57402f85e505f6)) (q (w 0x4b61cc800f005a 0x5b61cc80e7068d 0xa9447f810f0b8d 0xe6c147410f849a) (w 0x17043ff835b0636 0x2a1421a84130d46 0x7c42ae80f701f2 0x5f6122837b06fa))) (q (q (w 0x94190862305cd 0x1a7c2c8858700ba 0x294c122817d0376 0x142c27f837d06f6) (w 0x5f60f889cd0aba 0xd8c28485410b95 0xbac21885c70566 0x16fc012812505ce)) (q (w 0xd8c47e418580ba 0x14fc2a0854f0b96 0x20b4485822a8327 0x64c28485c70942) (w 0x1fac1d1888f067e 0x17d40c2857f14ca 0x1c8c2d785870b12 0x15740dd869f0fde)))) (q (q (q (w 0x25b20c2c1f1139a 0x534284853f15a2 0x16243f1841d0bea 0x3dc0f88a850b5e) (w 0xedc097419381f2 0x1f342ab80af0946 0x150c1528a4f11fe 0x2be0f8855d048a)) (q (w 0x47c0e982e102b1 0xae405781930d46 0x5f40f889cd0a16 0x652057c0f901ee) (w 0x127c4e28a4f0412 0x1cb4358883d0e6e 0x87403e82b10572 0x3e439580f10e5e))) (q (q (w 0x15dc288872c825f 0x95c1e08737018a 0x170435c814f0fc2 0xe8c1f080a5086a) (w 0x3dc07c812f073e 0x1574397821d00fa 0xd2c27c419583e2 0x1ac42688671115a)) (q (w 0x18ca0cfc45f0aee 0x87403e869f0d7a 0x6ae0f8855d0e5e 0x1f841e0819f0e6d) (w 0x238c35c872d029e 0xdf421a812f0b82 0x3e40ca872b0a06 0xe642ae81ab01ee))))) (q (q (q (q (w 0x1a0c397821d00fa 0x24ca097c2df03e2 0x65603f845f107e 0x29ec0d5c24d0c65) (w 0x26dc2898908837f 0xcb449981c9880e 0x22b43fb864908d6 0x13442bb85690d06)) (q (w 0x1b5c0df801a839b 0xe420dfc26f0037 0x145c4e9401b8036 0xe64294856b0036) (w 0x73445681950e56 0x1a0c26885770ad2 0xe440ca872b037e 0x13441cc81cd0ad2))) (q (q (w 0x6e34188ad0aee 0x195412b877d001d 0x9bc36b801b0e36 0x67c4f48036832b) (w 0x144c00d868308be 0x134429481950ad6 0x2ac31540378aee 0x13dc04a8284837f)) (q (w 0x1a0c4568305069a 0x15dc2688195018a 0x15240628409006e 0x134429481950ad6) (w 0x1da00dc01b0aee 0x1de01f80378046 0x256197846b0335 0x2541c8892f0dcd)))) (q (q (q (w 0x1f6414c85e505f6 0x1e401e40c58522 0x93c10383030766 0x222c4e283d507a2) (w 0x20f429f83ef093e 0x49c19787d9013a 0x176c11b82fb0846 0x179c49b8299050e)) (q (w 0xa44062862d0322 0x1b1c2e482c4807b 0x16d42e782eb05ca 0x293c1ea83d1049e) (w 0x65c1f7849f1116 0x27441e83910a7e 0x49c19780950fb2 0x176c11b82fb007a))) (q (q (w 0x108c49b8299050e 0x31414881910bce 0x12041c8403d8c5a 0x20e1828082812b) (w 0x42204ec52b0795 0x9c407940c584e2 0x42653b85b881e7 0x5120c8c327035d)) (q (w 0x123c2f541458a5a 0xc601882b4832b 0xbd20cbc48f0bd9 0x3dc542419b857e) (w 0x73625184e6835f 0x38a002c50b0009 0x7941c8417582ea 0x7660f38390839f)))))) (q (q (q (q (q (w 0xe42082c1050721 0x77c1c841038206 0x7960f5839083bf 0xe420f3c4770721) (w 0x11ac1c841eb88ca 0x7ee238839083df 0xe420f0c1e10721 0x1a41c8406f80de)) (q (w 0x19e033839080d3 0xe42099c1330721 0x4ec1c84137826e 0x41e08383908277) (w 0xe42086c10d0721 0x57c1c8406d80da 0x5860b0839082bf 0xe4209cc1390721))) (q (q (w 0x59c1c8416982d2 0x5be0b7839082cf 0x51a0b5c16b0721 0x52c08a41478296) (w 0x52e0a5848c822b 0xee20fec4e5087d 0x273412c80dd04be 0x4940f88a450ffe)) (q (w 0x81e085843a81bb 0x8261e788270375 0x10dc21d81a70229 0x8560f2816e822b) (w 0xbe210bc13b08b1 0x8ae04a821b80de 0x5a211bc1e70875 0x3a4075832f03de)))) (q (q (q (w 0x179c45485f681d7 0x52410e822b0bba 0x179401e82fb02f2 0x110408e80e90526) (w 0x93c08d81c2849f 0x93e0748295007a 0x127c2f482091115 0x3c08d838b0d62)) (q (w 0x3c414b803d05f6 0xc341898293052a 0x17cc2fc420981d2 0x40c12785fb0276) (w 0x822081c0f1020e 0x93a104c10302c2 0x8242fd85f30216 0x15f40a2410b81e2))) (q (q (w 0x113401784bb0aee 0x6412680e9138a 0xe2c10382b9093e 0x17ec4dd824f0bee) (w 0x42c2fc813b0266 0xc4c14b82fb0206 0xbe42f3811d061a 0x3a4149815f02c2)) (q (w 0x14a44ce40e9807a 0x9bc2bb828a8207 0x9042fc852d0217 0x70c11580e30476) (w 0x40c2fd802d0bca 0xa5414b803d05f6 0x9bc14541038526 0xbec120810a82bf))))) (q (q (q (q (w 0x9bc45c410b8a5a 0x4740b0c52d0aee 0x17dc34d88a90976 0x179c22082fb1376) (w 0x109c4c741c38206 0x142447f85410b6a 0x106c4c585db050e 0x1e404d899e840f)) (q (w 0x22407d82068137 0x1f343f780fd0136 0x26e20d81f10aca 0x24bc04d86a114c1) (w 0x40c2f381c30bf2 0x26e007841b0c5a 0x1a841f485bd0649 0x3744e684fd0fc6))) (q (q (w 0x49442c8497148a 0x7c40bf82b911c6 0x155419a822c81bb 0x3a4083849f0c0a) (w 0xbec0f382370716 0x842074c297007a 0x51207eca0d0fd2 0x13c425985550a7a)) (q (w 0x3c421e849f09e6 0xae4074811501fa 0x17942f389bb0bee 0xbec04d81030216) (w 0xa542208297007a 0x26e093830d0626 0x26c2f488250031 0x180c42a80188137)))) (q (q (q (w 0x3a60f280ea8033 0x179c00cc0190c59 0xbec07482930456 0xb243d040e9807a) (w 0xe5c486892d0a5e 0x83c11d80890bf6 0x642f3802d0bca 0x3a414b803d05f6)) (q (w 0x662fb805303e2 0x17e406e83eb092d 0x17ec2ed82870136 0xa5c01e811508be) (w 0x3a417d802d0bce 0x38a00cc62d0032 0x3a400c85e5125e 0x14c410b4019801e))) (q (q (w 0x7d42838038807b 0x246c00c40398416 0x12cc41e405380d2 0x265408282688137) (w 0x14cc4f940dd82c6 0x7640f0818a81d3 0x3f6003845081d7 0x62081c13b10f5)) (q (w 0x3600b8013001a 0xf740ed84a31421 0x16242c285df0b6e 0x1f3404580908027) (w 0x196c32f824d048e 0xf4c36e401790b6 0x223a048c67d0f02 0x197a085c2b910a6))))))) (q (q (q (q (q (q (w 0x45643e88bd10ae 0x2192093c82f0b5d 0x8b411982570a36 0x14c409d8791013e) (w 0x4e02d8012828b 0x5141ff88f30ca9 0x4c20bfc3990ab6 0x16941eb800100ba)) (q (w 0x182c262897e8003 0x129c1bf83f5013e 0xffc34987130002 0x87427283270ab6) (w 0x195c0fe85fe8263 0x4c41df853511f6 0x4c61a4850b02fe 0x139432580170c3d))) (q (q (w 0x151409340178a16 0x61ff8001094e 0x36c1dd83d30c51 0x4c19040db87ea) (w 0x172c2a9867d0f1e 0x16bc1eb80db0dba 0x429f882f0b0e 0x1a4c389887d082a)) (q (w 0x4c400b83ff0e02 0x62ad850b0692 0x142c2e5878f0e15 0x10542c3885f0986) (w 0x14fc41783ff0d26 0xb0c1cf40138e22 0x1724009837b0f52 0x217c20a85af0986)))) (q (q (q (w 0xffc388882f0d26 0x600086510a7e 0x142c31b824d0121 0x1d8c12e82650692) (w 0x432c83ff0e1e 0x45404f88a08003 0x194415c8843089a 0x1104272887f07fe)) (q (w 0x192a009c001097a 0x12f4285865b0302 0x450580130002 0x83401181008003) (w 0x16ac12281f30e46 0x4340b440138b3a 0x2460828166802f 0x17a06dc0690c11))) (q (q (w 0x3bc36b41018066 0x24ca077c09f0176 0x19b43164115870e 0x8a439941278b62) (w 0x24cc20383ac8263 0x5a614e8683058e 0x47428b88991099 0x9bc29687d30d92)) (q (w 0x152406186c882ff 0x1c2a061c5150a2e 0x4e43e94181805a 0xb411341c3816e) (w 0x24c04241d98e66 0x1f34044808483b7 0xbdc2278a5a810b 0x1cc1bb817905fa))))) (q (q (q (q (w 0x30c27d83330dd6 0x644bb82a7006a 0x1b5c13781c3151a 0x1ccc0ec81db010a) (w 0x3c319824d00de 0x5a201ac02d0e56 0x9c40a484b50172 0x15dc00d826f0c0a)) (q (w 0xca4167814880e7 0x101411f893313a6 0x68c256855f04a6 0x5bc0b88073050a) (w 0x1a0c037809501be 0x79400d852b001e 0x23040a440738aee 0x107c086881e81bf))) (q (q (w 0x214395410d83d6 0x18b405d86d7021a 0x934546815d0192 0x11c17b41498e66) (w 0x24cc150838f02d3 0x7663ca8381070e 0x250c166842105e5 0x1e4c2ec802d03fe)) (q (w 0x138c0ec82cf0bae 0x7661c0852b0d06 0x1e5415082ed0229 0xf3c146872a822b) (w 0xb3c022884a83b7 0x14ac0ec8115024e 0x1c47b805e822b 0x3bc32a41278702)))) (q (q (q (w 0x1c1c0810083b3 0x62c10080dc800f 0x58c0e781df0236 0x3760fd813b02de) (w 0x5bc0b181cf0235 0x406016800f01fa 0x231c09c8a8d0191 0x1ccc04a80fd042a)) (q (w 0x2b0c09d87ba8237 0x80407541e18176 0x26f20f9c0e902de 0x12442542078702) (w 0x4ec0294045808a 0x8c40e381468093 0x14e10180bd1236 0x8b4119819d02dd))) (q (q (w 0x8b4099818a817b 0x4ce3a987b70402 0xc0c2d48aa71119 0x1bb415c8a49063a) (w 0x2a7410e819b0e5e 0xffc43f811a833b 0x674385806f0caa 0xe642208683153a)) (q (w 0x6760d580e28237 0x46c385802d0e56 0xffc1eb41ab801e 0xc7452485cf0caa) (w 0x1bb40cd81ab0572 0x7542da41c78e5e 0x55c174815b0242 0x175407b805d0e46)))))) (q (q (q (q (q (w 0x71c376872f0b5a 0x6ac15c8a49063a 0x176007811b0336 0x1cb432a83ff0289) (w 0x78c116411b80ba 0x46c0ce800e82b7 0x1cb4540815a8337 0x19bc016800082b7)) (q (w 0x1de41d289cd0682 0x1a4c20a885f001e 0x1cd402e811b07fe 0x2974316411b8052) (w 0x8c40c682030b0e 0x27c05480a30c16 0x95c0ad81430236 0xffc43e84150d26))) (q (q (w 0x14c439786830dda 0x66c395805d0e5a 0x5ba02eca9d0caa 0x4fa051c13b03de) (w 0x2a637d822d0286 0x2a436b825f0ca9 0x54c078843d055a 0x128439581eb083e)) (q (w 0x6c39984eb093e 0x95c02e87370d06 0x2a60de81b50362 0x44a08dc1810e55) (w 0x4fe3968113909a 0x2a60de81b50152 0x4fe0de81b5027d 0x1c2c276836b0c21)))) (q (q (q (w 0x50e00d8733006a 0x13ac39580f1146d 0x1ccc0a187e702a6 0x6f4054813f0036) (w 0x1cdc1cc81b1036a 0x1f9a054c00f00ba 0x4fe0e989ab0372 0x18420a9ca910dad)) (q (w 0xb438580b18162 0x6c399813f0e56 0x1cd402e8737001e 0x2dc364413f8052) (w 0x5842b581470a2e 0x12ec260873312ae 0x1b5c296826f0226 0x4fc39681210fc2))) (q (q (w 0x3c0d6805d0e6e 0x30c2b5413f8152 0x12ec26080c392ae 0x114c385415b8a5a) (w 0x2cc42180190572 0x4743e98a97013e 0x1cdc0e1815b0226 0x56e396813f00ba)) (q (w 0x1cb400781290fc1 0x1b5c137815a8253 0x2a402e87370252 0x25407e88c68253) (w 0x1a0c03780350192 0x2420adc1c3151a 0x162c00c81cf00d2 0x4ec28d851d0406))))) (q (q (q (q (w 0x54c048c1030386 0x3c054813f0252 0x17439b8683035a 0x9c01281ba8153) (w 0x13a42de8a98804f 0x1ffc26780ab14aa 0x15c42d385f10fc2 0xba415982bb004e)) (q (w 0x18441b5887500ea 0x1bc034870b0c5a 0x1cbc37680550066 0x6c39984410152) (w 0x3c02e873703e2 0x1d62d5831080ab 0x4a62508219149e 0x11540e884bb0285))) (q (q (w 0x14a40f5841f02de 0x4fe02e87370732 0x1c2c43180d50425 0x13fc281837b074a) (w 0x168c4af8043006a 0x4fc39584a10432 0x2a3c3ff8655054a 0x1104054872f0dda)) (q (w 0x1cdc1cc801b0e66 0x10e02a800f00ba 0x10c08e8a8f0ffd 0x5f40c24043801e) (w 0x1f3412281ae80ab 0x15438540d58376 0x94218872b005a 0x1cbc37686bd062e)))) (q (q (q (w 0x960f8855d0152 0x22ec38582b30d71 0x240c01685c10946 0x1cac21a8591149e) (w 0x3e407b81af029e 0x2a439786ed004a 0x963ff81f10aba 0x1cbc07c80af0235)) (q (w 0x1c8c0c280e080ab 0xdf41d1833f00aa 0x1bb4012808b0fd6 0x27342ae80a90e5e) (w 0x9fc0c9402583e2 0x53412287eb06fa 0x940dd87cd01aa 0x10c4e68a8f0ffe))) (q (q (w 0x2a439786ed03e2 0x6c3998441001e 0x29f2012c05d0e6e 0xcfc1d04043848a) (w 0x8a439540558746 0xb62070c70b005a 0x146c025845503f6 0x5e40c184dd0a2e)) (q (w 0x24408181c30276 0x382025c26f0a52 0x9436b804b0162 0x1cd4341801b0e66) (w 0x17439b83990052 0x9e40704025801e 0x15cc2b583e112ae 0x145c08e81130976))))))))) (q (q (q (q (q (q (q (q (w 0x14b413786c90fa6 0x1cb4007805d0e6e 0x140c0874091804a 0x4bc2bd88e30e66) (w 0x3dc0d780370572 0xb43f787cd0e16 0x2944e6872b0b7a 0x29142ae823b0156)) (q (w 0x27c04886d703e2 0x2a402e872f0dda 0x2c6012872d001e 0x1cb4007810b01c1) (w 0x12ec06180b1004a 0x1cdc137852d0226 0x2c452586d700ba 0x30e00780250e5a))) (q (q (w 0x210c1f084bb030d 0x38638582b9074a 0x30c08e8a9708a6 0x24405b80b30c5a) (w 0x2c452586d704de 0x1cb4007805d0e6e 0x27c0704091804a 0xe6413787d302b6)) (q (w 0x94396805d0e6e 0x25408040b18122 0x251205bc06f006a 0x15bc4ab842913de) (w 0xdec25d83e1068a 0x223c55f83a5088a 0x1cbc376822304ae 0x7c4054805d0e6e)))) (q (q (q (w 0x9439682b9001e 0x2dc3858a8f0187 0x1cdc1cc80b10dae 0x474048802500ba) (w 0x7c412688e88163 0x25436b863302e2 0x1bc01a815b03ca 0x17439b83990e16)) (q (w 0xd60488025001e 0x5c407889150415 0x1cb401a82b90162 0x244319824d004a) (w 0x79c4b440b7801e 0x9439680350162 0x2cc3c240e18122 0x1b5c05580c28203))) (q (q (w 0xcc03480190202 0x1cdc32a80e1016e 0x2de01a809100ba 0x1f8c51085bd0b41) (w 0x1cbc37687e10156 0x229c04880a900ba 0x3c27e882f0a0a 0xae42258503111e)) (q (w 0x9439680350162 0x14b413781a48153 0xf8404f80a90dae 0x12ec281875f111e) (w 0x17439b81130896 0x1cb401a82b90162 0x79405b4025804a 0x9604880250e66))))) (q (q (q (q (w 0x10aa01ac0bd02c5 0x77202ec4ab01f6 0xb043f3815700ae 0x92412186bd0116) (w 0x29ec07c820f0d3e 0x21a02bc1f10cf2 0x8945258069023a 0x3c0f8809f0d6e)) (q (w 0x1cc0038206810f 0x27dc4fe893280e7 0x21c2958381053a 0x1f34105808901e2) (w 0x90400d872d03e2 0x6cc3954087801e 0x6a413789bf02fe 0x62c20284070346))) (q (q (w 0x145c10080f30e62 0x21c36b80bb0d92 0x14ac00d872d0d06 0x3dc2df81ba810f) (w 0x29144e68005800a 0x28405381f1024a 0x27c32a80730123 0xe6400d872d0e5e)) (q (w 0x79414240738a56 0x1cc3bd8a4b04ae 0x1ce007801b0e5a 0x21c039815f0dad) (w 0x6e00d86830a56 0x157c0f2810502d5 0x852036c06d012a 0x1ce03380950272)))) (q (q (q (w 0x51a043c09f0ffd 0x145c079856b09a2 0x9bc39e80bb0d92 0xd3c27c40a98a56) (w 0x12b406240b189ae 0x1bc229812c816f 0x21c06d40bd8702 0x5740b38019023a)) (q (w 0x7bc09b84d4810f 0x26e083809a8187 0xce01980690031 0x3160d081a702e1) (w 0x1c6a070c2030065 0xd4c1d540f3804a 0x15b42b785150792 0x4ac3b540fb8a56))) (q (q (w 0x6ea053c2bd014e 0x9c46b801f003a 0x90c55b857e803b 0x8ba00fc5b50b9e) (w 0x12401a41038942 0x107c18c813b0176 0x3ac051410783d6 0x265405982730066)) (q (w 0x7bc09d87710f72 0x72400640eb89a2 0x20fc26885770ad2 0x7942bb84d103de) (w 0x4ec39e804a8217 0xadc174410f84de 0x6da02cc35b00b2 0x47c35081d304be)))))) (q (q (q (q (q (w 0x97c2d7411383e2 0x34a08dc1f904b2 0x1a7c35e40d38c8a 0x244525412b83e2) (w 0x49405080048123 0x7c40918a451496 0x105c2a8865c800b 0x172446d87ef0586)) (q (w 0x16bc2c481af02fa 0x292c41887eb0742 0x44c1528acd0382 0x27342ae80ab07da) (w 0x164406a412583e2 0x182096c1f10aba 0xb8c20b406181ee 0x6e2bb801a825f))) (q (q (w 0xe209bc1f11399 0x275c4aa403981f2 0x4e62bb826f0152 0x3ec1d7809f0231) (w 0xbda07dc3810a56 0x11c3c982fb00ce 0xe042d8838f0cda 0x11e0bd82a1064e)) (q (w 0x24441d8815d0f25 0x19e1c080bb00de 0x11fc144809d1281 0x2c00880188233) (w 0x1c16d400b802a 0x250a008c52b1402 0xc3c1c08007093a 0x1382008c0110016)))) (q (q (q (w 0x2c0e781df0c0a 0x1fe41178628802b 0x17f20a1c02d027f 0xf3c3f786bf049a) (w 0x1bc043897701e2 0x2d416f80c705f6 0x280c3ca80150286 0x4429587d50702)) (q (w 0x66404281da802b 0x1cb436b8633049a 0x4416f80c7002a 0x19200ac6cf00fa) (w 0xb43c985490842 0xeac00a85b1008e 0xe0429580110f2a 0x20340bd40118016))) (q (q (w 0x21c15582570506 0xf3c33a83970ef6 0x2434026813f082e 0xebc04f89ff1072) (w 0x1a4086852b0702 0x5600881910132 0x1a400a81490c65 0x441c088390322)) (q (w 0x95c08e88688023 0xed404f877b0ffe 0xe0429584db05a6 0x3c3678010802b) (w 0x15dc07d80508023 0x2d43c940478022 0x1f541d580df00da 0x237c00d8179008e))))) (q (q (q (q (w 0x2c00883810a56 0x47404089de808f 0x27c11187ff04ae 0xe042958839075e) (w 0x5600a81f1121a 0x11c008c10b0021 0x7fc1798942808f 0x10843c985d90bae)) (q (w 0xb42d88a030756 0x46400583810a56 0x293a008c011008e 0x42023c173032e) (w 0x9d400c40118d9e 0x280c04e83af016a 0x64229852b0702 0x14ac1d78a03016a))) (q (q (w 0x8a436c404d8702 0x54445840518dbe 0x18f2032c2290e1a 0x12ec032873f00ae) (w 0x1443ff80150ff6 0x27c50082b100fa 0x52c2958381075e 0x14d40c88099027a)) (q (w 0x56026890d0022 0x4f400a81310e55 0x13400881910132 0x161c02c8580802b) (w 0x8bc4818ad30116 0x13612683d9046a 0x2c200ac6cf0029 0x204a028c2db143e)))) (q (q (q (w 0x14426889ff0ad2 0x4f42bb88df03d2 0x280c05a80190132 0x14ac29a8a01075e) (w 0x2c00a80110702 0x5622980188023 0x443ea8a03016a 0x4600783810a56)) (q (w 0x1be2028c0990031 0x441f084110fba 0x15c54689fc80af 0x10140068381000e) (w 0x104202bc011080e 0xf844ba83e11276 0x15c00d80598022 0xe0404789fc80af))) (q (q (w 0x1cac0fe861080cb 0x14d400d87330452 0x101c202800d00ca 0x15e008805900ae) (w 0x16604a806f06e5 0x24444bb83a902d1 0x443a7862e80d3 0x1a400c406d80ae)) (q (w 0x1b4150806f02ba 0x101c202800d000e 0x8d431740698022 0x341c089fd0112) (w 0x15c0088407080a 0x233c462863480fb 0x206016801107c2 0xb4040824d055d))))))) (q (q (q (q (q (q (w 0x1f602b80c700fa 0x195c39c80910db1 0x18da040c0e311f2 0x93416586350476) (w 0xb432181390102 0x1a41cc807d00da 0x442038405001a 0x101400680650016)) (q (w 0x212032c011080e 0x1cac36b8069849a 0x14ac01680670c66 0x19439980570e16) (w 0x164385406d8016 0x1014006805700ca 0x360368011080e 0x1cac114801b0e65))) (q (q (w 0x19402b870b005a 0x1943858115001a 0xd5422e400d80ae 0x3a43dd851b076a) (w 0xb4c29780bb0276 0x7cc48d80328023 0x6e00581ef0276 0xe0404988390031)) (q (w 0x1960f5843880b3 0x1b603f80830ded 0xb4c00c81c5002d 0xf418c891b08aa) (w 0x7ac299841f0276 0x9344678740802f 0x1cd41ec863e807b 0x40c3a0407d8052)))) (q (q (q (w 0x91412585ae80ff 0x20e005818a8103 0x182a042c00b118d 0x2c2a540878016) (w 0x2600580088113 0x67a047c00b0515 0x2c02540b18016 0x2d600580ea8097)) (q (w 0x4ca06ec00b01b9 0x2c08740df8016 0x2e005806681c7 0x1ea033c0090031) (w 0xe04103809d04ea 0x164436409d8a56 0x274086805980f6 0x20943ae807f0702))) (q (q (w 0x1d6439a863f000e 0x18fc412873480f7 0x2743cf8a0280ff 0x1cd41c0852b00fa) (w 0x26604c813c80fb 0xf41c0807d00b2 0x1c5c39a83670c7e 0x1d6403d807f0eba)) (q (w 0x1c0ae8014807b 0x1d0200ac06f0702 0x18fc00a864f005a 0x2a01ec03d0eb2) (w 0x1c04e400b8a66 0x17a02cc07f0eba 0x14ac04c809d008a 0x29ec3a040458702))))) (q (q (q (q (w 0x18fc1268059008a 0x11603f875d0dc2 0xf431f810b009d 0x26403340598e6a) (w 0x17e1c0883900da 0x17c3a0824d14f5 0x11402c803d0c7e 0x49c4dd40458dc2)) (q (w 0x13e027873480b3 0x49c02785770151 0x16401e801b0c7e 0x5600a8045808a) (w 0x543a580ed0eb9 0x24440298698809f 0x13c29980bb024e 0x7d2027c015008a))) (q (q (w 0x24ac12684a90246 0x18fc01687410cc2 0x1b840f8804505be 0xf400a804f0272) (w 0x1a6200ac74b008a 0x39c206838108a6 0x560148045002a 0x1fc201ec41f00c9)) (q (w 0x13bc276845b097e 0x22bc06284f4808b 0x13e2bb81e509a2 0x5439380c10cc1) (w 0x8cc0708034802b 0xd629881ef0276 0xca028c09300a1 0x5439a40598166)))) (q (q (q (w 0xb43a140158052 0x1a3c45840298e32 0x28d43b6405f8d42 0x2bc3f740658572) (w 0x29402a83a31046 0x1a8c026812d02fa 0x142c0f88125003a 0xcda026c36703ae)) (q (w 0x19940fb405587a2 0xf8c2e1891d039a 0x842e785cb008a 0x34371402185d2) (w 0x3438f40458daa 0x6c39440678e9a 0x132c1f2862080db 0x14fc32289310ac6))) (q (q (w 0x594180876680f7 0x28ec397407d8ba2 0x34331407f8922 0x22403640938ca6) (w 0x3439b406d83de 0x1e403e40898e36 0x16bc0bb841d0a12 0x139404d80830472)) (q (w 0x1c8c03b822280f3 0x156203bc1f104b6 0xd841ea82e50646 0x16ac2f8807a80fb) (w 0x3e4391850b1516 0x2ad418381ca80f7 0x16242e282b9032a 0xb9409782e88107)))))) (q (q (q (q (q (w 0x142c041836107aa 0xa8c3f040838572 0x276212820a8137 0x2a63a1800d0e39) (w 0x2be384800d0e31 0x306320800d0c61 0x31622b83d51591 0xe2070c22113e9)) (q (w 0xe607c859f124a 0xfb40df8a930ef9 0x30c03c815481d7 0x17c40f8852f083e) (w 0x108c29f82d10026 0x5439780890c76 0xf4c2e680d68027 0x22c3c0809d0136))) (q (q (w 0x1f3c12686790cfa 0xb440f8872f0a16 0x18cc00a80890a7e 0x1ccc396801b0dae) (w 0x6200dc0f30e56 0xc40b382d5020a 0x146c07f8033039e 0x3a439e891b010e)) (q (w 0x4ec05d81e10022 0x36a008c015001a 0x2f432a896101de 0x1b5c1c0800700a2) (w 0x22439684e50022 0x6e00a801b01e6 0x41c36b80130e65 0x6c079872d0a5e)))) (q (q (q (w 0x27dc004840a8027 0xe0400381910032 0x4c272852f021a 0x224396800d03b2) (w 0x2600a801b01e6 0xbc059803302c5 0x7bc09d80b5006a 0x5400086de8027)) (q (w 0x6e01280088003 0x103410d82a702d9 0x960fd806f059a 0xc605d80490191) (w 0xde10580370419 0x128405f80570655 0x127c078803d0152 0xf64126822f141a))) (q (q (w 0x5405784410036 0x2a403480be807b 0x30401e802d004a 0x16940014025802a) (w 0x2b401b40038b26 0x29fc555403d83e2 0x7c4106820b0046 0xfb413389fa8093)) (q (w 0x1dec3ff81b50092 0x8c00185bb007a 0x142c105820d11f2 0xe00d833903e2) (w 0x8e1b4805b05d5 0x15e30f83ed0199 0x187c00d81f101d5 0x92c00d833900b7))))) (q (q (q (q (w 0x11040128003048a 0x6c01283390c72 0xbc0b840258882 0x16a017c1e5009e) (w 0xc12582450c72 0x1902001c01b0672 0x1b0a027c6290096 0x7bc0f286e31272)) (q (w 0x4e220801b0026 0xf64369846d0dbd 0x258a02dc4410036 0xf64009805b0096) (w 0x6c1cc8025009e 0xbc09f40138882 0xb403781fb01ba 0x110400d80250026))) (q (q (w 0x1ca400b80108027 0x4c02280e300da 0x187a008c015004a 0x44009c85b0672) (w 0x18a400bc4410036 0xd402c80a2804b 0x2012c1e5004a 0x441f58025028a)) (q (w 0x209400b84410036 0x6220801b0022 0xb403780dd01c9 0x110400d80110002) (w 0x1dbc30f4001802e 0x1f2c00884410036 0x4429f84410036 0x110407a801a802f)))) (q (q (q (w 0x392000c0010022 0x400380510062 0x5c00884410036 0x18bc19c80568003) (w 0x1af2008c0f30672 0xfc4053801f031e 0x194c1f3805f06ca 0x1c6c3ee8367003a)) (q (w 0x19c05780bf0c62 0x428580110e42 0x1e3c2da4011802a 0x96415f805d09fe) (w 0x20cc12f83a10382 0x106c1f680ab0efa 0xce431a861f0c72 0xb400180f30a16))) (q (q (w 0x40c38d40038022 0xc05480bf0c62 0xe00a8011005a 0x192a008c0510191) (w 0x8200bc629159a 0xd9c10287ed0c8a 0x5c079401b80aa 0x185200fc003002f)) (q (w 0x86387863710aa 0x28cc0b881e70e19 0x4240bf811d0346 0x40401981e50fa6) (w 0x15dc000826f011e 0x2b3432840258a5a 0x9404f80650c5e 0x9bc2bb80b70042)))))))) (q (q (q (q (q (q (w 0x7c079832b0002 0x860008020804b 0x140c25d86f1030d 0x1db4447884307c2) (w 0xcf4306402f8572 0x27c01786510e2a 0x442010c02104de 0x4140b88485055a)) (q (w 0x8406f89bf039e 0x9bc02880330032 0x5429a81c30202 0xae400d40218002) (w 0x843a687190eb6 0x428580250ff6 0x3ca00dc01f01e6 0xb740c4401f959a))) (q (q (w 0x25dc1e784fb082e 0x70c0808019054e 0x2114079806f0002 0xc00d801701e6) (w 0x18c442a860e802f 0x5400b871b015e 0xb7434882f68037 0x6c153897709f6)) (q (w 0x2fc2fb803309ca 0x1ca436a81c30202 0xe0008003002e 0xc079801301c9) (w 0x1c3c41280568027 0x271c3d340178002 0x2140084017802e 0x31c04a807301fa)))) (q (q (q (w 0x1bc46286370936 0x3cc1f5801705be 0x4600980030002 0x4438d85970005) (w 0x3419580bd0007 0x460a080150006 0x142419285d10101 0xfe424884430142)) (q (w 0x1f84111803f0802 0x142c1318765117a 0x14fc0f884c90732 0xe6400486550006) (w 0xe6400880890006 0x1b8a004c0150006 0xc006800901ca 0x2600486d7002a))) (q (q (w 0x26ea005c0030016 0xc000800b000e 0x1404940018012 0xbdc1a687a08007) (w 0xb3448682a712ee 0x26028802a800f 0x166c2a382430195 0x48c111812b0142)) (q (w 0x428581f104c6 0x6407380528017 0x46299800100d6 0x4e03580e70031) (w 0x22439681170dad 0x112200bc001002a 0xe6400b80630476 0x11200dc001005a))))) (q (q (q (q (w 0xe6400d80a90476 0x6e01680150002 0x1d3436d800b0c6d 0xf84389801b0cb2) (w 0x3416780b9075a 0x98c32b400b802a 0x6e0008a450476 0x27e414c80511075)) (q (w 0x4016801b0db2 0x24c04880448037 0x341cc801b0eaa 0x1b6a00dc0150002) (w 0x6c32c874d0ede 0x341cc80170016 0x1c00c400b802a 0x2c073840d0026))) (q (q (w 0xea003c015001a 0xe0409389110022 0x1e00380bb043a 0x2e1cc8141002d) (w 0x2c3aa80030e99 0x40068399026e 0x18c3714003802a 0xc005c015001a)) (q (w 0x297a001c0030dae 0x14429789f70056 0x1ea008c3811072 0x1f1404c86570452) (w 0x1dbc32d86510022 0x1c00a800d0002 0x96406940138882 0x4404f877b04be)))) (q (q (q (w 0x4c3aa87190126 0xc00383990a16 0x54000800d026e 0xf843b28654800f) (w 0x764003800314be 0x541cc8089000e 0x1b5c0058003800e 0x27dc00440038006)) (q (w 0x14cc1c086cf024e 0x54001800d0176 0x16d42e186a48007 0x142c12280810aa2) (w 0x170c14f823c800f 0x1ffc08d811d029a 0xf4400387ef006e 0xd9c00e841707aa))) (q (q (w 0xb420f87090226 0x14a40f881230e3a 0x1c8409b800500ce 0x54000876f0e52) (w 0x8a400040058006 0x262368708800f 0x1c74002802d07b2 0xc3b780bf000e)) (q (w 0x1e03b8042800b 0x7c43bd803f006d 0xc00286528017 0xe941858848800b) (w 0x15fc2df821f0382 0x1c3f585af01aa 0x209447883eb00fe 0x157409b850b1516)))))) (q (w 0x16d2003c00103e2 0x185c3c781dd06be 0x1fac16084ff01aa 0x97c3ff81c10742) (w 0x2ac15283ed024a 0x409b850b0efa 0x1b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,1761333),(2,53332085760053),(3,572010484828921909),(4,7896107245602079473750),(5,279256165937225756),(6,3911146640622727110687),(7,52),(15,117653582897181),(17,436889300592893957),(19,37936842579973),(20,139646433263688),(22,1876169),(28,3726634155643356225577),(30,3210003715043230973975),(32,2150187986168168849249794175631432),(35,277328795266180803131297194037),(36,3468379732014017191964),(38,2555863416549102249350757093908521),(43,53332153016348),(48,178279385437004310549113151494),(56,1207024624592855044),(58,38085074311363110877102110),(62,436891499952128060),(64,1783483730649063470),(65,18611342131452684115057143214449737772),(75,62129185718308),(88,9408924972111030304968),(95,117656200806486),(98,123314344747332800090832962),(99,16107044936),(104,34155733464313029330321437),(106,262469584494457800642984574994),(112,6174449709),(121,1753184),(148,311995045965484584375727538206),(154,62127776063527),(155,30240126902313),(186,59380406329385),(224,53332421566486),(238,33853833920188962826453008),(246,53332153065545),(279,59380137893917),(282,53329870954516),(285,463926290647785513),(352,2150098843603716459575852614696964),(385,15053020595190753755202),(430,508960090381541455),(536,62129185521700),(547,495452590436966473),(599,13429734148748914294828),(645,67),(686,391843407506776071),(701,1842008532686258180),(703,1787965337157812228),(711,3350797),(716,3350811),(719,454914143926263849),(734,38085074311364760144543774),(779,26391030702085),(802,6510190665),(820,454893802491289620),(835,50581091942429),(847,247725470450524196),(849,4169324478868675223593),(863,62128917282833),(925,125351506649129),(935,14966071325),(936,47832917008403),(997,67076719288349),(999,30240126771220),(1008,34088551882790),(1009,47832447107091),(1021,131954817982561),(1023,30240126844950),(1041,311992928684886119410523422742),(1042,69825498357789),(1054,1085497268072390820),(1063,6174498869),(1066,53331213131793),(1070,65798935919912940940135833984479313924),(1127,508962287257034793),(1148,876604),(1155,508963389318750249),(1189,77078097884011393944461478),(1231,6174695484),(1232,53332488675359),(1305,77380661150554418940813350),(1330,14647106643980540108804),(1337,328789163828887559),(1338,3431418694817707868166),(1341,454896551404675113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4632b802d0ca1 0x194432c85291295 0x47421684190cc6 0x16f453287e1004e) (w 0x29ec34f80811046 0x142c00880f90476 0x1c000813703e2 0x4e0638005001a)) (q (w 0x9c30b802303b9 0x208c0528a6501aa 0x7c428582450102 0x11a00ac001026e) (w 0x1d41f4884f07aa 0xf400580490382 0x409b850b002a 0x312005c00d000e))) (q (q (w 0x3dc2bd864503da 0x2c08f869f0fc6 0x40f8855d0a16 0x29ec34f80148017) (w 0x560f8800101f2 0xc7c03e839d081d 0xb042f787ff095e 0x22c046884f0af6)) (q (w 0x1f3c1ec824d045e 0x142c00980150016 0x40f8855d026e 0x2e002800d000e) (w 0x4005804d0021 0x46002800d000e 0x5641b687e300c1 0x74c351811f0d3e)))) (q (q (q (w 0x4e00081f10aba 0x56285824d01a1 0x25c094875114e9 0x4407c86690862) (w 0x34005804d0026 0x1c00081f10aba 0x2c43a2400b800a 0xb438887fb088e)) (q (w 0x124424987550e76 0xc00280070016 0x15fc42e40058002 0x1407940078a16) (w 0x7c31480058006 0x192c00180050daa 0xc3184005800a 0x2c41280be8017))) (q (q (w 0x22006c0030e36 0x34467871d005a 0xc000871b07b2 0x187a004c00b049a) (w 0xe40ba85511342 0x4317802d0c6a 0x15c001800901e6 0x2e004800301e6)) (q (w 0x15dc137874f0ad9 0xe4014853d0a5a 0x31c12688250f96 0x240058001000a) (w 0x33c03880d8801b 0x1042cc858f07da 0x13f42a089070606 0x267c046808b0946))))) (q (q (q (w 0x23e41ae884f0d7e 0x8d411787cb002a 0x142c006824d07b2 0xc079800b0002) (w 0x29cc003400d8012 0xd74251813503a6 0x20a003c367002a 0x9bc30a8a330242)) (q (w 0x184c30e883d0aee 0x3442a8825000a 0x384126859f11f2 0x3c4117849f109e) (w 0xc07983d90d0e 0x1864004800b0002 0xc079800d10aa 0x23404580070016))) (q (w 0xf6411a822f11f2 0xc079800d049a 0x3c00580090002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h44 h52 h58 h59 h62 h64 h76 h79 h80 h92 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1274 121),Z2402,(R Z3898 u72 72)⟩,⟨(R u65 Z443 65),(R u96 (R u80 Z1648 80) 96),Z2692,(R Z3999 u112 112)⟩,⟨Z906,(R u37 Z1879 37),(R u57 Z2925 57),Z4096⟩,⟨(R u85 Z1065 85),(R u121 (R u106 Z2093 106) 121),Z3321,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2537,(R Z3941 u78 78)⟩,⟨Z524,(R u106 Z1749 106),(R u62 Z2764 62),Z4018⟩,⟨Z943,(R u37 Z1910 37),(R u121 Z3026 121),Z4127⟩,⟨(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2594,(R Z3960 u78 78)⟩,⟨(R Z564 u79 79),Z1785,Z2813,(R Z4041 u112 112)⟩,⟨Z980,(R u37 Z1970 37),(R u62 (R u57 Z3111 57) 62),Z4145⟩,⟨(R u85 Z1156 85),(R u101 Z2310 101),Z3632,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1571,Z2675,(R Z3978 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1825,Z2855,Z4062⟩,⟨Z1019,Z2022,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1019⟩,⟨Z1215,Z2382,Z3752,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1305,(R (R Z2430 u79 79) u112 112),(R Z3904 u72 72)⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),Z2697,Z4003⟩,⟨Z923,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4104⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),Z3327,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1384,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3945 u78 78)⟩,⟨Z530,(R u106 Z1755 106),(R u62 Z2770 62),Z4024⟩,⟨Z954,(R u101 Z1932 101),(R u121 Z3036 121),Z4132⟩,⟨(R u85 Z1111 85),Z2214,Z3506,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1517,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3964 u79 79)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1797,Z2824,Z4045⟩,⟨Z988,(R Z1983 u167 167),(R u121 Z3143 121),Z4150⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),Z3645,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1580 96),Z2679,Z3983⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4083⟩,⟨(R Z1037 u92 92),Z2029,Z3258,(R Z1037 u92 92)⟩,⟨(R u96 Z1223 96),Z2387,Z3774,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R (R Z3909 u72 72) u112 112)⟩,⟨(R u76 Z488 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4007⟩,⟨Z928,(R u101 Z1896 101),(R u121 Z2938 121),Z4108⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3412,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1390 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3951 u78 78)⟩,⟨(R Z534 u12 12),Z1765,Z2791,Z4029⟩,⟨Z962,(R u101 Z1939 101),(R u121 Z3040 121),(R Z4136 u112 112)⟩,⟨(R u21 Z1131 21),(R Z2220 u108 108),Z3522,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1527 96),Z2630,(R Z3969 u79 79)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1801,Z2837,Z4052⟩,⟨Z995,(R u101 Z1995 101),(R u62 Z3178 62),Z4155⟩,⟨Z1182,(R u62 Z2332 62),Z3668,Z1182⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1588 96),Z2683,Z3989⟩,⟨Z883,Z1856,Z2886,Z4087⟩,⟨(R Z1041 u92 92),Z2043,Z3262,(R Z1041 u92 92)⟩,⟨(R u57 Z1239 57),Z2391,Z3820,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1339 u122 122),Z2488,(R Z3914 u72 72)⟩,⟨(R u106 (R u76 Z500 76) 106),Z1712,(R u101 (R u85 Z2742 85) 101),Z4012⟩,⟨Z933,Z1905,(R u121 Z2942 121),Z4113⟩,⟨(R u21 Z1085 21),Z2170,Z3449,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1447,(R Z2589 u122 122),(R Z3955 u78 78)⟩,⟨(R u76 Z547 76),Z1773,(R Z2804 u126 126),Z4036⟩,⟨Z970,(R u37 Z1959 37),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4141⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3608,(R u21 Z1142 21)⟩⟩,⟨⟨Z151,Z1565,Z2644,(R Z3974 u79 79)⟩,⟨(R (R Z695 u16 16) u142 142),Z1813,Z2841,Z4057⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2016,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4162⟩,⟨Z1201,(R u62 Z2345 62),Z3703,Z1201⟩⟩,⟨⟨(R u1 Z415 1),(R u96 (R u80 Z1640 80) 96),Z2688,Z3993⟩,⟨Z898,(R Z1868 u108 108),Z2910,Z4091⟩,⟨(R u85 Z1060 85),Z2064,(R u96 Z3308 96),(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),Z2398,Z3866,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),Z2406,(R Z3899 u72 72)⟩,⟨(R u65 Z446 65),(R u96 (R u80 Z1652 80) 96),Z2693,(R Z4000 u112 112)⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4098⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2096 106) 121),Z3322,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2541,(R Z3942 u78 78)⟩,⟨Z525,Z1750,(R u62 Z2767 62),Z4020⟩,⟨Z944,(R u37 Z1911 37),(R u121 Z3027 121),Z4128⟩,⟨(R u85 Z1107 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1506,Z2607,(R Z3961 u79 79)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1788,Z2814,Z4042⟩,⟨Z982,(R u37 Z1971 37),(R u62 (R u57 Z3112 57) 62),Z4147⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3635,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1572,Z2676,(R Z3980 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1831,Z2856,Z4064⟩,⟨Z1028,Z2023,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1028⟩,⟨(R u96 Z1217 96),Z2383,Z3756,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2432 u79 79) u112 112),(R Z3905 u72 72)⟩,⟨Z465,(R u37 (R u1 Z1672 1) 37),Z2698,Z4004⟩,⟨Z924,(R u101 Z1892 101),(R u121 Z2935 121),(R Z4105 u112 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3328,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1387,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3947 u78 78)⟩,⟨Z531,(R u106 Z1756 106),(R u62 Z2771 62),(R Z4025 u112 112)⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z3037 121),(R Z4133 u112 112)⟩,⟨(R u85 Z1112 85),(R Z2217 u108 108),Z3517,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u62 Z1518 62),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3965 u79 79)⟩,⟨Z621,Z1798,Z2829,Z4046⟩,⟨Z989,(R u101 Z1985 101),(R u121 Z3144 121),Z4151⟩,⟨(R u85 Z1170 85),(R u101 Z2320 101),Z3661,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1583 96),Z2680,Z3984⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4084⟩,⟨Z1038,Z2030,Z3259,Z1038⟩,⟨(R u96 Z1226 96),Z2388,Z3810,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1336 u92 92) u122 122),(R (R (R Z2459 u16 16) u64 64) u176 176),(R Z3910 u72 72)⟩,⟨(R u106 (R u76 Z489 76) 106),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z4008⟩,⟨Z929,(R u101 Z1898 101),(R u121 Z2939 121),Z4109⟩,⟨(R u21 Z1080 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3415,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1391 u92 92),Z2580,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u76 Z541 76),Z1770,Z2792,Z4030⟩,⟨Z967,(R u101 Z1940 101),(R u121 Z3041 121),(R Z4137 u112 112)⟩,⟨(R u21 Z1133 21),(R Z2221 u108 108),Z3524,(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u96 Z1537 96),Z2641,(R Z3971 u79 79)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1808,Z2838,Z4053⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4157⟩,⟨Z1189,(R u62 Z2339 62),Z3670,Z1189⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z1592,Z2684,Z3990⟩,⟨Z894,Z1857,Z2896,Z4088⟩,⟨(R u21 Z1046 21),Z2049,Z3263,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),Z2392,Z3823,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),(R Z3915 u72 72)⟩,⟨(R u106 (R u76 Z501 76) 106),Z1724,(R u101 (R u85 Z2745 85) 101),Z4015⟩,⟨Z934,(R u37 Z1906 37),(R u121 Z2943 121),(R Z4124 u112 112)⟩,⟨(R u21 Z1086 21),Z2185,Z3488,(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),(R Z2591 u122 122),(R Z3956 u78 78)⟩,⟨(R u76 Z548 76),Z1774,Z2806,Z4037⟩,⟨Z971,(R u37 Z1960 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4142⟩,⟨(R u21 Z1143 21),(R Z2299 u173 173),Z3609,(R u21 Z1143 21)⟩⟩,⟨⟨Z154,Z1566,Z2645,(R Z3975 u79 79)⟩,⟨Z736,Z1814,Z2849,Z4058⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2017,Z3211,Z4164⟩,⟨(R Z1203 u32 32),(R u62 Z2349 62),Z3704,(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u96 (R u80 Z1642 80) 96),Z2689,Z3994⟩,⟨Z901,(R Z1869 u108 108),Z2911,Z4093⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),Z3317,(R u85 Z1061 85)⟩,⟨(R u121 Z1265 121),Z2399,Z3868,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2420,(R Z3901 u72 72)⟩,⟨(R u65 Z450 65),(R u96 (R Z1654 u92 92) 96),Z2694,Z4001⟩,⟨Z921,(R u101 Z1889 101),(R u57 Z2927 57),Z4101⟩,⟨(R u85 Z1068 85),(R u121 (R u106 Z2100 106) 121),Z3323,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2548,(R Z3943 u78 78)⟩,⟨Z528,(R u106 Z1752 106),(R u62 Z2768 62),Z4021⟩,⟨Z945,(R u37 Z1913 37),(R u121 Z3028 121),Z4129⟩,⟨(R u85 Z1108 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u62 Z1507 62),Z2613,(R Z3962 u79 79)⟩,⟨(R u76 Z593 76),Z1791,Z2815,Z4043⟩,⟨Z983,(R u37 Z1972 37),(R u57 Z3117 57),Z4148⟩,⟨(R u85 Z1159 85),(R u101 Z2313 101),Z3641,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1573,Z2677,Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2859,Z4079⟩,⟨Z1031,Z2025,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1031⟩,⟨(R u96 Z1219 96),Z2385,Z3769,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2437,(R Z3906 u72 72)⟩,⟨Z476,(R u37 (R u1 Z1677 1) 37),Z2699,Z4005⟩,⟨Z925,(R u101 Z1894 101),(R u121 Z2936 121),Z4106⟩,⟨Z1076,(R u106 Z2150 106),Z3351,Z1076⟩⟩,⟨⟨(R u65 Z67 65),(R Z1388 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3948 u78 78)⟩,⟨Z532,(R u106 Z1758 106),(R u62 Z2773 62),Z4026⟩,⟨Z957,(R u101 Z1934 101),(R u121 Z3038 121),(R Z4134 u112 112)⟩,⟨Z1129,(R Z2218 u108 108),Z3519,Z1129⟩⟩,⟨⟨(R u65 Z128 65),(R u62 Z1519 62),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3967 u79 79)⟩,⟨Z622,Z1799,Z2830,Z4049⟩,⟨Z990,(R u101 Z1986 101),(R Z3155 u126 126),Z4153⟩,⟨(R u85 Z1171 85),Z2325,Z3663,(R u85 Z1171 85)⟩⟩,⟨⟨Z183,(R u96 Z1584 96),Z2681,Z3985⟩,⟨(R u85 (R u65 Z873 65) 85),Z1848,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4085 u112 112)⟩,⟨(R Z1039 u92 92),Z2031,Z3260,(R Z1039 u92 92)⟩,⟨(R Z1231 u72 72),Z2389,Z3816,(R Z1231 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1337 u92 92) u122 122),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3911 u72 72)⟩,⟨(R u106 Z495 106),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z4009⟩,⟨Z930,(R u101 Z1901 101),(R u121 Z2940 121),Z4110⟩,⟨(R u21 Z1081 21),(R (R u106 Z2168 106) u122 122),Z3424,(R u21 Z1081 21)⟩⟩,⟨⟨Z87,(R Z1392 u92 92),Z2583,(R Z3953 u78 78)⟩,⟨(R u76 Z542 76),Z1771,Z2795,Z4033⟩,⟨Z968,Z1957,Z3052,(R Z4138 u112 112)⟩,⟨(R u21 Z1140 21),Z2222,Z3525,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R (R Z1551 u78 78) u126 126),Z2642,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1811,Z2839,Z4055⟩,⟨(R (R Z1012 u52 52) u148 148),(R u101 Z1998 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4160⟩,⟨Z1194,(R u62 Z2343 62),Z3689,Z1194⟩⟩,⟨⟨Z406,Z1597,Z2685,Z3991⟩,⟨Z896,(R Z1865 u108 108),Z2907,Z4089⟩,⟨(R u21 Z1049 21),(R (R Z2059 u72 72) u112 112),(R u96 Z3297 96),(R u21 Z1049 21)⟩,⟨(R u57 Z1245 57),Z2394,Z3825,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,Z2511,(R Z3917 u72 72)⟩,⟨(R u106 Z505 106),(R Z1734 u42 42),(R u101 (R u85 Z2746 85) 101),Z4016⟩,⟨Z936,(R u37 Z1907 37),(R u121 Z2944 121),Z4125⟩,⟨(R u85 Z1103 85),Z2188,Z3489,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1470 u157 157),(R Z2592 u122 122),(R Z3957 u78 78)⟩,⟨Z554,Z1775,Z2811,Z4038⟩,⟨Z972,(R u37 Z1961 37),Z3105,Z4143⟩,⟨(R u21 Z1144 21),(R u101 Z2304 101),Z3610,(R u21 Z1144 21)⟩⟩,⟨⟨Z157,Z1569,Z2646,(R Z3976 u79 79)⟩,⟨Z743,Z1817,Z2850,Z4060⟩,⟨Z1016,Z2019,Z3227,Z4166⟩,⟨(R Z1206 u32 32),(R Z2351 u42 42),Z3742,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z437 65),(R u96 (R u80 Z1646 80) 96),Z2690,Z3997⟩,⟨Z903,(R Z1870 u108 108),(R u57 Z2923 57),Z4094⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),Z3318,(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),Z2400,(R (R Z3896 u72 72) u78 78),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1294,Z2425,(R Z3902 u72 72)⟩,⟨Z455,Z1659,Z2695,Z4002⟩,⟨Z922,(R u101 Z1890 101),(R u57 Z2928 57),Z4102⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),Z3325,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2560,(R Z3944 u78 78)⟩,⟨Z529,(R u106 Z1753 106),Z2769,Z4022⟩,⟨Z946,(R u37 Z1915 37),(R u121 Z3029 121),Z4130⟩,⟨(R u85 Z1109 85),Z2211,Z3505,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u62 Z1510 62),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3963 u79 79)⟩,⟨(R u80 (R u76 Z596 76) 80),Z1796,Z2823,Z4044⟩,⟨Z985,(R u37 Z1974 37),(R u57 Z3118 57),Z4149⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3644,(R u85 Z1166 85)⟩⟩,⟨⟨Z177,(R Z1577 u32 32),Z2678,Z3982⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2875,Z4080⟩,⟨(R Z1036 u92 92),Z2028,Z3245,(R Z1036 u92 92)⟩,⟨Z1221,Z2386,Z3773,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3908 u72 72)⟩,⟨(R (R Z481 u12 12) u42 42),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨Z927,(R u101 Z1895 101),(R u121 Z2937 121),Z4107⟩,⟨(R u21 Z1077 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3380,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1389 u92 92),(R (R Z2566 u58 58) u178 178),(R Z3949 u78 78)⟩,⟨(R Z533 u12 12),Z1761,Z2776,Z4027⟩,⟨Z959,(R u101 Z1936 101),(R u121 Z3039 121),(R Z4135 u112 112)⟩,⟨(R u21 Z1130 21),(R Z2219 u108 108),Z3521,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u62 Z1520 62),Z2626,(R Z3968 u79 79)⟩,⟨(R Z644 u5 5),Z1800,Z2832,Z4051⟩,⟨Z992,(R u101 Z1987 101),(R u62 Z3167 62),Z4154⟩,⟨Z1180,Z2329,Z3665,Z1180⟩⟩,⟨⟨(R u76 Z187 76),(R u96 Z1586 96),Z2682,Z3986⟩,⟨(R u85 (R u65 Z875 65) 85),Z1854,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4086 u112 112)⟩,⟨(R Z1040 u92 92),Z2035,Z3261,(R Z1040 u92 92)⟩,⟨Z1235,Z2390,Z3817,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1338 u92 92) u122 122),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3913 u72 72)⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z4010⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4111⟩,⟨(R u21 Z1083 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3427,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,Z1393,(R Z2588 u122 122),(R Z3954 u78 78)⟩,⟨(R u76 Z546 76),Z1772,(R Z2803 u126 126),Z4034⟩,⟨Z969,Z1958,(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z4140 u112 112)⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),Z3545,(R u21 Z1141 21)⟩⟩,⟨⟨Z147,Z1553,Z2643,(R Z3973 u79 79)⟩,⟨Z678,Z1812,Z2840,(R Z4056 u112 112)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4161⟩,⟨Z1195,Z2344,Z3701,Z1195⟩⟩,⟨⟨(R u1 Z408 1),(R u96 (R u80 Z1635 80) 96),Z2686,Z3992⟩,⟨Z897,(R Z1866 u108 108),Z2909,Z4090⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2061 u72 72) u112 112),(R u96 Z3299 96),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1248 57),Z2395,Z3854,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R u121 Z2516 121),(R (R Z3940 u78 78) u79 79)⟩,⟨Z512,(R Z1737 u42 42),Z2753,Z4017⟩,⟨Z941,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),Z4126⟩,⟨(R u85 Z1105 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3491,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1478 85),(R Z2593 u122 122),(R Z3958 u78 78)⟩,⟨Z558,Z1782,Z2812,Z4040⟩,⟨Z979,(R u37 Z1969 37),(R u62 (R u57 Z3106 57) 62),Z4144⟩,⟨(R Z1154 u151 151),(R u101 Z2307 101),Z3613,(R Z1154 u151 151)⟩⟩,⟨⟨Z160,Z1570,Z2674,(R Z3977 u79 79)⟩,⟨Z830,Z1818,Z2852,Z4061⟩,⟨Z1018,Z2020,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1018⟩,⟨(R u96 Z1213 96),(R (R (R Z2379 u78 78) u112 112) u126 126),Z3749,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u96 Z1647 96),Z2691,Z3998⟩,⟨Z904,(R u37 Z1878 37),(R u57 Z2924 57),Z4095⟩,⟨(R u85 Z1064 85),(R Z2086 u42 42),Z3319,(R u85 Z1064 85)⟩,⟨(R u121 Z1271 121),Z2401,(R (R Z3897 u72 72) u79 79),(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
