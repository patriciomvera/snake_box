import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2579618 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10939990040) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 6912794631) (lf 17114718415)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 15101206735) (lf 8523833435)) (node (lf 5838659591) (lf 9002857885867424645268) (lf 139103322218653) (lf 3490073)) (node (lf 10551960982613844508694) (lf 7084401006900703232156) (lf 1099008067021340836) (lf 3424599))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 57727649128485) (lf 7046995977) (lf 129757943038128)) (node (node (lf 7674638256168252850312) (lf 16644571200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 14698569875) (lf 139104127525053)) (node (lf 101715094462601) (lf 106115288604825) (lf 8523620447) (lf 3457321)) (node (lf 53328528777241) (lf 516143) (lf 127008828350631) (lf 3359079))) (node (node (node (lf 10134560903) (lf 12885426211) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034107016) (lf 5436448837) (lf 2023603)) (node (node (lf 1946361877) (lf 17046683715) (lf 1946361877) (lf 1946361877)) (lf 106114751733905) (lf 122610110881991) (lf 1148555360443678942)) (node (lf 1946378259) (lf 16845856923) (lf 1144036915530088654) (lf 3522869)) (node (lf 123708011454617) (lf 1441187619047604256) (lf 2040041) (lf 3391859))) (node (node (node (lf 2751602697) (lf 16912449571) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 7449731143) (lf 16712130775)) (node (node (lf 810733704834072708) (lf 16644882534) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661834789) (lf 1794139) (lf 3449251)) (node (lf 10478020867438799912972) (lf 106115557187765) (lf 123709890896033) (lf 3408201)) (node (lf 10773132750418740527108) (lf 680003) (lf 1941677) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 118211393151111) (lf 140203773452463)) (node (node (lf 112710479093893) (lf 126455917625396) (lf 112710479093893) (lf 112710479093893)) (lf 7449468943) (lf 123709085556881) (lf 16980598971)) (node (lf 1253401) (lf 4228177943) (lf 1135030266232520860) (lf 3490077)) (node (lf 1318945) (lf 1564735) (lf 61029942616103) (lf 3359067))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 89464347790445215167578120) (lf 1477237857751449608) (lf 811091)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 11215841098488869093392) (lf 186922480205844) (lf 1139548160517701820)) (node (lf 119307817394325) (lf 864792845361676440) (lf 6376054863) (lf 3195179)) (node (lf 35736342700049) (lf 140200686117039) (lf 8781695141208057757862) (lf 3506535))) (node (node (node (lf 11208417415) (lf 1597603) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 14027432133) (lf 1859795)) (node (node (lf 1946329093) (lf 14362173526) (lf 1946329093) (lf 1946329093)) (lf 7084346957107568115856) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (lf 102814874558611) (lf 68723839311931) (lf 1585320401457250336) (lf 3473719)) (node (lf 303139) (lf 106115691389105) (lf 893035) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 16040730831) (lf 136905641107641)) (node (node (lf 47830433718291) (lf 2031851) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 14832853203) (lf 3383707)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1013431976714698912) (lf 3244363)) (node (lf 12148088997) (lf 1728707) (lf 16980484301) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 1035941177349128326) (lf 16040960177)) (node (node (lf 95667176464518) (lf 139650057355316) (lf 95667176464518) (lf 95667176464518)) (lf 12819226791) (lf 1728595) (lf 9372081034554964132026)) (node (lf 10330320810210796666888) (lf 170428463366166) (lf 53332690034775) (lf 3522847)) (node (lf 6509830173) (lf 4362592303) (lf 13208364209916567371846) (lf 3375457))) (node (node (node (lf 13221798021) (lf 10469859356) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 1679555) (lf 2023669)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 52232641372183) (lf 69827243532351)) (node (lf 119309428007049) (lf 4094124059) (lf 140202833862875) (lf 3178801)) (node (lf 88521223381137) (lf 139650796044462) (lf 1908841) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 15033720928) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 14832738501) (lf 16980582645)) (node (node (lf 86321931657363) (lf 139652339056726) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 9076798001593970114710) (lf 3195139)) (node (lf 119857237680274) (lf 35738221977629) (lf 123710025212121) (lf 3375425)) (node (lf 1351843) (lf 869299194305118384) (lf 1941739) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 117659019165736) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992653) (lf 13893165199) (lf 1121531563521802424)) (node (node (lf 1677910023) (lf 17047576702) (lf 1677910023) (lf 1677910023)) (lf 99517816152213) (lf 14698569883) (lf 3391763)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 13060772241828601151522) (lf 3375445)) (node (lf 11611185285) (lf 565253) (lf 1957999) (lf 105562780467216)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 7047094343) (lf 130857723297968)) (node (node (lf 79724190736521) (lf 123158187999296) (lf 79724190736521) (lf 79724190736521)) (lf 16040583343) (lf 6107619411) (lf 208915598884924)) (node (lf 1261025489527685128) (lf 136902151184565) (lf 69825498701911) (lf 3309863)) (node (lf 4362346513) (lf 69823350956079) (lf 13208364209366475784230) (lf 3514795))) (node (node (node (lf 4764803079) (lf 11274616867) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123428) (lf 1794255) (lf 2007219)) (node (node (lf 1677893651) (lf 2031683) (lf 1677893651) (lf 1677893651)) (lf 11879686313) (lf 1540282755446259734) (lf 1720444884831944766)) (node (lf 7969822186296669536392) (lf 16845873339) (lf 140202699612375) (lf 3391797)) (node (lf 123705863938193) (lf 35738221944865) (lf 15638257833) (lf 3309935))) (node (node (node (lf 1677795333) (lf 1335403) (lf 1677795333) (lf 1677795333)) (lf 3288702989) (lf 15906480269) (lf 16980549813)) (node (node (lf 99516339658901) (lf 16644833376) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 136904298930329) (lf 3293443)) (node (lf 1286173) (lf 33538661785629) (lf 123710025179297) (lf 3506497)) (node (lf 1351717) (lf 869298094524989600) (lf 1941613) (lf 3539325))) (node (node (node (lf 15944059559941) (lf 16644374568) (lf 15944059559941) (lf 15944059559941)) (lf 1433647) (lf 6510223439) (lf 2056315)) (node (lf 5838659603) (lf 9002857885867424759972) (lf 123709890977949) (lf 3375385)) (node (lf 6375858209) (lf 103915996946589) (lf 1099008067021586596) (lf 3490133)) (node (lf 3154452519) (lf 5839118407) (lf 13503584176538449985582) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 56630687948871) (lf 17114718383)) (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 123709085573265) (lf 8523833403)) (node (lf 118207768879251) (lf 4228276263) (lf 139103053652125) (lf 3522841)) (node (lf 10551960982613844508686) (lf 9298023808194401697964) (lf 1892455) (lf 3473751))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (lf 57727112224777) (lf 1477237857751449668) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 981902380672499858) (lf 1139548161054703836)) (node (lf 119307280507017) (lf 136902151184553) (lf 69825364451415) (lf 3506473)) (node (lf 35736342732817) (lf 8523341871) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 7315529805) (lf 2056419)) (node (node (lf 29138736029701) (lf 17047249022) (lf 29138736029701) (lf 29138736029701)) (lf 12953460905) (lf 119311441649815) (lf 1148555360443678910)) (node (lf 3959660571) (lf 9224227824150620029082) (lf 1843297) (lf 3359031)) (node (lf 123708011454609) (lf 1441187618913386528) (lf 1908905) (lf 3506547))) (node (node (node (lf 2751668233) (lf 16912769148) (lf 2751668233) (lf 2751668233)) (lf 7315234829) (lf 7449862223) (lf 17114783975)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 6376087635) (lf 3482023)) (node (lf 88521223397525) (lf 106115557187741) (lf 123709622460577) (lf 3424585)) (node (lf 99517413531813) (lf 811075) (lf 16980484301) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 127007486173319) (lf 131407143362735)) (node (node (lf 918828892453707908) (lf 12080472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 14027432081) (lf 17114816731)) (node (lf 18143619768341) (lf 170428463464486) (lf 1135028616763637916) (lf 3522845)) (node (lf 2214830105) (lf 4362592315) (lf 57731273252903) (lf 3391835))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 1477237857751433224) (lf 811059)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215908654132681342992) (lf 186922480205844) (lf 9335178535360133824700)) (node (lf 101715094446217) (lf 1116994424494424216) (lf 8523604055) (lf 3244331)) (node (lf 53328528744465) (lf 105565935583406) (lf 9076843046387410583718) (lf 3539303))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 14832771277) (lf 1859763)) (node (node (lf 3557007381) (lf 15772336214) (lf 3557007381) (lf 3557007381)) (lf 1466419) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (lf 120407060603027) (lf 33539064504349) (lf 193520556818464) (lf 3506487)) (node (lf 319523) (lf 106115691389089) (lf 909419) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 14027448463) (lf 136904835801273)) (node (node (lf 1677910023) (lf 16912449643) (lf 1677910023) (lf 1677910023)) (lf 11363464594523139899412) (lf 16846135515) (lf 3211529)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 1013431976446263456) (lf 3293515)) (node (lf 11342749829) (lf 1859779) (lf 16980484269) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 10201423896) (lf 1597587) (lf 1597587)) (lf 1035920284480454790) (lf 5436399685) (lf 16040927409)) (node (node (lf 113261375774854) (lf 12885450816) (lf 113261375774854) (lf 113261375774854)) (lf 11745419407) (lf 712787) (lf 2072701)) (node (lf 10330320810210796666888) (lf 1396149972701069334) (lf 69825498701915) (lf 3178789)) (node (lf 2214797329) (lf 532543) (lf 13208364209916567371814) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 16644276252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222823) (lf 1794253) (lf 2056437)) (node (node (lf 14161240211) (lf 876611) (lf 14161240211) (lf 14161240211)) (lf 12953460911) (lf 1540282755446358086) (lf 69826438225983)) (node (lf 6789122479188201341064) (lf 8254890043) (lf 123710025162959) (lf 3211569)) (node (lf 106113677893785) (lf 1581121) (lf 7047274537) (lf 3342701))) (node (node (node (lf 1677795335) (lf 15435874339) (lf 1677795335) (lf 1677795335)) (lf 1417261) (lf 15906480325) (lf 2040053)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 483379) (lf 136904298930391) (lf 3219847)) (node (lf 119859250954395) (lf 68723839311925) (lf 123710025212113) (lf 3408193)) (node (lf 1368227) (lf 869299194305118368) (lf 1958123) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 123156577386536) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 16040845519) (lf 9187586568371679461560)) (node (node (lf 5838675991) (lf 16913465468) (lf 5838675991) (lf 5838675991)) (lf 103916265447589) (lf 16846119067) (lf 3522835)) (node (lf 2214813719) (lf 106115557073053) (lf 1892579) (lf 3391829)) (node (lf 12148056197) (lf 13758931077) (lf 69826438291535) (lf 9664225296)))) (node (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 5436399625) (lf 1071986469257216176)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 5839151123) (lf 1711436586065690684)) (node (lf 1261025489527668744) (lf 101716973658265) (lf 6510338135) (lf 3375401)) (node (lf 6509830161) (lf 8523358271) (lf 131407277777095) (lf 3539297))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 1794243) (lf 2056439)) (node (node (lf 1946329107) (lf 2031811) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (lf 7969822190145161576584) (lf 12819325107) (lf 140202699579599) (lf 3424565)) (node (lf 123708011454621) (lf 11806208975238779502624) (lf 16712016103) (lf 3342703))) (node (node (node (lf 2751537157) (lf 1925283) (lf 2751537157) (lf 2751537157)) (lf 7315267629) (lf 1695823) (lf 2007221)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 136354476007638) (lf 3326211)) (node (lf 33537051025429) (lf 68723570810925) (lf 123710025113761) (lf 3522881)) (node (lf 29140078370853) (lf 1597507) (lf 1639370194860736556) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 138549740404776) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 6510223437) (lf 8523849851)) (node (lf 188423) (lf 9002857885867424759956) (lf 139103053766813) (lf 3408153)) (node (lf 4228079639) (lf 139100905971885) (lf 1062977070576468132) (lf 3539285)) (node (lf 56628003282983) (lf 6912860231) (lf 17114718439) (lf 139647641436176))))) (node (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 56630687883271) (lf 16040714415)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 14027448465) (lf 17114833147)) (node (lf 118207768879239) (lf 4228276247) (lf 1135030266232520908) (lf 3244315)) (node (lf 10551960982613844475918) (lf 9298023808194401632412) (lf 57731273482279) (lf 3490135))) (node (node (node (lf 10000343173) (lf 105563585773596) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 1477224662940811272) (lf 1007699)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 22817685572) (lf 1139548161054703804)) (node (lf 119309428007063) (lf 136902151184537) (lf 6376087639) (lf 3522857)) (node (lf 53328528777233) (lf 1040447) (lf 9076870068535266394310) (lf 3424615))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 7315497029) (lf 2056403)) (node (node (lf 1677893637) (lf 123159664394326) (lf 1677893637) (lf 1677893637)) (lf 11879653521) (lf 122609976533143) (lf 1148555360443547838)) (node (lf 6107144219) (lf 1548349) (lf 53332689952801) (lf 3408183)) (node (lf 1008911880453030032) (lf 106115691421881) (lf 16712016041) (lf 3539315))) (node (node (node (lf 79790579942186610048679940) (lf 17046683683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 14027448519) (lf 17114783959)) (node (node (lf 1677910035) (lf 139653412798566) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125476) (lf 12765696389844703002650) (lf 3514795)) (node (lf 121506840682651) (lf 139101174472891) (lf 1013431976714764496) (lf 3457353)) (node (lf 11611218085) (lf 1614019) (lf 16980484269) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 127008023044231) (lf 140203773255855)) (node (node (lf 1171471) (lf 16644472884) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 15101206673) (lf 17114816699)) (node (lf 13745439023113) (lf 170428463464470) (lf 1135030266232406172) (lf 3440927)) (node (lf 2214830097) (lf 4362592315) (lf 61029808365607) (lf 3490139))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 22817570836) (lf 1139544861982818492)) (node (lf 119309428007061) (lf 1116998273120665752) (lf 8523604047) (lf 3309867)) (node (lf 53330676293657) (lf 139650863194298) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 15906513101) (lf 1728691)) (node (node (lf 3556941829) (lf 16644751446) (lf 3556941829) (lf 3556941829)) (lf 434227) (lf 9076770979996205891734) (lf 3162371)) (node (lf 120409073885339) (lf 68723570860085) (lf 1585320401457250336) (lf 3522871)) (node (lf 417827) (lf 106115557171361) (lf 876643) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (lf 11611185293) (lf 14966972615) (lf 1121531563521933528)) (node (node (lf 204823) (lf 16913358972) (lf 204823) (lf 204823)) (lf 1387141674136010772) (lf 14832853147) (lf 3244301)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 1013430876934635680) (lf 3342667)) (node (lf 99517413499013) (lf 1613893) (lf 15906480301) (lf 92368640737296)))) (node (node (node (node (lf 873787397950718084) (lf 15771828248) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583015338118) (lf 7047012421) (lf 15906709713)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 745555) (lf 208915598884972)) (node (lf 1261025489527685140) (lf 106115288703145) (lf 6510338139) (lf 3227941)) (node (lf 4362346521) (lf 8523358271) (lf 13208337187768711561254) (lf 3440993))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 101716705222821) (lf 1925325) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 1925187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702673) (lf 1540282755446358038) (lf 1720444884832075870)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 140202833862871) (lf 3244337)) (node (lf 123705863938201) (lf 35738356260913) (lf 1908967) (lf 3211631))) (node (node (node (lf 2751537159) (lf 15436374118) (lf 2751537159) (lf 2751537159)) (lf 3288703013) (lf 13758931085) (lf 16712114357)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 417811) (lf 123709622509721) (lf 3227907)) (node (lf 981886983818403986) (lf 68723839311917) (lf 123710025212065) (lf 3440961)) (node (lf 1466531) (lf 869299194305052832) (lf 1925347) (lf 3441021))) (node (node (node (lf 756688309476966532) (lf 126455112319016) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218125) (lf 8781650092566125265038) (lf 1121531562716496056)) (node (node (lf 188435) (lf 17047683198) (lf 188435) (lf 188435)) (lf 101716973625493) (lf 9224371956933029675162) (lf 3178773)) (node (lf 4228128795) (lf 139101174472877) (lf 15906709669) (lf 3424597)) (node (lf 6641602578041397330052) (lf 112163408068740) (lf 69826438291503) (lf 117657408552976)))) (node (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (lf 57727112241189) (lf 7047094341) (lf 130857723101360)) (node (node (lf 7674638247921714299016) (lf 12885778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 14698602707) (lf 208915598770236)) (node (lf 84122774184073) (lf 136901614280873) (lf 69825498701903) (lf 3408169)) (node (lf 6510092321) (lf 516155) (lf 131407277777063) (lf 3228003))) (node (node (node (lf 4764917767) (lf 12080021539) (lf 4764917767) (lf 4764917767)) (lf 8560118005452542083208) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 3556941843) (lf 16912449603) (lf 3556941843) (lf 3556941843)) (lf 12953460909) (lf 122610110882003) (lf 14093884496544365527102)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 1008928926708973774) (lf 3473717)) (node (lf 106113677861009) (lf 1441187619047702576) (lf 15638257833) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 2031651) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 6376005711) (lf 17114800375)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 837768498751226002) (lf 123159866687640) (lf 3350935)) (node (lf 10478020867438799962132) (lf 68723570810909) (lf 123709890961617) (lf 3547567)) (node (lf 29139809902597) (lf 565315) (lf 2072813) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 139649252048936) (lf 42333143965709) (lf 42333143965709)) (lf 4228259887) (lf 6510223377) (lf 8389615707)) (node (lf 5838659591) (lf 9002839869819446395028) (lf 139103322218701) (lf 3424537)) (node (lf 6375858199) (lf 139100905971869) (lf 1099005867595432100) (lf 3359063)) (node (lf 2751782919) (lf 6912925767) (lf 16040911055) (lf 85772107743256))))) (node (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 127008023109831) (lf 140203773452495)) (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 15101206733) (lf 16980599003)) (node (lf 83573018345606) (lf 3422871575) (lf 1008927827197264028) (lf 3440925)) (node (lf 10551960982613441822734) (lf 9298010295745849426076) (lf 61029942616135) (lf 3539287))) (node (node (node (lf 11074084997) (lf 10469531676) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 1477237857080344584) (lf 1007667)) (node (node (lf 1812111379) (lf 14362001475) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 22817685524) (lf 1139548161054572732)) (node (lf 88520954912905) (lf 136901614182553) (lf 69825364418639) (lf 3162411)) (node (lf 53330676293661) (lf 140200686117051) (lf 9076870068535266394278) (lf 3457383))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 5167947789) (lf 2056371)) (node (node (lf 3556974613) (lf 126458199326806) (lf 3556974613) (lf 3556974613)) (lf 12953460881) (lf 9076798002144061571270) (lf 1148555359906676926)) (node (lf 10404369013426366930962) (lf 35738222026805) (lf 193520556818512) (lf 3424567)) (node (lf 1335331) (lf 106115691421857) (lf 16712016041) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 17046986878) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 14966989007) (lf 16577781975)) (node (node (lf 1677910035) (lf 2031723) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125460) (lf 14967087323) (lf 3547567)) (node (lf 121508719730843) (lf 103916399665309) (lf 1013431976714764448) (lf 3195211)) (node (lf 99517145063557) (lf 1630403) (lf 15906480301) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 963883583311200390) (lf 9372022478413690945710)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 1008921229322190992) (lf 16846119099)) (node (lf 18143619751945) (lf 170427658059798) (lf 1826911) (lf 3490079)) (node (lf 4362346525) (lf 69823350956091) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 1695949) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 1761367) (lf 2089087)) (node (lf 119309428072601) (lf 4228358203) (lf 123710025195735) (lf 3326251)) (node (lf 53330676293649) (lf 139650863194286) (lf 9076870067985174806694) (lf 3244397))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 14027432077) (lf 9224480056518695862450)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959857203) (lf 9076798002144061472918) (lf 3187075)) (node (lf 102265051635858) (lf 35738221977645) (lf 193520556703776) (lf 3178813)) (node (lf 811043) (lf 106115557105825) (lf 1007723) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 16040714439) (lf 1121531563521933496)) (node (node (lf 5838675991) (lf 17046683755) (lf 5838675991) (lf 5838675991)) (lf 101716973740197) (lf 14967070875) (lf 3457297)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 1859683) (lf 3342673)) (node (lf 12148121765) (lf 630853) (lf 139104127393965) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 16644243480) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 4765294601) (lf 130857723298000)) (node (node (lf 82209907429036952849072136) (lf 117660629778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819226767) (lf 679955) (lf 1711436586065690684)) (node (lf 1261021641035644936) (lf 106115288703129) (lf 53332690001999) (lf 3309861)) (node (lf 6509830169) (lf 4362592303) (lf 13208364209916567142438) (lf 3490145))) (node (node (node (lf 2617319431) (lf 139648446742556) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 1695939) (lf 2007251)) (node (node (lf 1220629) (lf 1597547) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 1540278906820018198) (lf 1720444884832075838)) (node (lf 7969822190145161576596) (lf 12685107355) (lf 140202833862863) (lf 3375413)) (node (lf 106113677893777) (lf 35738356260897) (lf 16712016103) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 1925155) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 15906611405) (lf 2072821)) (node (node (lf 86321931657349) (lf 15772418144) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 136903762043033) (lf 3252619)) (node (lf 119859250946194) (lf 68723839311901) (lf 123710025179345) (lf 3473729)) (node (lf 1859747) (lf 869299194036617376) (lf 2056427) (lf 3506557))) (node (node (node (lf 1155085) (lf 11275165736) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 1712209) (lf 1121530463204868280)) (node (node (lf 5838659603) (lf 139654889193596) (lf 5838659603) (lf 5838659603)) (lf 6936804533563976614036) (lf 139103322218715) (lf 3227925)) (node (lf 4228128791) (lf 139101174472861) (lf 1099008067021586628) (lf 3473749)) (node (lf 1368103) (lf 1630279) (lf 13503516619794991923246) (lf 16644177936)))) (node (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (lf 57727649128487) (lf 5436383241) (lf 130857454665904)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 14430134419) (lf 139105067049149)) (node (lf 101715631349911) (lf 136901614280857) (lf 6510338127) (lf 3424553)) (node (lf 35736342732825) (lf 8523341883) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 1679437) (lf 2023635)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 119311441748167) (lf 140204578824415)) (node (lf 1269787) (lf 12550824091) (lf 1144037465621479630) (lf 3506485)) (node (lf 123705863905425) (lf 1441187619047702560) (lf 136904835915945) (lf 3359091))) (node (node (node (lf 1677860873) (lf 2031779) (lf 1677860873) (lf 1677860873)) (lf 7315234853) (lf 7449747535) (lf 16712130791)) (node (node (lf 702645114753925252) (lf 15435915366) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482805) (lf 136354006220952) (lf 3416479)) (node (lf 10478020865789331144716) (lf 95509714830349899919622172) (lf 123709890961569) (lf 3375433)) (node (lf 10773096719422698307588) (lf 581699) (lf 1941709) (lf 3408255))) (node (node (node (lf 9887797121270329483268) (lf 105565196386356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719375) (lf 12396644407632502292496) (lf 8389615675)) (node (lf 712727) (lf 9002857884217955877012) (lf 123709890863261) (lf 3473689)) (node (lf 6375858191) (lf 139100905906333) (lf 1099008066618687652) (lf 3408215)) (node (lf 6912548903) (lf 5839052807) (lf 16040911023) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e60c78393077d 0x12ca47dc3fd0965 0x1e5247ec4030a2e 0x240637e88ff8f92) (w 0x18e418049038a96 0x7b41bc82f785ee 0x79c17b41ed81ba 0x19ec35c41e781ba)) (q (w 0x12d2483c3a5120b 0x189425249098926 0xea4128490b8d2a 0x189435c43a7874e) (w 0x1ba43be84b8921b 0x243e28d81190df2 0x1aa635686330d51 0xb9a356c51b0971))) (q (q (w 0xbea488c2cd018e 0x131a489c36f062e 0x1df248ac6650a76 0x18ac18749178fba) (w 0x1b943d3874b0b2a 0x12e43c187850dc6 0x1b8e1fe85b303fe 0x1be448cc7dd0e85)) (q (w 0x45448ec30d1237 0x2486063891f859a 0x1f42491c521120d 0x249e3c989258fa6) (w 0x15ee2bd86350b01 0x9141d181f90615 0x1b5c389872b03be 0x436686d50d9e)))) (q (q (q (w 0x24a607981148b03 0x24ae31f86450d81 0x5c4496c33702ad 0x245c37c492f82d6) (w 0x17c08c84b51263 0x1ae4313830c9267 0x1b943f0874b126b 0x24de3c087850dc2)) (q (w 0x1a43fb82a510f1 0x18b425a493980ce 0x24f6166830c9277 0x1a14351493f81fe) (w 0x250e24984a69283 0x1f6a4a2c6650995 0x25263e789478fba 0x19ec29586990d72))) (q (q (w 0x253607f84b69297 0x24dc25a494f8926 0x254624980ff0a56 0x1326264863f099d) (w 0x1ab2267c0bf05cd 0xa4410a46ad81de 0x2284193886a92a7 0x2506328894092ab)) (q (w 0x255e446888f1122 0x23ca4acc5dd111d 0x1a8a4adc6550cb2 0x1a14353495d8c76) (w 0x1df43ee877092bf 0x1cec3e4870692c3 0x258e3e987528e0f 0x19d24b2c32512a9))))) (q (q (q (q (w 0x259433ac6770c62 0x259e3e687668cef 0x25544b2832110f1 0xdc432c895e92ab) (w 0x25a63ee879092cb 0x25b62a6896b8fb6 0x18ba4b7c9610951 0x21e23dfc6e90f7e)) (q (w 0x1cea4b8c31b063e 0xc7433a49738f92 0x1e9c3de878292eb 0x25e648c873692ef) (w 0x1e4c4bdc7d30ee5 0x21ac2e288a092fb 0x26062ee857692ff 0x15244b4c9690ef9))) (q (q (w 0x26163cc87969307 0x258c39c49878eb2 0xba24c5c3bb1313 0x205a4c6c6df0e72) (w 0x255440188070646 0x26463288670931f 0x1ad24c9c7c90ee9 0x25f42a449958c4a)) (q (w 0x21a4193888c932f 0x1a14352499992e2 0x26761ca86b89337 0x1d424cfc7dd0ea1) (w 0x25cc17649a19232 0xbea4d1c3bb0eaa 0xadc12849a58c82 0x26a616183d8934f)))) (q (q (q (w 0xba24d5c7430615 0x198446849ad859a 0x194444749af8cba 0x177435449b18caa) (w 0x1c2637287089367 0x10b4396878f0ed5 0x198433849b5848a 0x1964328888c936f)) (q (w 0x26ee16c82fa9373 0x1a9a4dec2c307a1 0x270632c89bf86e2 0x1cbe12286dd0e5d) (w 0x153a4e1c90d0965 0x196435349c58f26 0x1a2412849c786fa 0x272e13282509393))) (q (q (w 0x524e6c7d30e71 0x1aa245dc85f1176 0x274628189cf8bc6 0x274e3bc87990e7d) (w 0x153a4eac4a905d2 0x267c3ed49d792fa 0x276631684aa933f 0x1de24ebc9d70959)) (q (w 0x197433749db8f32 0x277e18e866e93bb 0x278644381c110fd 0x278e46281c1112d) (w 0x27960da81b31131 0x279e0e881d30479 0x1ae24f4c7dd0f41 0x177430b49eb8d02)))))) (q (q (q (q (q (w 0x27be27e856493db 0x10f24f8c5dd0c31 0x1cb412249f389f6 0x27d632e86708e5b) (w 0x1a8a4e3c501138d 0x52c27a49f78c72 0x36409e44a18942 0xddc1ec49f98366)) (q (w 0x93416e49fb8366 0x74c19183190422 0x27fe4d083be93fb 0x28063748743061d) (w 0x25ce34c89730fa9 0x1f3a501c98905cd 0xe5434c830b1232 0xe541854a058cf6))) (q (q (w 0x28263a883be940f 0x282e1ca89ff0615 0x258e1df89630fa1 0x1d52506c0d70279) (w 0x1e1a507c71f0f92 0x28463a684bb0dce 0xb92347c68f0c9d 0xb9a4b9c35d12e6)) (q (w 0x6742a54a138c5a 0x10b44b387b4942b 0x1e144e149678bee 0x1d2c37086e50fc2) (w 0xe5428c830b0e8e 0x1f843e487809387 0x18b44ce84b3142f 0x270e28c89c30c4e)))) (q (q (q (w 0xf0250cc65f0cd9 0x1f243b14a1b8736 0x2876119861e8ec7 0x1a143604a1f8422) (w 0x288e3e487469443 0x1ae41858a258fc2 0x28a6145861e944f 0x1cac515c7c70da9)) (q (w 0xdec1284a2d8002 0x28c63e4871e945f 0x2412517c369145d 0x28ac3b44a338736) (w 0x1a62515c42d0002 0x1a6251ac6df0fa2 0x28de2a78927924e 0x12ca51cc2cd05c9))) (q (q (w 0x1f4c3b04a3b8a32 0x17a42bb4a3d8ee6 0x17a42bc4a3f87da 0x290e166830a9483) (w 0x29161b5837f04a1 0x1ae24f9c50313e5 0x14842a68a4792d6 0x1b7436d4a498736)) (q (w 0x1b7616c80b48db7 0x292e37487db1245 0x293e34a8a4d8f9e 0x842528c26b04a1) (w 0x29560268a5383a6 0x1b843f085f70d6d 0x289c185851d0e8e 0x1f944c285468e8f))))) (q (q (q (q (w 0x1e1252bc9230a42 0x296e3a58a598f32 0x3544dd4a5d8966 0x1a641db89049377) (w 0x1e443e787e10a96 0x1df43c086e90dc2 0xede33d84930966 0x129a52fc3951485)) (q (w 0x17bc1284a618196 0x1a9c3438689087a 0x17be4f98a450d52 0x7dc16683a50615) (w 0x12cc3c286e50e96 0x27ce24983f70a32 0x19bc18c89c3100d 0xfdc4f988050caa))) (q (q (w 0x27ce2cf81f70cbe 0x187a531c5d90c31 0x298c5274a6588ee 0x14845134a4f8cf6) (w 0x299e343864f0596 0x1d9c36987b50e8d 0x289c289851d085a 0x1b4e1ca88091026)) (q (w 0x1adc289851d12cd 0x1dc437487db0d72 0x28fc369862d094a 0x2054533843d087e) (w 0x1b4e1ca88091026 0x12943a3c3ed0af9 0xbbc37487710ecf 0x19e4185864f0e86)))) (q (q (q (w 0xe5436986250c4e 0xa2c527881907ce 0xc74403821104f2 0x74c2c188050632) (w 0x16842d1804d03ee 0x203433684bf080e 0x167c32f866f13e6 0x20642f787fc8da7)) (q (w 0x1ed640a835306a2 0x1ff42f78a051031 0x82c3da8a0b034e 0x7dc0e983b30652) (w 0x17be16682df102a 0x289a3dac67b0d31 0x28fe33d8521074a 0x206c0fb8a679032))) (q (q (w 0x84414589f1059a 0xf9c2f788070646 0x101c2d1804d03a6 0x197c33789f3101a) (w 0x194c40d86d30b3e 0xd4c0ce8a088bdf 0x85c3a1898f0dd2 0xa4433a82110616)) (q (w 0x1b0c40284c10712 0x74c31986550d82 0x1a62369c04d03ee 0x1ba41a989f38f9e) (w 0xc743a1898f100a 0xa44108830b042e 0x19bc26086c90712 0x124c40686d30cda))))))) (q (q (q (q (q (q (w 0x7dc0e986250c5a 0x1dd43b34a09809a 0x19e434c87d50dc2 0xd4c26e84c10d82) (w 0xc74118898f100a 0x28242d08543042e 0x19bc33685a30bde 0x103a3b3c59f0cbe)) (q (w 0xa44364846d0982 0x1340e983e70422 0x19b42d185ef0ece 0x290a3b3c59f0cbe) (w 0x12cc3c286e50e96 0x1b4c4064a698712 0x7dc1fb82cd14d2 0x143c32a88051412))) (q (q (w 0x1d9c31986c10d86 0x167c2d185ef0cbe 0x152c4c383be8da7 0x29a418e88048ecf) (w 0xa4440682110926 0x1b0436184c10a1e 0x1944342866d0cde 0x1340fb81d307ee)) (q (w 0x282436988189413 0x168c2cf865f0bde 0x1b4e31684a48bdf 0x11b4504c3e7081d) (w 0x29ae329866c94d3 0x13432f8a690982 0x177c2bb4a698b3e 0x29be1a283d494db)))) (q (q (q (w 0x1a62538c4930965 0x26241df4a7392c6 0x10f253ac2e71313 0x187c30c84650bce) (w 0x94411985e787ce 0x1a34148866f0422 0x1b242eb86330d16 0x74c32f8a690d82)) (q (w 0x29a62d1859f009a 0x185a493c9270a95 0x1b0253bc61f04d2 0x19bc33a86330982) (w 0x29ee319866c94f3 0x29f636486c30982 0x14f253fca5b0971 0x11b42074a818d16))) (q (q (w 0x842542c6c11507 0x1b22543c28b0466 0x1a341284a839506 0x28a40e98a1e9513) (w 0x28a62078465143f 0x187a545ca5b061d 0x103e2078a8d88ca 0x243e0cb80ef121d)) (q (w 0x46c381c6e70e05 0x2a461668a3e951f 0x29960d68a650a9d 0x153a549c0c11045) (w 0x1b7c30f879308ee 0x6b42ec86950fa2 0x8c4119887f0af2 0x19ec329866f0646))))) (q (q (q (q (w 0x168c2cf865f1122 0x19544ef4a958b42 0x2a5e4c987d493bf 0x17641f68695095a) (w 0x19ec54cc5790afa 0x2a6e2cf80c70b42 0x2a7634c8625094d 0x1b8437287d50ef2)) (q (w 0x244454fc73b0e7e 0x31c54d88a506a6 0x8c419189df152a 0x2a562cf865f0cde) (w 0x1b5636b86d50001 0x2a5236bc6e91355 0x194c54c49ab8ca6 0xbb43138a9583b2))) (q (q (w 0x2a6e1a98a9f05ce 0x18b43708775094d 0x2a7c34c82e70faa 0x89402e87fa9543) (w 0x176430c829d058e 0x1b8438e87d50d2a 0x129c3b987750dbe 0x31c550862d05c2)) (q (w 0x1dd6329857685c3 0x1a5425685d907da 0x1b8437287d50ef2 0x2a54174873b0e7e) (w 0x193a170c0c705c2 0x137400284bf13fa 0x19b4337845307ea 0x76432985790afa)))) (q (q (q (w 0x1de4372873f05d2 0x18943138679094e 0x1092370c04d07ce 0xb8239dc4ad147a) (w 0x21f454d88a50dc2 0x167c0fb85430cbe 0x29a44d585a10b46 0x28ea170c5ef018e)) (q (w 0x1b8624984a712c2 0x1dcc174862d094d 0xa2c1ea49fd8e72 0x240c08d4a958522) (w 0x7dc54882e09207 0x1a4427980b485c3 0xbd40f9864f002a 0x93e127824d05de))) (q (q (w 0x293a54dc47714ad 0x293e0e982110516 0xfb44854aa3809a 0x93c2bc857d0bb2) (w 0x1f4452788910422 0x93e34981d30ee6 0x844452828b14c9 0x293e0e988910632)) (q (w 0x293a532c5210a95 0x93c36f87931546 0x19b426e84bf0986 0x17bc4d582e10a86) (w 0x167c2d185a114d2 0x194c1f3865f009a 0xb86329866e849f 0x93e2cf865f049e)))))) (q (q (q (q (q (w 0xfd24d5c05d0231 0x1a3a527c0310892 0xd4c550468f893a 0x1cbc3dd4a69818e) (w 0x2a9622286949547 0x2992553c29d0781 0x2dc2564aa98f26 0x1c7e47f871e9557)) (q (w 0x1d32392c6e70e49 0x82c128474d8dce 0x26b606389ac91ff 0x912373c6e70e81) (w 0x30408d4741945a 0x2ab62ec8694945b 0x1d1a4fec0c713f9 0x1dcc4fe84ad03b2))) (q (q (w 0x2a7c1734747818e 0x31c557c62713fb 0x912534ca6906a6 0x18ac185472b8e56) (w 0x2ace54b84a69563 0x292c3b84ab58d2a 0x1da63b4842c9497 0x94255bc36104a1)) (q (w 0x1a6255cc37906ce 0x1dcc3e884a50c4a 0x9241d547d18dbe 0x9442f685789577) (w 0x1a2c3468231087a 0x130414886c10422 0xf9c336866f14fa 0x23dc329804d03a6)))) (q (q (q (w 0x168c2cf865f11da 0x15e2118c4070b42 0x23b632985ed8bba 0x1ce639c87d30df5) (w 0x287c2ee8a4f0ee9 0x194c118866f11da 0x167c026865f07ce 0xba2118c5a10b46)) (q (w 0xe9449048ed818e 0x293e0d08a1f81da 0x197c337823313e1 0x2af632885a30b3e) (w 0x1d920f6c1ed04a1 0x31c54947658f7a 0xb7605882dc9527 0x267255fca3d0951))) (q (q (w 0x1d0c3ed8a070c4e 0x6b42a687910dd2 0x2b060cb8a1e8fb7 0x2b0e36f87730959) (w 0x2b16031805f0fd9 0x240608d89010a9d 0x1d1a563c5eb0af1 0x3b418847478fa6)) (q (w 0x2b2e48d811a9593 0x2092566c65f0cdd 0x27c2567c1ad0342 0x74c108828b0b46) (w 0x2af62cf8abd009a 0x462568c6270d71 0x25ec37d4ad39236 0x2b5e3a18ac895ab))))) (q (q (q (q (w 0x1b3636786cd0001 0x187c23b85210fb5 0x6b43a883c1053a 0x1ba456b46cf872a) (w 0x167c0fb83950d9e 0x26c2367c2310b46 0x2b0444747db9582 0x197c3ed866f0632)) (q (w 0x1b3c45182310b3e 0x1b3e1d28ac88463 0x17bc1278abd0461 0x1b7c3b984a68463) (w 0xc641c988a28dbf 0x1b943a58311159a 0xfdc07984b70f0a 0x17bc249859f03ee))) (q (q (w 0x1cda372c231119e 0x1ef43904773922e 0x12da3edc6ff0e43 0x3cc4948abd9262) (w 0x1d1c3bf4ad78926 0x167c1fb80f3096e 0x8c446784930b42 0x16862f786e5111e)) (q (w 0x12da372c3f70d59 0x3cc16687479516 0x1be40cb892895b3 0x1ba6063877d0dd2) (w 0x233c2d089b10dca 0xeda2d0c2310bde 0x175c54443b78a32 0x129c56a81148bdf)))) (q (q (q (w 0x2a2656a84a68dcb 0x2b6e0e481cd11d9 0x168256ec0f10231 0x1f2437e424f849e) (w 0xc4237ec7550b43 0x1a143614adf8726 0x2a1e0e98a8695c3 0x1944571c4dd0cd9)) (q (w 0x8c42cf865f049e 0x124c51d42318a86 0x2b961c48310849f 0x462573c2cd061d) (w 0x18b425b4ae99262 0x2bb6031811895d7 0x2bbe33d839514e5 0x290a578c0ed0231))) (q (q (w 0x189c34c4af393fe 0x1f5c39f82e715eb 0x261e4c3854e95ef 0x19b433784d71451) (w 0x167c02683e70cbe 0x1d7a118c2310b46 0x32c3704a298fba 0x2bee3ee871a95f3)) (q (w 0xe944a847438e86 0x280e0658a0295fb 0x8c257fc0ff0e8d 0x32c4fe42318ca6) (w 0x13c21449fd86ba 0x2c0e1c98a429603 0x2a8a582c0b7094d 0xa1c31785f7039e)))))))) (q (q (q (q (q (q (q (w 0x9841a682e308be 0x151c35a89050b92 0x1f843e186950d32 0x1f243cc87cf0f22) (w 0x1df43c087850fba 0x19ec249824f0dc2 0xd0419f864e8dc3 0x1b8628c86e08efb)) (q (w 0x153a3c0c47b0a8d 0x1e5e3cc847d0f2e 0x1de63bc879915ed 0xf0a1c1c3370705) (w 0x296c25b4aa3854a 0x27fa583c31315ef 0x195433949ff833a 0xdb455b4b09863e))) (q (q (w 0x2a0e53e8a82956f 0x13645354b0b87ce 0x18cc5424b0d91ba 0xf9c53cc66f14f2) (w 0x2c3c1938210961f 0x74c5868b0b0522 0xa445414b0b809a 0x1341f381d30422)) (q (w 0x2b662498ad89507 0x175c34585e70bdd 0xb9a587c1d3161b 0x26841884b1192f2) (w 0x2c3c54249a18782 0x167c5438a830416 0x1341f385a30cbe 0xc4448d8114950b)))) (q (q (q (w 0x22640768195018e 0x1b02587c535110e 0x74c0fb8b0f161a 0x1b0253eca7d0712) (w 0x203c29a84d314f6 0x82c1918a8514fa 0x197c5438a8313be 0x8c42d1859f009a)) (q (w 0x1341f3865f14f2 0x2c0a53cc5a30b3e 0x197c5354a7b8e8a 0x134c56c88d094fb) (w 0x103a53ec3f714fa 0x844336828b09a6 0x29f444889df0caa 0x206c46e83e703a6))) (q (q (w 0x2c2c53c81f7009a 0x197c2cf85a30462 0x15f422985788423 0x3040cf8ad6881f) (w 0xd5c0cf83c28b3f 0x29e6295899c8b47 0x1a6253ec35d1541 0x32c541c943152e)) (q (w 0x3fc5834a8586ba 0x113430c4ad9874a 0x2b4c564444d8c3e 0xe54585c0ed15a7) (w 0x2c3e3ed811a961b 0x1af2589c0630459 0x12e258ac5910c46 0x2ada58bc3fd0a56))))) (q (q (q (q (w 0x2c661eb83d30562 0xbe258dc0c11285 0x18ec32086a50aea 0x15d632a86750ce2) (w 0xe9a58ec5c10cdd 0xdc435283d30bd6 0xaec1d34b1f8d0a 0x26da590c3d307b2)) (q (w 0x99417c49b789a6 0x2c8e13486a50c8e 0xf5a592c2b307ad 0x5144da4b27858e) (w 0x16ec3374b298286 0x15cc2d54b2b8cbe 0x10aa596c65f0b6e 0x19544db4b2f947a))) (q (q (w 0x127429784c69663 0xf6413282f69667 0x18742ce8620966b 0x13442ac84cc8b3b) (w 0x2ce629588f4966f 0x2cee4848961094d 0x2cf61b1837304a1 0x44a59fc2bd07b1)) (q (w 0x2acc34c41139512 0x2ace4bb84b69513 0x26d25a0c1bb07b1 0x19d25a1c5f30bea) (w 0x10c09d4b458b76 0x250c4b084b6968f 0xbf25a4c49307fa 0x2d2e06d813d004e)))) (q (q (q (w 0x16525a6c52b120d 0x1e1431587990f52 0x2cfa3c2c4b7160e 0x2a5c34d4b3f86da) (w 0x2d3e3c184b2952f 0x15aa3d3c7bd0f4d 0x159a5a8c4810a66 0x1e825a9c52f09f2)) (q (w 0x1dcc1754afb95f6 0x25864b084a496ab 0x2d5e467852b11ed 0x4da5acc9d30955) (w 0xbda5adc13b004a 0x13645a24b5d81b2 0x2d8614583d696bf 0x16aa5b1c64705f5))) (q (q (w 0x24225b2c1f707ee 0x9c17b4b67942e 0x17743524b69804a 0x2db624988c696d7) (w 0x2d324e5c28d1395 0x2d3607f852b16ce 0x272a5b3c0450b55 0xf6417d830105ae)) (q (w 0x2dbe32186c28603 0xbe2592c3a71649 0x1b025b8c6350c96 0x192c17e4b738bf6) (w 0xa3c3614b758c6a 0x1b6e36d8000851f 0x5740b0807b1651 0x14bc2644b77831a)))))) (q (q (q (q (q (w 0xf5c14c861c96f3 0x14d42644b7b8566 0x16d433385aa96fb 0x1842154b7f8ae6) (w 0xd141c483d29703 0x2e161fe87849707 0xbf24a5c39b1295 0x12925c3c65b03e6)) (q (w 0x14d44a24b898ee2 0x2e362ee857e9717 0x2e3e3f28a590975 0x252a55fcabf084d) (w 0x1d743ad4b9186ae 0x2e4e24680a28eb7 0x109a5cac5ef0d85 0x1e923d0c7a11452))) (q (q (w 0xd9412847a58f92 0x9341c347c986ea 0x15cc2d24a29848e 0x2cee2498b3a972f) (w 0x1ada388c75d0e21 0x19ec53c4b998cf6 0x1b1430185ee94f3 0xe243624b9b8d92)) (q (w 0x2e763138679061a 0x1a8c5cfc6430afd 0x191c2e886a49743 0xdc41e982fb0602) (w 0x1b1c31d86c88603 0x84e0e982128d8f 0x183a2ebc5d70d21 0xf9c208460f8ba6)))) (q (q (q (w 0x128e1f484a28823 0x8521fac3e507e9 0x7440fa421583a6 0x1a460e9895283eb) (w 0x272a16ec33f05b9 0x36448946c983a2 0x176e2e485da9227 0x17e2103c1cb040d)) (q (w 0x172c2fb45f98b96 0x15c62e685708bef 0x7820efc1c903bd 0xc5c4fc41e18392) (w 0x272e32b8a4092a7 0x2c5a4fcc657158d 0x3fc56f4a4181de 0x2c5e32b8ba0958f))) (q (q (w 0x179a591c37b1645 0x32c53e424b8496 0x29f60ca8b0c8bcf 0x2c7a586c5cb1685) (w 0x7242c04b1f8cae 0x1b6636c80008b03 0x2aa000c6d10001 0x1bcc05546d18de2)) (q (w 0x1bc639382448157 0x10b2122c7290489 0x1db421646f38ed6 0x1c9e3c484e4885b) (w 0x1392394c78b09c9 0x1e742b844e58f1a 0x15c63cf85708ed7 0x18ba3b6c7c10c5d))))) (q (q (q (q (w 0x1f0c31747898f8a 0x1c9e3ee87268c5f 0x1ca2368c7d30da1 0x1f4c3b647298fa6) (w 0x1bbe3de86ee8edb 0x1c3a380c7990e01 0x1e64272470f8f32 0x1c2e3ae870a89cb)) (q (w 0x1bc2055c75d0155 0x1f3400046f18f96 0x9163e682448003 0x1c5237bc7c70ded) (w 0x1f1c3b547158f8e 0x1b663c786d88ebb 0x52379c78f0de5 0xfa400a4437886e))) (q (q (w 0xf961f2801487d3 0x523b5c8b70029 0xf9c00a43db87b6 0xfae1f5801487cf) (w 0x52218c4310029 0x21bc00a443b8876 0x1e3644a80148f17 0x523c7c8bf0029)) (q (w 0x22a400a47999186 0x1e7e45880148f3b 0x523dec80b0029 0x220c00a47c1915a) (w 0x5641480148f87 0x10f2009c0130879 0x2421e47c59092 0x3e007843c8013)))) (q (q (q (w 0xb7221ec85b0f89 0x21643b542dd83aa 0xf6e42383da8ed7 0x15c21f5c1d707d5) (w 0x73c3ae4571839e 0x1e2e41d878a8ebb 0x1e3a3c6c8430f19 0x219c3cc478f90c6)) (q (w 0x1e76426879c8f33 0x1ef23cfc8550f3d 0x21443e047bd9002 0x1f0e41f87c28f83) (w 0x2c8a00ac81f0029 0x67452447c58cb2 0x32c3bc8a608f8f 0xd441a988348ef3))) (q (q (w 0xb4416787408f97 0x1f3617682e703ba 0x2400780131175 0x3fc18647d391d2) (w 0x1d3418647dd8726 0xe12414c7e71017 0xbf42bc82d70bc2 0x7a432d8b7505ee)) (q (w 0x121c30b48498b86 0xe9449f48558bbe 0x21be1fe888890b7 0x288436282990755) (w 0xffc36a43ab8d0a 0x220e25a84b90936 0x22561a983571045 0x14dc454c4810ac9))))))) (q (q (q (q (q (q (w 0xb34588893e915b 0x24dc48448b18726 0x22fe076830c916f 0x89a461c3a907ad) (w 0x17c435b4a49941e 0x2c8e13a80a29623 0x2d0e14682970135 0x28aa5d0c02d05f1)) (q (w 0x12b2515c497092a 0x2b542564ba38182 0x3045d3c11b174b 0x25ec4ec82e69753) (w 0x9a44e449d9939a 0x2a82134c6a90d4e 0x8043a049c9955e 0x1a1436241fb83f6))) (q (q (w 0xaec1588250955f 0x2eb607386d49757 0x13324f5c51313d5 0x14542a54baf8c8a) (w 0x2ece01780de9763 0x2ed60e581c9044d 0x2ede07380b90229 0x27ac5dcc96b0a95)) (q (w 0xb5418649eb8a26 0x152a5dec0e71777 0x19945574bbf8a26 0x2f0e01084ac9783) (w 0x129a072c0e50229 0x1e444bd8947121a 0x1f4a486c54b0f26 0x2f042398bc58a72)))) (q (q (q (w 0xc325e3c66515c2 0x25ec48c84a70c5a 0x3b408a86fb0df2 0x2f2e0ff85949793) (w 0x2400780130f19 0x240078798979b 0x14456e4bcf91e2 0x2eb60788bac95bb)) (q (w 0x24d25e8c7110301 0x1e6c3c8874d128e 0x2f4e2e78694926b 0x1b2a33fc67f0d31) (w 0xf742524bd58cca 0x1bc43984bd787c2 0x2bc25edc2ab17b3 0x2f025eec70300c6))) (q (q (w 0x9e41554bdf8712 0x174c14a8a2e8557 0x18ac2ca45d383a6 0x9f413d831097c3) (w 0x2f4e2e48bd284fb 0x2f8e0e581c90455 0x2f8a5f2c2570d39 0xd2433f4be780c6)) (q (w 0xc1e18387be8cff 0x16525f4c1970a95 0x31408d403d807a 0x18c08d4beb80ae) (w 0xf601d803c97db 0xc2a5f7c6d50e69 0x17ec30f4bf18712 0x60e0a3818297e7))))) (q (q (q (q (w 0x1ad25fac0630455 0x10a25fbc5cf0b96 0x117c35a4bf980c6 0xefa22fc51d0a9a) (w 0xe341df4bfb871e 0x9fc0c14bfd8692 0x9fe23e842a8307 0x8aa5ffc1ff0455)) (q (w 0x176c34a4c01803a 0x2f9612d8be49807 0xf02602c5fb0d95 0x86c1874c07872e) (w 0x302e1c983c09813 0x452606c7010229 0x227c5e64c0f81da 0x1a0e34186b6979b))) (q (q (w 0x2882608c0ed061d 0x17944cd4c138c02 0xdee32c837b182b 0x110622084431215) (w 0x305e37987b10bb5 0x2fea60cc7bb0bed 0xa843964bfb8692 0x3c3ce4c1b853e)) (q (w 0x232e46580130012 0x30763a889470d71 0x307e1e08a0f0459 0xc425eecbdd0f35) (w 0x30861c980ed0e9a 0x1652611c75b077d 0x30741df4c258402 0x309e24a84a4983b)))) (q (q (q (w 0x30a62d08755077d 0x1aea37ec6fd0235 0x267c35d4c2b928e 0x13ec3e94c2d8782) (w 0x1a243554c2f8a06 0x30b61cd8c2c9863 0x2e52619c3a71735 0x2e5615e82b3074e)) (q (w 0x1cb257dcafb0455 0x23c0504c358746 0x46448d86ce986f 0x30ee23b85489873) (w 0xf4261cc0ed1871 0x28944914c3d8712 0x1ed2620c6cf187f 0x1a24352496392c6))) (q (q (w 0x2ee65dc89049887 0x2b745db8beb0da9 0x148433d8926988b 0x1b0432185a6988f) (w 0x1692624c5bb0bf6 0x17ec11886c10c86 0x1eaa624c5bb1892 0xd5c5394c4b8e9a)) (q (w 0x147428986f294e7 0x14742898768989b 0x8b450783ba8a27 0x2c2e1c98b0a941f) (w 0x23c64788013179d 0x1dc25e7cc2b0f21 0xdf44e84c2b8f7e 0x1d2c3808110989f)))))) (q (q (q (q (q (w 0x8b43ed81188223 0x31460608bc88fb7 0x314e15e82b304a1 0x7560ea81d105f1) (w 0xbf21bdc37b074d 0xfdc2684c558c8e 0xb1c1ec4c5781c6 0x1d4448c830c98b3)) (q (w 0x29cc1df862718b7 0xa545294c5d86ae 0x8b262fc5ab0b4a 0x25f4253471f8e3e) (w 0x2e8417d497d8a96 0x31864c2854a9743 0x1ad2631c49f07d1 0x1ad24b5c54b12d6))) (q (q (w 0x180c3614c658cf6 0x31a6385815c98cf 0x19b2616c5211859 0x13743384c6b8cba) (w 0x9fe02f827e98db 0xc32637c41b0231 0x31ce0768c718726 0x31d623c851f0a99)) (q (w 0x61607683930309 0x8ea5eccbd90551 0x80c1854c778d22 0x8141874c798722) (w 0xf7c1ee842298f7 0x31fe2ec869c98fb 0x2b7a640c539098d 0x17c42c94c8381da)))) (q (q (q (w 0x169410885a6990b 0x321e32e86af0423 0x166c644c46f0821 0x11b42628a088b37) (w 0x2bc0ab44c58096 0x198426b86709917 0x14342198508991b 0x1bc43d685da8a13)) (q (w 0x323e23e854c8a1b 0x1db43ef4c918356 0x23604680a09927 0xeb61d6824d075d) (w 0xebe1d3836d1669 0x1a8a180c6590601 0x325632b8b358bba 0x4ec070800b00e5))) (q (q (w 0x1a8a5adcb5b026e 0x189434d46158c2a 0x29643f286b6992f 0x198c2fd8b949933) (w 0x166e2cd86c09937 0x1ca64ec0450821 0x1234243800f0012 0x2d9e0218b66993f)) (q (w 0x1882650c5df0af5 0x194c4fa4ca38bbe 0x12d2653c4d9194b 0x266a4b4c54b12d2) (w 0x180c3e483d10c22 0x28d43ef4ca995c2 0xd74482867b146b 0x32b62f286a89957))))) (q (q (q (q (w 0x2c22657c3f90ed1 0x11b42084cb18b82 0x198424f84cd0996 0x32d62e086749967) (w 0x32de59f83a707a5 0x4f265cc0ff1211 0x15f265dc1370082 0x7bc2bc4cbd96ea)) (q (w 0x3fc59d4cbf8bc2 0x330e0658b3a9983 0x33162d282310b4d 0xeda663c5730af1) (w 0x15cc3ba4cc987fa 0x33362ec8ccb8b6e 0x12e2654c37b1951 0x194c58e4ccf87fa))) (q (q (w 0x152a669c65d19a3 0x15cc6624a47948e 0x19d266ac65f0b6e 0x25dc2c84cd789ba) (w 0x17744ae8b1c99b3 0x25dc2ca495d8ca6 0x337632e8aae99b7 0x25a266fc2b307a1)) (q (w 0xf0a670c5110932 0x338e1aa8be597ca 0xc2a271c4e3094d 0x12da672c1cb039a) (w 0xc544d44ce781e6 0xf4c19e86c899d3 0x25ec5eb4ceb87b2 0x194c2b9864e99db)))) (q (q (q (w 0x1984263841119df 0xb341734cf19172 0x3036606873e99e7 0x13bc67ac1070995) (w 0x33c267bc66109e2 0x13bc27884f30872 0x22f2678c2df05ba 0x24441a283530d4e)) (q (w 0x31c254877b0dce 0xf8426b86691012 0x13b42798cf107ba 0x62c0318ba899e3) (w 0x13cc1ee84a1104e 0x22ba250c4ed09de 0x1d9421385b30ae6 0x18c06384a90eee))) (q (q (w 0xf841ef86690c9e 0x128467a866107ba 0xc94191880910da 0xb7c16e8cf11126) (w 0x198427784f109e6 0x21b42508cf68cd3 0x220418f8809063a 0x2b545eb4cf18cd2)) (q (w 0x18c0d680ed0232 0x21b467884d31156 0xc7c18e88931012 0x19a633488810632) (w 0x335416e85ff03d9 0x41c268841119de 0x10e445a8847029a 0x198427784f109e6))))))))) (q (q (q (q (q (q (q (q (w 0xf6c26988ab0cd2 0x7b626b88090942 0x209c250c1a11751 0x22ac404806303da) (w 0x7b61ee84d309ae 0x41a5d2cba50229 0x13bc26580af0212 0x23025d4c4f10cc2)) (q (w 0xe4c1ab86c512c6 0x33c60e0856699df 0x53c19e818f19dd 0x53e27784f302b2) (w 0x53c41381b50acd 0x264445e8cf11126 0x27120a7c4ed09de 0x1fcc1a2847d0fa2))) (q (q (w 0x4f4011806b02e2 0x1292011c0d707ba 0xa941e0875312f6 0xf8401181b10fe6) (w 0x3174413402387ba 0x6744c888bd0046 0x602011c6610726 0x14843f38711074a)) (q (w 0x166c33a49c59246 0x254c440459b8cc2 0x1fcc41382cd00d6 0x1f7c0cd81910eda) (w 0x2304491867b138a 0x224c4c888bd0b36 0x20240a788ab0046 0x38c05783db1752)))) (q (q (q (w 0xf840f684cb098e 0x13c4279813f07c6 0x19a433084ed09de 0x209c0368a0c8047) (w 0x6241ed8191020e 0x2bc08341ed815e 0x8fc16087f28b37 0x1c324a9c04f00be)) (q (w 0x65c0c081190b42 0x254c07683a50a42 0x134420885bf0462 0x135c45588090b36) (w 0x13c421c813f09a6 0x21b4334866109de 0x7b44e2470d8046 0x202445e8cf11156))) (q (q (w 0x132c5d4899101c6 0x13bc278813f0e1a 0x21b4334866109da 0x264445e470d8046) (w 0x132c07181ed138a 0x13bc278813f09ae 0x8c43686690cc2 0x8fc3ad8aa683db)) (q (w 0x1284256804f0ef6 0x79a4a9c1ad0182 0x271444088bd06fa 0x52c1ed80ed143e) (w 0x16fc1188953104e 0x6b42cd84d10822 0x4fc1ee81ed1012 0x198427784f10872))))) (q (q (q (q (w 0xe54011886d0cd2 0x2ea20f6c70d1126 0x8c60f688ab09a6 0x2bc118814f1011) (w 0x7b445584d30996 0x19a433084ef09e2 0x19d42df8410829f 0x13c421c84d7098e)) (q (w 0x21b4334866109de 0x2ea440440238046 0x1c0c08a41ed8046 0x19a662484108463) (w 0x230433084ef0872 0x7b426988ab029e 0x53c2cd84d0829f 0x13bc27886610046))) (q (q (w 0x53e676877e8047 0xf7c1f081ed99ce 0x1c3616687dc89e3 0x21b24a9c1ad0229) (w 0x271618e811900c6 0x12ea553c0c70951 0x24da5d4c52b126e 0x21b262ec519072a)) (q (w 0x16ec2e388af1796 0x1e9c1f183df0b62 0xf841ef894c99df 0xf7c0a7894c99eb) (w 0x33de453894d87c2 0x17c466a40238046 0x14ac5c74cf98d76 0xf841ef80ff14f2)))) (q (q (q (w 0xf841ef8ce6971f 0x33f626c8cf099f7 0x32c53089d305cd 0x340630186c699ff) (w 0x25a2681c0db07b5 0x3fc682c51b0322 0x8e01188b89a0f 0x15a2684cce7114d)) (q (w 0xd5c4b14d0b891a 0x34360c481b5104e 0x3012687c91719e9 0x7cc17f4c058cc6) (w 0xc6c0f482f69a23 0x2dce3318b729a27 0x27ca5e8cbd10f0d 0xf8416683530f7e))) (q (q (w 0x22449749f387c6 0x34560da81508113 0x3fc1f083df1751 0xf7c5e884ba9753) (w 0x14dc3634bd187c2 0x2cc05784ca9a2f 0x241ed4d159a2a 0x346e2408d198026)) (q (w 0xb9a68ec8b50896 0x195c5b54b5996b2 0x348606582e69a3f 0x1332691c1b302a1) (w 0x9bc0fa4d258cce 0x34a61bb86a89a4f 0x2f2a695c2c313f5 0x346a696c3e307be)))))) (q (q (q (q (q (w 0x2b46814d1b890e 0x33ae67582f69a07 0x33ac19b836f02a5 0xc5417b4d2f916a) (w 0xdd43524d3183d2 0xc32699c6570d0a 0x17ac6994d358712 0x34de34289c69a67)) (q (w 0x3442405c80b0f0d 0x19441be8d1181ba 0x12944bd8aa89a73 0x674554c3dd07c2) (w 0x33bc3bb4d3b9126 0x34fe2e0866c9a7b 0x229c3bd874d0fb9 0xb3469f84d7094a))) (q (q (w 0x197432883dd07c2 0xdf418f8ba09a83 0x35063288d411102 0x350e06380ed1749) (w 0x20240d68d391102 0xf7469d88c11a82 0x350a69dc1511126 0x19e43df4d4187ba)) (q (w 0x1a9c6a1c3e307c2 0x1dc43738911068a 0xf8406384a90ef6 0x3516166865107ba) (w 0x351e353868902ad 0x8c45c8d3b07b5 0x19442808d469a77 0x34742b5492d925a)))) (q (q (q (w 0x22ac49681509a3b 0x24b645c80231a76 0x8c496833f02ad 0x3740b28cea925b) (w 0x191c16e89bf0632 0x2e8216ec3770ca2 0xcf40ab4ba18632 0x351c1bb816507a6)) (q (w 0x12a2675c3770ca2 0xf840638d430ee2 0x20245b582cd07ba 0x2e844408ceb064a) (w 0x8c45a837705ba 0x22e449683db0ca2 0x24b63288b6a85bb 0xb740aa83370682))) (q (q (w 0x133216ec8b90046 0x4da675c4cb08da 0x34ee19284d90382 0x152a6a1c0c715ad) (w 0xe4c6a3c0ed126a 0xc7c4404d49835a 0x353618f82fa9a97 0x5726a7c0c115ad)) (q (w 0xb9a383c2e70e0e 0x32c6a8c7bf0e6e 0xf8c1f082cd06a2 0x35342cf88089aa7) (w 0x19441ef8d531102 0x123426c856c9aa7 0x6640ca87f31012 0x3fc2958bd10312))))) (q (q (q (q (w 0x4fc6a988270a02 0x2f461ca80ad0162 0x14cc00989d102a5 0x2f4445384d30996) (w 0x2f4605780b3116a 0x132c266846d0a7d 0x604076880909ae 0x1ae445387e70e22)) (q (w 0x22ac46085211752 0xe545e888ab033a 0x230405780b3027e 0x2f4618c82fa9753) (w 0x323245fc2cd117d 0x1db43a24d53864a 0xf846a98809117e 0x3556166865107c6))) (q (q (w 0x1e1c6abc74d127d 0x229c07f852b0976 0x2f4444083a51aaa 0x1a144608ba91126) (w 0x24b431d86790d12 0x2b432883e107be 0xddc0a940b18162 0x2d625d4c337125b)) (q (w 0x35561ee83e10196 0x1f743a58a5919e9 0x54c1be8881059a 0x32ca67ac893066e) (w 0x135c328866d0b76 0x33d445380af0cc2 0x2e8a5d4c0b11752 0x1cfa659c75312f6)))) (q (q (q (w 0x65448881810e1e 0xdf4440839301da 0x4fc265850f02a6 0xcdc1a280af0166) (w 0x35144404cf58cc2 0x1dea0b3c37d02ce 0x209c0608ba318d2 0x134c455819d02ce)) (q (w 0xd1409f83dd19ea 0x167e2cf882682cf 0x1b9c488888106fa 0xd141ef8cfb0f0e) (w 0x224a0b3c167114e 0x2ea44048167125a 0x8c16e80b1066e 0x2fc38340b19172))) (q (q (w 0x8fa0b3c2cd06ba 0x31ac46042dd858a 0x24b62d98d2c8e0f 0x19e45d4c2cd0f7d) (w 0x21b44ef86c11102 0x1ddc4f48cef125a 0x101c5eb88af0ee2 0xf8429d84d108de)) (q (w 0x2f5a634c66107c6 0x31a44608a4b9496 0x33d649188c098d3 0x18043634d45922a) (w 0x2bc26b81069ab3 0x22f445588b918d2 0xcf436541078162 0x198401181570682))))))) (q (q (q (q (q (q (w 0x11bc67a80af1172 0x251c0838d45098a 0x22ac6348bd70ee2 0x41e45c80b1117a) (w 0x13163b682cd1101 0x24aa365cc5b077d 0x209a62dc53b0c02 0x2e8444983571a22)) (q (w 0xb3434c8881068a 0x1dc44ed87bf0fae 0x316c460867b17ae 0x18dc326849f07d2) (w 0xf8c1f08847020e 0x229c05888bd1172 0x2cc33484d0820f 0xd0419e86c48167))) (q (q (w 0x322c05946698cc2 0x248c460866902ae 0x1dc44a388a70cc2 0x2ce45e88ab17ae) (w 0x202426b8325026d 0x6240ce81971126 0x55c645854b015a 0x19a65eb897b0f26)) (q (w 0x1b0c33a861307a1 0x2e8626b8661064a 0x2e944ef80c71101 0x16440ff85b110da) (w 0x65c2fd88af0b32 0x1b0c40485f101da 0xcf450a88931742 0x14fc33483370682)))) (q (q (q (w 0x19841f183dd07be 0x25ec3c9877113d2 0x2cc28788ab17ae 0xa941e040b3914e) (w 0x22040ff8b028683 0xc9418f886d1126 0x19546a64669864e 0x2bce1a98af29607)) (q (w 0x22e401181070165 0xc9c66840b38162 0x2ce4a680b2820f 0x2e6a4a6c8b51a35) (w 0x6d40a98249067a 0x1364423894d0ad6 0xcf429a8cf6867b 0x241c1668c92867b))) (q (q (w 0x2bc09b831f1102 0x13641f183e1015a 0x1efc5c44b9b8cf6 0xcdc5818881059a) (w 0xf6c0ab80d7067e 0xf8c1ee83e11736 0x23e25c4c1b50cf6 0xb341ae87bf0ea2)) (q (w 0x2c0c69d88811126 0xcfc19b80ad015e 0x2e24413815302a2 0x2b633d83e307c2) (w 0x2b446043378a1e 0x2202056c8bd067a 0x2e2633d831f13e6 0x2d2a4f9c67b13e5))))) (q (q (q (q (w 0x2bc64583db067e 0x229c68a8d03026e 0x27cc44086550a56 0x2be19b84d91712) (w 0x2f5c4408ba90ee1 0x224c19286710caa 0x230433d80ad015e 0x22f41f183e1067a)) (q (w 0x347467e40ad89b2 0x224a057c4d90382 0x229c19b80af171e 0x2b432e86611182) (w 0xc9433a40ad917a 0x297449f40af89b2 0xf7c29a88a70726 0x28ca19bc50f07c2))) (q (q (w 0xcdc460867b1926 0xb341f183e10a1e 0x22e401180ac867b 0x1db2056c0b30162) (w 0xc64262433f859a 0x1e9c3f18a331126 0x19ec1f183e10f46 0x220419e8892898b)) (q (w 0x34b4436831d0646 0x224a262c50f098a 0x28cc44080b71a5e 0x25ec3f282cd0952) (w 0x12cc3bf8a590eda 0x19d42698559114e 0xf841ef85c1098a 0x143c33d83e307ba)))) (q (q (q (w 0xb3452c862e898b 0x1954453888114e2 0xf7c5a28b2b09a6 0x27123f1c3e307c2) (w 0xb342138881021e 0x25ec3b687650952 0x1e1c3bf87830e06 0x134c45384b301e6)) (q (w 0xf8c1ee83e107be 0x16ec3f18a6b0cf6 0x143c26288af0cbe 0x7b4453410f8cf6) (w 0x7b61f083df09a6 0x21b469680630f41 0x19d45a285c7115e 0x13161ee83df03da))) (q (q (w 0x197c3f1c5bb0cd9 0x29761ab8aee93e7 0x59c44083191126 0x15940c48165104e) (w 0x7b40b2c13f0ad6 0x43e4a6810f098a 0x34220b3c0f30975 0x8c08744c589a6)) (q (w 0x2b440480b31172 0x1312087c0b1117a 0x59a262c3e107be 0x22fa0b3c3e107be) (w 0x1e243a68b4b874a 0x19ec1f183e1059a 0x19b433088a68f13 0x34ba5c4c4c502ce)))))) (q (q (q (q (q (w 0x19d42ac84a9016e 0x1f9451988930632 0x2e243bf8a5912f6 0x143c3c488810caa) (w 0x15662d883dd07c2 0xf8c1f082cd0c5d 0x25340b2462f8cf6 0x43c0a784c50ab2)) (q (w 0x202401180b1117a 0x19d445c80b3015a 0x43c0a784c50b62 0x22e405980ad1012) (w 0x2c62cd8b8a8047 0x2c4453896f19f5 0xf843368637018e 0x1974056880907ba))) (q (q (w 0x22e405980231182 0x33ec063896e8163 0xf741f084d3114e 0x43c2e080b0821f) (w 0x2cc05688091102 0x296467340b19172 0x65408c45598f52 0x224c03187030b37)) (q (w 0x131443683190f0e 0x197433689df0cde 0x34b2262c0f30caa 0x16dc43688af0ab2) (w 0xf7c26285b10b8a 0x134c69f44c587c2 0x2c432a84c5114e 0x202401188c10cba)))) (q (q (q (w 0x8e45c80b3015a 0x34b40ff8c210f55 0x16ec45740ad8b62 0x131c02584ca8163) (w 0x121c240800e8097 0x2f5a059c8b502ca 0x34b405841659a7a 0x109c3af80b193d2)) (q (w 0x156620484c8898b 0x2e261c9819d0781 0x202444981ad1551 0x134c26b83231156) (w 0x1944330866d0cde 0x224c0d68d409553 0xc8c44088ab1012 0x19bc4ef84d309ae))) (q (q (w 0x2e6e32886610cda 0x18c2d987a11259 0x21b433684d71012 0xf741ef86511736) (w 0x24425cdc6610f43 0xc8c440889306a6 0x1dec373866f13be 0x1dc44f4892d10da)) (q (w 0x20243298ba197ae 0x308633084d71753 0x12740598a4b1155 0x19cc38386610096) (w 0x3084330804b0c6e 0x19a2059cb9b117a 0x21b449687ab0e9a 0x19cc0598809064e))))) (q (q (q (q (w 0x22f4610804b0c6e 0x27fa059c6611736 0xd4c45586690726 0x2c243398881067a) (w 0x1d2a334c66109ae 0x6061c981810e1e 0x143c0768c83032a 0x2024329866893ff)) (q (w 0x31ca334c1ff13fe 0x22ac0d680ed0302 0x60628782cd067a 0x60444086551741) (w 0x58c07041818cc2 0xc9c03481390276 0x202408284d71612 0x4fc334886d0302))) (q (q (w 0x2cc33080030016 0x18dc02284cc827f 0xc9469186730276 0x1984005810509ae) (w 0x198409f88931752 0x19b2059c0b309de 0x22f209fc6510cc2 0x198401180b30f42)) (q (w 0x27441fa40b382ca 0x209c1078775148a 0x12845bf85730bba 0x2304554886d00c6) (w 0xf7445a88471892 0x134c455840d0006 0x198433684d71012 0x29144e841638ca2)))) (q (q (q (w 0x83c2398155001e 0x211c2d585a50efa 0x15cc277800b116a 0x19b40b184bd081a) (w 0x27120aac6510cc2 0x10944408545060a 0x1d9431786b50d6e 0x276c38189470f7e)) (q (w 0x18c3bd87710eee 0x22ac404867b17ae 0x17ec26984d71182 0x1694336866f0be2) (w 0x83443685730ca6 0xf8c1ee83e107be 0x55445e840d0cc2 0x1984269866c82ab))) (q (q (w 0x10340aa8b2c82c7 0x6064ef888082ab 0x15f2107cced0ec1 0x22ba277c9cb07ea) (w 0x8c0b280b302aa 0x2ce02484cc8047 0x31220aac4870ad9 0x33bc5a741658cbe)) (q (w 0x2022334c3e107be 0x1b8445584d9021e 0x19543288881117a 0x13c4404410f87be) (w 0xe5467c44f189b2 0x19bc3f283251126 0x93c26e866914b2 0x197c1ef85430a32)))))))) (q (q (q (q (q (q (q (w 0x43e4538583021e 0x229c08784f11155 0xf741f08aa6821f 0x19a62fd8c8689e3) (w 0x17ec66a46e18c6a 0x211e17985788f43 0x167c44949ff8d4a 0xc7c18c89c71012)) (q (w 0xf7c33686750c76 0x17c08c459f8ca2 0x2a9e32a8bd09497 0x33da554c74d140d) (w 0x7fc4e140238046 0x2e6e28c8a32969f 0x22e25d4c35d05cd 0x191402540238046))) (q (q (w 0x2e3c45e4bd18c76 0x2ea61668ba8971f 0xefa610c36f1a61 0x316e1c98c49832a) (w 0x2532634c37119d1 0x127c05a494d801e 0x322e08180d305b2 0x3462649c5350ac9)) (q (w 0xa441eb4cf5801e 0x310a67cc2af0472 0x22d44a64c438bba 0x22d467a494d8902) (w 0x33d6146861c916b 0x14cc2acc1050ab1 0x34262b9857c9a07 0x34461ee83e116b1)))) (q (q (q (w 0x345629785331169 0x3466298868b09e9 0x209c68dc35d1aa9 0x13f427f88bd1a3b) (w 0x3fc508885a9a47 0x28461a88a7490b7 0x7044538b911125 0x27d4460856b136e)) (q (w 0x2e4645e8655063e 0x220468dc2cd1a35 0x13fc45e88271722 0x19d25c8c56509fa) (w 0x346c45e4d2d8b8e 0x229c0a784b29a37 0x220432a831f136e 0x13f427f88271a36))) (q (q (w 0x2e4428783e107be 0x10bc4db85409a5f 0xc7c32a89f50866 0x280c1dd4d3b9722) (w 0x26dc193886d054a 0xcdc45e85410ca2 0x209c1c98351067a 0x6fc0da88930fe6)) (q (w 0xb342b681890382 0x2e446978d3b1102 0x19b219ec433085e 0x202a501c6610b8e) (w 0x2e46166816701e6 0x229c4db8a030651 0xcdc46083951722 0x22e440482df0766))))) (q (q (q (q (w 0x17408843378a1e 0x26dc191886d117e 0x2e44453411181da 0x257a088c50f0222) (w 0xe9446089f5079a 0x1fcc41380bf0222 0xcdc44981c30376 0x13f42b2856d0312)) (q (w 0x22e419e88090ca2 0x53e0a781668223 0x1e244608535114e 0x348c2b288bd0a1e) (w 0xcf440482cd0222 0x27d42a041119172 0x10bc32a8319136e 0x53c40443378866))) (q (q (w 0x16c4058414f867a 0x2c437c89c48163 0xc74076819510da 0x229c33089b70cda) (w 0x202419b8893029e 0x2c62878655067a 0x53e2dd892d115d 0x26dc336831d10da)) (q (w 0x27a467d88a70cc2 0x3042558771122e 0x2c42b284ff104e 0x202408888810caa) (w 0x22e41ee83e1067a 0x6d40dd83288163 0xcde27c8d1c8223 0x29aa19ec3a50d79)))) (q (q (q (w 0x23021e6c65f0b76 0xf7c298854190b6 0x15023c4c50f07c2 0xf7c3c488b50a6e) (w 0x3454453850f07c2 0x53c1ca87068a83 0x1e0c3a687a70622 0x7fc07981670f0e)) (q (w 0xc6443688091126 0x220432a831d063e 0x143c68a88a70a82 0x229c2cf8b8e82cf) (w 0x2b463581631182 0xc6443688091126 0x2b632a831d063e 0x2fc02e8acb1821))) (q (q (w 0x7fc0e188270fe6 0x62443683290222 0x4464048881059a 0xb9c32883531179) (w 0x1dec45386e702c6 0x224c06384ab15ae 0xf7c40481110646 0x62445c83dd07c2)) (q (w 0x3552088c881059a 0x6d4449882706a2 0xb3445c8111064a 0x15ac05685c11102) (w 0x2c41e688af02ce 0x2b645c8cb51172 0x2b423b820f0849 0x2c603183df07ba)))))) (q (q (q (q (q (w 0x19b2088c49d0095 0x1d7c63e41678b62 0x346c6a5420f9a1e 0x12ae27c88270ce2) (w 0x23041ca8d0d0acd 0x33f444980231a32 0x83c45345419172 0x59c2558541093a)) (q (w 0x11dc45c80b11012 0x2b44a68693015a 0x24b467687a28163 0x59e45c865f115e) (w 0x2204107c2cd066d 0x18cc31b865509ea 0x8c4a681670162 0x2532058c0ad1172))) (q (q (w 0x1a1c30a416789ee 0x2b43368167129a 0x22e405888bd0ca2 0x8c27a894c866f) (w 0xcdc31d863f02ce 0x2c605680b1117a 0x22bc32f814f0cd9 0x1d343d3831103fe)) (q (w 0xe9425d87870f06 0x2204460865501fe 0x229c45a87890a62 0x2c42878d1508ce) (w 0x2b445c83e107be 0xc743c488808163 0x3454453814f9a5a 0x13d410788bc82cf)))) (q (q (q (w 0x18cc31b86511102 0x8c2e3866d13be 0x16fc339420f9172 0x22e40b3820e866f) (w 0x2b44a680b110da 0x220433d85e682cf 0x13e418e88bd104e 0x171c27a867509ee)) (q (w 0x21b40568023129a 0x230431f863b0162 0x8e45c81670cba 0x8c233814f1169) (w 0x21b40b38661114e 0x121c05688b90162 0x7b44044023815a 0x8e45c802309b2))) (q (q (w 0xb92056c3271919 0x25b435d40b186a6 0x59e3428d1e829f 0x29aa0f6c3251969) (w 0x2d3c457420f8b82 0x83c32e865f1182 0x224c01188ab07be 0x19d4193886d03da)) (q (w 0x198453541ed8b82 0x7b62e081ed114e 0x7b60f684d719ed 0x13c426e89751101) (w 0x21c05144ab9012 0x12bc25544bb8916 0x1e0c677877f12f6 0x8c0f6880919f6))))) (q (q (q (q (w 0x17ec08788c08957 0x197c66a86530cda 0x12ac436892d115e 0x33ec3c187a719de) (w 0x22ac0f68809095e 0xc64337410f8046 0x347c45e44ab8caa 0xd143df862f0cf2)) (q (w 0x13c4688877113b6 0xf8c1f082cd018e 0x167e1be89b28a83 0xd141be89631179) (w 0x251c5888cd48c2b 0x19ec5d08771115e 0x22ac0f6880917ae 0x43c45386610046))) (q (q (w 0x15dc69c83f48c5f 0x313c68f86430c8e 0x185431788bd0bba 0x12ac4498395035a) (w 0x19842a088810caa 0x43c45384a1104e 0x18c01188ab07ba 0x347a2a0c1ed1012)) (q (w 0x22ba30ac68506fa 0x1dc44f4892d0f42 0x230401188ab17ae 0x16c426245418a82) (w 0xf741ef80630a82 0x602262c1ed1012 0xf62278c5c709e2 0x6240d688930646)))) (q (q (q (w 0x244406383450236 0xb143bd86e70e06 0x1d94212847d0fe6 0x229c33084f10eee) (w 0xf740f68809021e 0x21b401188ab07be 0x21b42e38181098a 0x43c4538661098a)) (q (w 0x6062e389de8047 0xc8c0fb8c831125 0x26b40ec82410476 0x1fcc16281811102) (w 0x1b9c011804f00be 0x171c278877b0e9a 0x229c33084c510da 0x22e40f68809021e))) (q (q (w 0x188423486188047 0x22cc4228bd8821f 0x7b60ec857a8303 0xefa262c6050c31) (w 0x180430f44f1834e 0x18be0ce83be8a83 0x15ea31fc49d0995 0x195c4c047078bc2)) (q (w 0x1e2629584b28ebf 0x1e8632b86851669 0x19ba3f9c6510cdd 0x10cc29f46e18dc2) (w 0x209e2dd87f29013 0x196c0f480d305f9 0x216e29b8c12908b 0x15e2136c26d03e9))))))) (q (q (q (q (q (q (w 0x3cc4c748a78bc2 0x22ce0638928915f 0x318a45ac93b061d 0x199c26484cb081a) (w 0xe2c0528740917f 0x1d061858c79061e 0x23060f482d705f1 0x8fa496c2ad134d)) (q (w 0x16924a6c20b055e 0x198c2d649638cc6 0x1a24528496d8bf6 0xfd422886a31366) (w 0x15dc2bc82950062 0x15cc59685dd0b4a 0x25d62dd865f0ca2 0x9ac4c0c03103e9))) (q (q (w 0x1a8c32185790eea 0x25aa4d3c5dd1366 0x33436d496b8cf6 0x4c3de49c5817a) (w 0x205640a8009001e 0x2464079893b0619 0xcd41284a03922e 0x294635386a304e6)) (q (w 0x2b2e0168025046d 0x2c46332849d1901 0x2cd633d835d0d31 0x15325c7c72f1831) (w 0x97c34e454d8336 0x24944e6835b05ca 0x2e4628d890884bf 0x219442983fd1385)))) (q (q (q (w 0x270e0e5865d0cbe 0x1ffc52c849319cd 0x281c1fe84d90e96 0x270c4328853109e) (w 0x7340e5865d0cbe 0x7240e680b09743 0x1d2c52c89088163 0x2f6649f80ff17af)) (q (w 0x2c2608c5fb10a5 0x262641e83531312 0x304e0588c610e7d 0x452627c5bb0955) (w 0x2acc2ca4c299852 0x18c1fe890e9567 0x72c1fe8594921f 0x13644fa4c61839e))) (q (q (w 0x26564ca84b498c7 0x331a63ec5e31335 0x14d45574c818bba 0x1e9c2c94ced8cca) (w 0x16c46304cef8e92 0x33ee65a885c99ef 0x33ee67d831f10b9 0x33ee67d84d910b9)) (q (w 0x33f618780f31095 0x124c1c483fd160d 0x214c2af80f307a6 0x197c33a89bf1096) (w 0x12ac18c863b0cc2 0x19640e681cb06e2 0x26fe42e8cfb0ffe 0x19d43378ba11095))))) (q (q (q (q (w 0x7cc1fa4d0d936e 0x17742bc857709fa 0x16cc42985731366 0x2104686831d1072) (w 0x217432c85b1137e 0x16cc64088529a1f 0xc7441c8d0f05e6 0x16c44df88411a1a)) (q (w 0x28b2640c85d0cb2 0x1a144e3881d033e 0x24643808a0710ca 0x72c115871b0e46) (w 0x20e464081c9039a 0x33ec3ff8d0d063a 0x217432c89bf1082 0x343418e883900c6))) (q (q (w 0x1ffc32c89bf1082 0x320a4dfc85d19f6 0x8ac38d8a2d9232 0x7240e58c8100c6) (w 0xc3a687ccfb0ffe 0x26dc67e4d1181e6 0x246468788410632 0x72c031822b0e36)) (q (w 0x1ffc32c81c9039a 0x3206640885d19f6 0x26fc64085c51071 0x171466b49bf90ba) (w 0x33ee2e3866e9903 0x17b2545ca8b0969 0x171c4ef863d03d2 0x29641274cfd8cb2)))) (q (q (q (w 0x16cc1fe8c610f52 0x197c432884b10a6 0x1ea6337865d0cc2 0x2c2a687c1ef13f1) (w 0x21040d681cb00c6 0x1ea418f87ff0632 0x26fc4278cfd1072 0x3fc18747a98cb2)) (q (w 0x1ea62e087a8937f 0x17ec68ac66315c1 0x1ea63d4885c9a33 0x339268dc3711a3d) (w 0xc7c6464d1d8712 0x16ec0b14c8d8caa 0x2df2697c6551a47 0x1654071886507ee))) (q (q (w 0x24644f4830f140e 0x34e60e781cd0396 0x16c469c871b17e9 0x134c69788530cda) (w 0x198432a81c90396 0xc64420831d1072 0x1b1a5fac31f0ffe 0xe2443285f10a1e)) (q (w 0x339450385930a96 0x1c8c48c89e9130a 0x72c0318be30e36 0xc7441c81cf039a) (w 0x21045fa884f035a 0x16cc18f87ff0632 0x1ada391c31d1072 0x19ec5038395144a)))))) (q (q (q (q (q (w 0x1ea443081cd0396 0x34bc2fd88649a5f 0x1c8c4298cd50be2 0xc644208bf5109e) (w 0x2fd622983f48e47 0x2a62697c9e90b25 0x195458e4a99816e 0x339a391c7230cc2)) (q (w 0x19ec249876d0efe 0x19bc3ff865d10ca 0x21840e781cd015e 0x2cac42983fd0f52) (w 0x34e6391884b0caa 0x1ffc69dc1c107ad 0x2ed41c48063053a 0x1d343928ce517c6))) (q (q (w 0x171c63088390f56 0x2cac4298d390b62 0x2f8e391884b0caa 0x13644fa8a0710c9) (w 0x210432a81cd0396 0x34443ff4d3997c6 0x212c0e681cb1a72 0x33dc4294d398e46)) (q (w 0x1d243d38d0d0b76 0x19545f188411a72 0x1db25f1c7231096 0x33de0e781cd0926) (w 0x1d143d488610cf6 0xc7c3ff80f3061e 0x72c5f187231096 0x30443604d0d839a)))) (q (q (q (w 0x143c673867907fa 0x1974484849319ee 0x29643a28d0d10ca 0x1ffc079830f0e96) (w 0x2f8c391884b063e 0x26fa5f1c1cd0396 0x212c4dfc1cd0396 0x31843d5874d0e46)) (q (w 0x1c8c42585bb10a6 0x72c6884c118b62 0x42426e4d0d839a 0x33dc3bf8a709a23) (w 0x214c33d851907fa 0x19bc32e865f10ca 0x19543d488610632 0x212c5f1884f1822))) (q (q (w 0x33244294d398e46 0x19bc32e865f10ca 0x3044391884b0caa 0x2f8c4278d391082) (w 0x1ea618f87a910c2 0x46403189df1071 0x6b43a589c30e02 0x1ea43ff80f31a1a)) (q (w 0x213c6088d391082 0x1c8e391884b17c6 0x21723d4cc850d8d 0x11f42a747238e46) (w 0x196c1b088c09387 0x2c9455b4be3862a 0x2822592ccb7167e 0x32162d38c1188de))))) (q (q (q (w 0x210465bc32519a1 0x2734391883d0162 0x19ec432865d0e8a 0x26fc3a28cf710ba) (w 0x332626c8674937f 0x7244d689791a19 0x1ffc67bc723107a 0x6cc1e949bf937e)) (q (w 0x34e62e0885c9a1b 0x214c69ec3fd15b1 0x19bc32e865f10ca 0x124c0e681cb1a72) (w 0x26fc430885d0ca2 0x217467b87ff064a 0x2ed41da82e49a73 0x1d3439286e719ca))) (w 0x7342d98c610f56 0xed6391883d0392 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,67),(30,13208337187768711176199),(37,9076798002144061571207),(68,544759511306622050728527675525),(70,7674638256168252801039),(85,130869245464505973024653331),(86,1121530462063632537),(87,1121523865665151129),(88,1387177409069359139),(89,74356907868128918665224327),(114,1261025489527668755),(131,136905707823257),(135,129757943029936),(136,9076798003793396162695),(137,3025410157021814226952),(159,1139547610493419735),(167,38387453493361538668937248),(170,1013430876934611104),(177,1121530463204942039),(178,1148554809681100897),(179,17114833084),(192,20251647521559262446026768),(193,389329884951174371177439045442866107351058),(194,10551960984263111942158),(234,1098981675520925859),(239,1315075283132653572),(240,1315079681447600132),(243,6936804533563372576901),(246,129757942939685),(250,810742502202318980),(253,17614360195764927671581866039235985412),(259,10847144907794660253702),(263,16712122584),(264,75264709141079201391853694),(265,126455112851590),(266,126455515504774),(280,1950076232515371028),(290,14499618255385133416482),(293,8781695134059420057773),(295,1540300898059345990),(303,1878069767647412269),(308,626471412987466033258678304930),(310,810740302977540228),(318,170427591024662),(319,12101532540045589946385),(327,9408965512751396298927),(341,11216408561937858002960),(366,8560118005452541927560),(368,136905708339384),(379,846777897163456660),(384,76471679362599595298521236),(387,15237560097920201842711),(411,75264709168100248393285801),(414,1720444884832075870),(415,1878068121400131637),(416,11806208975237504303121),(445,77078356106882335416688802),(449,9298023808193998979227),(467,9408893426020367302818),(469,9408979023552426016954),(470,17047224511),(471,5172593863207279797479064707793044),(474,463918594737381411),(475,4686035998007800414273),(486,16711999704),(493,80273342496835),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(506,13691822212),(519,1099005867595505828),(520,126457663250566),(534,15053020595190753755202),(536,923326993851793540),(539,932334193106534532),(541,986377388634980484),(542,119860593524899),(544,1711554783766782029),(550,130857454641328),(559,115465402853049207104331808),(592,436886549196644360),(593,119861130453138),(597,1121531562716307637),(605,7563957791726800871560),(610,1062977069301235887),(612,999917878962077846),(615,11363464594523139842073),(625,186923352809492),(626,15827855906080488570906),(631,9335151507164628287620),(632,11806353092076257116189),(644,138553499295900),(646,32947139636547732040417314),(649,119688342092277903713206338),(672,1148545462288638128),(678,1585320401457250321),(684,8191327264457945718919),(696,224307217981506),(698,9335174016364122144949),(701,129757942939812),(704,421971238626495623837598853285389619216388),(717,1261043631469543432),(718,1062976519612530855),(719,139102986346653),(720,3449113),(721,11806479192864883712025),(745,1139542110049312935),(747,1144052860663316666),(749,200118431744044),(755,68727664451613),(758,1139544861714432164),(759,1148555905367113890),(763,1648378493358686254),(764,1648386740299874350),(775,1144045712428351662),(778,140204712566941),(791,1441205211435089980),(799,9076798003793396162710),(820,1148554809748283618),(826,136904768684216),(827,9187523502578430640168),(831,208915598417979),(833,1720444884026376251),(839,74357940935341591244529842),(840,126456656355462),(852,139104060407996),(854,1540284404713701401),(867,140203706269886),(868,1053947328648847525),(869,2398355985747843219478),(870,14351864145614343290884),(871,170432825442329),(872,126033542186047456325828627),(873,22817570867),(874,14647012050793696116740),(875,227053312294950),(876,14942159955973048942596),(877,15089733908562725355524),(878,7748447747163028619411),(879,27985068052),(880,9408961009154587943096),(881,463922444504473622),(882,369312763308326932),(883,3547445),(884,1544788004340932633),(887,3481873),(888,14352044302795457003554),(889,14942340130748496445506),(891,3252501),(894,1445673074249859080),(896,3514649),(897,3547417),(899,127556503576740),(900,3514653),(901,3547421),(902,170430141308981),(903,3514655),(904,3547423),(906,3252517),(911,13023869716791220813832),(912,3481897),(913,1482787),(914,3547433),(915,15237560095721782919194),(916,15385134048311459332122),(917,14610298719827390726178),(918,14905446625006743552034),(919,15089914065743839068194),(924,2531609),(925,360326457660178440),(928,3456759802610970310558495980307796089800540164),(929,2548009),(931,3210102802481169088534),(934,3547447),(941,3547457),(942,218259904028738),(943,139103792021700),(945,3449161),(946,3481929),(947,3579091724402914983968),(948,14610298737421724516418),(949,80273342496875),(950,1878068121400131634),(953,2810165),(954,1121526065158439108),(956,562995037425016861),(958,9076897086833086128283),(960,193520556818509),(962,257522661221316976362240917526),(964,1540300897388216390),(965,756685010740740136),(966,864771401797632064),(967,1134987379439861884),(971,235851753979921),(972,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(976,17114833116),(978,3449191),(979,3481959),(980,886442145340542819275419435046),(986,208915733127228),(990,684627416702812184),(991,1860053722890649650),(992,1008886589873487968),(993,810728206269186100),(994,1139511872942645421),(995,572024229395562561),(996,9335106449725394895010),(997,1134992872366907445),(998,419245489656327939787882393942537349005318),(1000,229256563556412),(1001,136354073264332),(1005,257506036793998641153001570312),(1006,170430141308978),(1009,1121531563521925336),(1017,1139547611433074872),(1028,1144037465621381325),(1029,188570405322774),(1034,981897982155882520),(1043,1139547611433066680),(1044,210560637878294),(1058,6789217068525546578067),(1059,73753182904654541614424245),(1060,76169411014207791055470740),(1066,130857454805197),(1069,1148557009711014095),(1079,1035926876180766772),(1089,983027757818548724375484547076),(1098,810733703222796349),(1107,1099005867595243684),(1108,1013431976714764495),(1110,1148541614803321039),(1111,833213764114645015),(1112,391848905736101908),(1113,1261055727976579097),(1114,12618969113984703447062),(1115,572008835561537558),(1117,136349240836228),(1119,69823657410009289765077124),(1120,9002857887516893552809),(1121,9408708773486836179104),(1125,981902380337037398),(1142,1387137825643986969),(1144,1144034165945630846),(1148,175926223011869),(1149,1540287703718486098),(1150,12618036870511105556559),(1151,70730683680981960566825122),(1152,3579028655863706583048),(1153,3579091706258489769992),(1154,1720444885033271358),(1155,210015244755038),(1156,188022797295638),(1157,1711554783767003204),(1158,4685909895567288565780),(1159,463924093771915289),(1160,169328817643545),(1161,9002880402216092672153),(1162,9408812373322977894598),(1163,3383639),(1164,3383607),(1165,2547993),(1166,154485544861718),(1167,2287634973514098982932),(1168,279252316102795286),(1169,210015244755041),(1170,3416445),(1171,4612235510914549776416),(1172,1261055726567235604),(1173,140203706269907),(1174,8633945523490613698722),(1175,66498963579883003948712076),(1176,2810137),(1177,28412966863725374375903249),(1178,1589840493758890006),(1179,1544804497485185046),(1180,9150274186628532019249),(1181,1540282755446104086),(1182,170428463489046),(1183,170430141284405),(1184,1148557009912430812),(1185,22817726484),(1186,9408839395470833500310),(1187,3383679),(1188,3137917),(1189,572025877991792700),(1190,8560329682881969725576),(1191,22951944262),(1192,8523538494),(1193,10330613566177009647636),(1194,101715093749800),(1195,8707854093673433104436),(1196,130304208502836),(1197,16443154556),(1198,139104932823224),(1199,1148557009576755388),(1200,23019012164),(1201,9408911461862038323398),(1202,1148557007965921461),(1203,274854729019115366590001463342),(1204,3579091736498884837398),(1205,4686036005155297280032),(1206,1148545463832068262),(1207,188571747647508),(1208,101716973527080),(1209,4612235486722340978717),(1210,9335174026262612590754),(1211,2941271),(1212,2548021),(1213,3416405),(1214,436900846404632596),(1215,128105990062120),(1216,887308094182588581),(1217,1544788004810915872),(1218,3514721),(1219,176478126473248),(1220,6641390852227148832800),(1221,11400380605617169367072),(1222,1878030185027371028),(1223,101709120864280),(1224,1139547611432943800),(1225,3449173),(1226,115465033918161135642271766),(1227,1535780805556174880),(1228,101715093651496),(1229,1148557009576886460),(1230,1720444884831944769),(1231,3137857),(1232,2398355979149968146454),(1233,160950945671151468505186172948),(1234,9113790554088039424148),(1235,76473745668179869849518248),(1236,869298094524932256),(1237,10330361346455935041553),(1238,169328347742233),(1239,136905774579798),(1240,136905640345652),(1241,16980345020),(1242,2150158270771006118241827568320546),(1243,1121530462735098040),(1244,16980549684),(1245,9002857885867424587923),(1246,869299194305118377),(1247,8389320739),(1248,1139548159443738805),(1249,193520556310545),(1250,15089733919009159684102),(1251,1139548159779184797),(1252,68723503702036),(1253,1139538264241840292),(1254,3416373),(1255,139102986543292),(1256,139101979771037),(1257,2793781),(1258,3025572302003441532948),(1259,436893148883714068),(1260,1878038432035807252),(1261,3514709),(1262,1148554810553598136),(1263,1121531562716209321),(1264,6641553030194527731764),(1265,7895931627206777421888),(1266,725165861937872960),(1267,1044936279962443912),(1268,3383655),(1269,572010485097414688),(1270,139104194724048),(1271,9335065933273479381197),(1272,139104194724016),(1273,136905574113496),(1274,1148554810553467064),(1275,1139548160517701811),(1276,1139538264241578148),(1277,9334921797191997825177),(1278,68723033915421),(1279,626473226745202418463213559989),(1280,227052506890262),(1281,1860038328989499417),(1282,4686035980413802266662),(1283,1396185707835703334),(1284,117661570228358),(1285,4685765761686709780512),(1286,65288783381671362859958405),(1287,2109531549725444853037173026586632),(1288,19647332203721134262427668),(1289,1387154318989631508),(1290,193520556818497),(1291,3137879),(1292,1121530463204991192),(1293,1441221704109391904),(1294,8781695128560922337447),(1295,69822545395737),(1296,1148557009711120606),(1297,3449143),(1298,3137847),(1299,4686022485557972975654),(1300,1135011022027219100),(1301,262468376417292007190525165572),(1302,227053513523225),(1303,9335106447525834768546),(1304,3449129),(1305,1720444885033271361),(1306,210564866326588),(1307,4612235510913610252320),(1308,169328817643556),(1309,12618144956902162448454),(1310,2793801),(1311,572025878662758438),(1312,1540300898461999129),(1313,170428463489062),(1314,9335106447525364908189),(1315,4686022487209387999264),(1316,11843278096073809510436),(1317,1261025489527685137),(1318,209465488941153),(1319,572010482547007513),(1320,626473226745193404664540151970),(1321,95668787273862),(1322,109413085282471),(1323,69827377766480),(1324,3514711),(1325,2810167),(1326,572025876515127325),(1327,1396185707835727910),(1328,186922480082973),(1329,130857454403693),(1330,193522570108960),(1331,76167935017930528055935000),(1332,68723839246361),(1333,136905708339416),(1334,1099005867595505860),(1335,869299193499615293),(1336,188022797295686),(1337,4612235493320216018973),(1338,19647332235247982129446932),(1339,130857454665901),(1340,1720444885033214017),(1341,228702781087782),(1342,571992889354297352),(1343,1400671166997774358),(1344,9408970004258610659534),(1345,563017029469569044),(1346,563017029469511709),(1347,101716705206406),(1348,563017029134024724),(1349,3468379744108309430294),(1350,1071984268556165296),(1351,1950076232515354632),(1352,572025878662783014),(1353,98966515687445),(1354,869298093920936096),(1355,1535796200598241340),(1356,73753035303646266628481146),(1357,114907488952417),(1358,1711554783766609940),(1359,169882935590932),(1360,563017027657572372),(1361,11806208974137992675345),(1362,1711436586065436741),(1363,9187347846801680384148),(1364,1950128462002274342),(1365,22818234436),(1366,208923115102330),(1367,1148557009710989502),(1368,170430946590758),(1369,257522661627167870579594543126),(1370,563017030879035412),(1371,8633945525140149616802),(1372,8633927506343123763357),(1373,105565935485101),(1374,1265559329550417942),(1375,3837292100988501655560),(1376,69825498357785),(1377,27984953364),(1378,92368640614409),(1379,170430141308966),(1380,170428463366169),(1381,6789194545579406041221),(1382,1121530463204991160),(1383,864776896871931929),(1384,1720444882952634419),(1385,2287567419519688425480),(1386,2793753),(1387,391851652635893780),(1388,4685864852974482112550),(1389,169328347734041),(1390,1261030437799796743),(1391,170428664692758),(1392,1148557009711120574),(1393,75264709168100798686216344),(1394,170437120409622),(1395,170427859386390),(1396,1544752266052026376),(1397,1540278906014556182),(1398,1261030437799796758),(1399,572025876515356704),(1400,153933775577096),(1401,4611978786491584528416),(1402,208915598377011),(1403,1400667318371532822),(1404,4685909891719534911517),(1405,13245230641827243393032),(1406,1040471),(1407,391858252256002086),(1408,1477256001304002630),(1409,9187325324955051303060),(1410,22818234450),(1411,26297162157932335048474646),(1412,9187586561773535666329),(1413,292754868647698440),(1414,2576140873485644109582156943425570),(1415,1337586683192967176),(1416,1148538315999994054),(1417,10920940892388331929625),(1418,7748766872050519959116362566647870),(1419,1139540462862368932),(1420,579414276066945884368210755729),(1421,186922815430681),(1422,136905708437688),(1423,631425893227580087885223968928),(1424,631420149317281386353048944785),(1425,71636529450430094686429320),(1426,77077654945955001257967776),(1427,869299194036486289),(1428,2150128559605231334346751276720155),(1429,136905574113464),(1430,136904701427878),(1431,1535784652907249672),(1432,1121520016703291573),(1433,9076811514592278274246),(1434,1711437685778194461),(1435,74357239909522245437104278),(1436,139654620504151),(1437,51682885156884),(1438,8633945525139679756445),(1439,869295895300382880),(1440,8301904131263823216797),(1441,7047444454062500708488),(1442,136904701575352),(1443,65288783413198209519108231),(1444,56630687481876),(1445,170432825565209),(1446,8523849815),(1447,38387195238940657773453353),(1448,1013428677844263072),(1449,8302021240249377882269),(1450,12654736679682808512532),(1451,1144052858179518559),(1452,3025572305851933671444),(1453,4381456090731078540842560981745808),(1454,6936804533563037032601),(1455,1121523315909263513),(1456,7121298997547902492832),(1457,9261364506677715837076),(1458,9076843046387409543207),(1459,9076843046387410083975),(1460,846777897163235461),(1461,139105000128700),(1462,126458199326803),(1463,1148553160883462334),(1464,1022420481855627428),(1465,140204511650014),(1466,1022418282630906004),(1467,386578382675346380550001040470210701852689),(1468,8302021240249378193558),(1469,8707800057628622971040),(1470,9408852906269715513494),(1471,127008023036070),(1472,12101532530699741241361),(1473,869295893890195517),(1474,31435871731117794429026326),(1475,828761849185075333),(1476,175928370536496),(1477,9408852906269715611798),(1478,1139544861311533220),(1479,274854729019061312397343293474),(1480,188022998622230),(1481,8301827554674377588872),(1482,77078097870502242115002530),(1483,1108016365787996358),(1484,1720444885033402430),(1485,14093884498192760496193),(1486,11438129878859730870294),(1487,1130537662727880868),(1488,9187591057118167834659),(1489,186921540362265),(1490,306262368525139988),(1491,306262368525123592),(1492,1387177408263856148),(1493,8633945523490613641361),(1494,14647012050794166018052),(1495,9261373529272213880982),(1496,193520556793888),(1497,887294898700722322),(1499,153933775577107),(1500,4686035998008270110752),(1501,170428463235091),(1502,170428463259667),(1503,1585336894333083680),(1504,1148557008100319422),(1505,186919459913733),(1506,9408956492909435797708),(1507,9408979024651467980990),(1508,34087008149524),(1509,13208337187768711561257),(1510,981897982156210240),(1511,1589840494832894014),(1512,1130525566757953671),(1513,25502392427),(1514,9408965508355497582782),(1515,170980367065110),(1516,51682885484597),(1517,262462633281657466569179283472),(1518,194066554028057),(1519,1148557008100319295),(1520,13208337187766832357414),(1521,106115422920873),(1522,114859759342582637286236192),(1523,1333122667058061337),(1524,193520556818457),(1525,1261030437799796741),(1526,1261030437799796756),(1527,11252811141231138619396),(1528,170437120507942),(1529,1148545463832150192),(1530,15906414724),(1531,210015244607582),(1532,12101532530699875459097),(1533,11806488233050628382752),(1534,1441220604597854240),(1535,10920940922624901677064),(1536,89464347758918367367462917),(1537,14021164875011286728748),(1538,1148555359436914878),(1539,1441187618108071968),(1540,11437206528223762104329),(1541,175926222913568),(1542,1391629878721429524),(1543,153933775577108),(1544,131406002446470),(1545,37782510954681564020367392),(1546,1148557009576493229),(1547,32947139699609123953328172),(1548,1837529677708247086),(1549,122105418783587037975224354),(1550,38387896201692564689485856),(1551,257511175503540295367743766536),(1552,869294245227503764),(1553,1950094376940568608),(1554,108202698242201285109817351),(1555,22817759300),(1556,19647332235236435579551764),(1557,1535794549719973938),(1558,4685968444011913281568),(1559,1139547059999326365),(1560,9335151509363249086651),(1561,77078097852481246535712930),(1562,122106193731488467881656354),(1563,62871780364736985262334088),(1564,571978045544669192),(1565,1585381974309847072),(1566,869298094524989503),(1567,170982581968993),(1568,572025878662660121),(1569,139104597016763),(1570,119996218070693340615278617),(1571,572025878662840352),(1572,1441187619047702553),(1573,2941239),(1574,122408425186410819356295234),(1575,1121531562649198773),(1576,34087008182297),(1577,1053948428160475298),(1578,9261364504478491115668),(1579,9076798001593969074199),(1580,869298094524858513),(1581,175926223011865),(1582,12655038445049581412374),(1583,74357498236005667501834374),(1585,9408961008054606168217),(1586,1720444885033402462),(1587,1148555360443285679),(1588,1139516820744904864),(1589,1148554810553598168),(1590,75264709168096399968370840),(1591,10330541511881976389654),(1592,170428664791062),(1593,170428664791065),(1594,193520556695584),(1595,574473698510493251341944684678),(1596,1396172513696170031),(1597,1396172512689307655),(1598,1148557009576632508),(1599,208923115102268),(1600,9187487472683981283480),(1601,170428664692761),(1602,609136625549358436973200851078),(1603,9408961004756541432034),(1604,131407076188294),(1605,968373436022988947),(1606,136903627546777),(1607,1585320401456857105),(1608,1585320401456799761),(1609,9408852908468806017232),(1610,16980590812),(1611,1711436585125961788),(1612,1544804499364626494),(1613,9408893446911222489250),(1614,126457663250569),(1615,70730462464188607576211593),(1616,127557107744932),(1617,127557309145264),(1618,140204444418232),(1619,1148554809278136473),(1620,5172640920948995331881740566700194),(1621,4686035996356855111709),(1622,139102986404013),(1623,119687567256963715040862274),(1624,1121531561642467481),(1625,176476179898393),(1626,16711876792),(1627,136905708019865),(1628,22952001623),(1629,7969822190145161560199),(1630,73753035168549275071447188),(1631,1099005867595309229),(1632,6308945940),(1633,423386197285642262),(1634,75264709141079201391853665),(1635,1099008067021627556),(1636,1121523865665077401),(1637,136905037242564),(1638,136904701411437),(1639,1540287703718486038),(1640,16712122552),(1641,17114800312),(1642,136905171460193),(1643,9187523506980571775128),(1644,12654961887705280823366),(1645,12654934865557425012774),(1646,1148557009912316094),(1647,869299194305118383),(1648,436899197472735254),(1649,14020966716623856967712),(1650,20804255779),(1651,1540278906820018201),(1652,869298094323605664),(1653,9076770979996205965462),(1654,1148557008301646014),(1655,11474370266987869519910),(1656,8302034753247350628505),(1657,169328817643540),(1658,1071986467646464175),(1659,5838757913),(1660,70124818809619494066225312),(1661,1121531563521540265),(1662,139104932503721),(1663,369328158350393373),(1664,140202632265903),(1665,8302007728900203028615),(1666,436896998113910806),(1667,53332153090077),(1668,1099005867930976420),(1669,1013431976714305681),(1670,7121298999747529646233),(1671,1139538264241643693),(1672,123159866687513),(1673,846776247090618516),(1674,1148557009174192318),(1675,1148548761964372158),(1676,140204712976574),(1677,139104999710901),(1678,20805312547),(1679,16980590780),(1680,1387141674136125469),(1681,1121530463137833175),(1682,8523368657784919343254),(1683,1067452079008948356),(1684,1139540462862344349),(1685,9334921797191528063129),(1686,136903694680233),(1687,15237506058024618049574),(1688,869298094323605652),(1689,140204712665261),(1690,170437120507926),(1691,1148557008301367453),(1692,12952723491),(1693,8301904132363334844569),(1694,4685936913318104416294),(1695,136905708437720),(1697,391851654045237273),(1699,4685909895567288565785),(1700,572010485298765849),(1703,391851652635926553),(1704,36875853429412795251048468),(1705,1121530462063829145),(1707,238050106392629),(1708,140202632405182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579618,get4 s2579618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c1c48d1910c9 0x1c8c41e81cb19ca 0x31861a28d1e976b 0x2ed43a289cd05ca) (w 0x1c8c41e81c9039a 0x21943a28a5e976b 0x72c33c86850eda 0x1c8c41e81cf039a)) (q (w 0xed45da8852839b 0x124c69c8841039a 0x20e40e6c9bf10c2 0x33dc3ff885d064e) (w 0x19bc5d08674839f 0x73c0e688390b8a 0x26fc430885d0ca2 0x1a9a0e6cd391082))) (q (q (w 0x180c3e441cf8a02 0x26fe233856c876b 0x1b825d0c6810ed9 0x16ec33446e18b76) (w 0x262639189888cd3 0x143c29a8c13109d 0x19844c483890d8a 0x20f431981cd1096)) (q (w 0x262632888610e46 0x2e2c36280e315c9 0x19840e584d30a6a 0x18dc31981cd1096) (w 0x213c0ce89889717 0x2c439b89191716 0x19444308723107a 0x1cdc48c8a5e9313)))) (q (q (q (w 0x1c8c41e81cb0162 0x1944430898910ca 0x2b6c51687368163 0x20f40e580ad0ffe) (w 0x2c40e6884b0e46 0x31c0d68bec90c3 0x134c26b884f0ffe 0x1c8c41e81cd1096)) (q (w 0x198439f87011a7e 0x20e405881cd1096 0x135c69f486190c2 0x19844308adb0ffe) (w 0x20f405881cd1096 0x1f6434c40b18e46 0xc8c17048618cf6 0x212c33088658b8e))) (q (q (w 0x26260588841039a 0x734425866105c1 0x2cf468e83d4945b 0x214c40e8cd50bfe) (w 0x16cc0c481a1053a 0x18c5f3811b044a 0x71c0e584d3109e 0x20e40e6884b10ae)) (q (w 0x1cdc48c80c71312 0x1cfc380873d0e42 0xc943ff81c9135a 0x1c8c41e80b11082) (w 0x212c3308a2d14d6 0x2642058c5c1039a 0x1b409e41c7864a 0x11a430741c98642))))) (q (q (q (q (w 0xfd20e5c6190c42 0x15dc28181cd8062 0x190c32b86a90af2 0x2c442e47239a3e) (w 0x178c24386208163 0x1ffe1bb8d1e8e7b 0x20760df848d0ad5 0x1d7241cc37713a1)) (q (w 0xf8c2b8475d87c6 0x15c6328899a87c7 0x12aa41ec65d1321 0x198c37048418cba) (w 0x212e32f8cc48dc3 0x310a427c65d0d89 0x16f44a648538cae 0x217632d88c090af))) (q (q (w 0x612422c31b1089 0xc641804185832a 0x25360d38a729183 0x30b24c4c481193d) (w 0x194c4d34a2d833a 0x1de61ae8778934f 0x16a62d4863d0b59 0x269a2d6c2d91089)) (q (w 0x196465448458b82 0x114422a816e934f 0x15451584a494d7 0x108c213847b08f2) (w 0x167a539c0b1019a 0x2c343ae459f8a02 0x984143832f0e56 0x2f4c34a89050d6a)))) (q (q (q (w 0x24943b687290fca 0x29c484877f14b2 0x124c01182d501f2 0xcbc39540a78162) (w 0x241435a8261050e 0x24943f28bd30d2a 0x40425b877f14b2 0x1bd437b86cd07fe)) (q (w 0x30d237bc0b10046 0x1a544828261065e 0x296449287e517a6 0x1caa394c0b10efe) (w 0x1f3c5fb869504c2 0xe8c3b687bf0fbe 0x1d760588305065e 0x10b4067815b09c9))) (q (q (w 0x24943b68bd305c6 0x1d7435c87df0fca 0x12cc1fc83fd07c6 0x1b5436c86db0e52) (w 0x1bdc011810101e6 0xe8c286415b8162 0x1a544828261065e 0x296449287e517a6)) (q (w 0x29c0ad89090efe 0x2c41f783f10926 0x56e1f187be814f 0xff407c83050db6) (w 0x12cc25a890507fe 0x2c40118917128e 0x1a6405384a685c7 0xfc417187cf0ee2)))))) (q (q (q (q (q (w 0x9845c740a78926 0xfe41fe832f0746 0x1ad45fb86950d32 0x251c3eb84b3120a) (w 0x12943b889db122e 0x29e0588493014e 0xbb2130cb2f0949 0x1a941a284a713a6)) (q (w 0xc160798b3a85c7 0x15e2197c5c70fe5 0x1c8a272cd1f0c86 0x14362e0837d0bba) (w 0x1aa237bc0ed022d 0x245c45a472388a6 0x24c467347299232 0x18c3aec3fd022e))) (q (q (w 0x30456dc0f3116b 0x33f4435850d104a 0x25d25c5c8070926 0x1be448b8ce707ee) (w 0x2e2c44d8063022e 0x227c421849301e6 0x201c28688250182 0x347a44fccfd10d6)) (q (w 0x1dd42bd864305e6 0x177403184a107da 0x19840b187f31132 0x33f4435889f112e) (w 0x14344128651100e 0x11440e6489f8b82 0x15dc5c5c57912eb 0x18f45c7c5dd12ba)))) (q (q (q (w 0x227c18f8bb58cde 0x159a44fc6510b82 0x24c44844bd389be 0x3cc5a44931822a) (w 0x189c3168a8897cf 0xaa40c08bee9513 0x2ac42c941818162 0x16461fe85909563)) (q (w 0x2fbe29a84d51039 0x382074c0e90969 0x12da609c00b0006 0x12742684c2d87fa) (w 0xb541874c358cca 0x2a942524c4381f2 0x33a552c92512f6 0x33e05886cd0dea))) (q (q (w 0x4da0f0c25503c1 0x8da37ac10301a6 0x146c4684c9f8586 0x11f452b4ca98a42) (w 0x339630485a8998b 0x33a4dfc9bf0acd 0x33de07980f90202 0x33f624384ff0ad1)) (q (w 0x132268ec3550d31 0xc42020c041008a 0x12d269cc3a501fe 0x166a69fc0ef0a4a) (w 0x2c45944d4181de 0x2dde0588b769653 0x1f32586c0b11619 0x2c40fd47cd8162))))) (q (q (q (q (w 0x1b3605886cc83f7 0x28aa000c0b10001 0x2c436d4a2b8162 0x1b5605886d48db7) (w 0x1cb236cc0b10db1 0x2c4397472d8162 0x1cae058872a8e5f 0x912378c0b10de1)) (q (w 0x2c444142458162 0x26d605889b49107 0x2f6a60dc0b11835 0x2c46224bdb8162) (w 0x2eb60588bac988b 0x27123a0c0b10e81 0x11dc31040b18162 0x31261cd8c48938b))) (q (q (w 0x351606880d71175 0x81e36c8719040d 0x1d9a38cc6d90e59 0x352e290839b033a) (w 0x10b22ccc62b0b31 0x308c3f34d4d8162 0x355636c87169847 0x1c140c14d5b83be)) (q (w 0x60e36c86d50e5a 0x26426aec65d1441 0x197c4724d5f89a6 0x3cc4984d618cba) (w 0x1f026b2c0c11ac7 0x235c0098009001e 0x359e36d842c91af 0x35a628184fb1029)))) (q (q (q (w 0xefc1e1838b1835 0x2d0659e8b409ad7 0x1c8a6b6c1b707a9 0x1a1c283472388a2) (w 0x2b826b7c6a50d52 0x191c4fb43b5876a 0x70426a856c93ef 0x2a1431389fc9ae3)) (q (w 0x9d41398170950b 0x23fe0e988fe84eb 0x10409a4d738b52 0x746ad4d75820a) (w 0x26a6adc2e505ce 0x26e0358bab0106 0xe025d5c1951ac5 0x33a6bbc247049a))) (q (q (w 0x14443b440a5814a 0xa042fb4d798a2e 0x34861a88d208503 0x313a6bdc3ef1acd) (w 0x3cc1864c4f8cbe 0x3bc25a4d7d859a 0xfb46654d7f8a56 0x15dc0e685789b03)) (q (w 0x17542e884351b07 0x17460228a08886b 0x16922eac5b50b4d 0x1e126c2c5a7009a) (w 0x1464053478581fe 0x7fc52140a78cf6 0x36260c9811a9b0f 0x2b4a564c1ff1591))))))) (q (q (q (q (q (q (w 0x170421a4d8b83fe 0x64c08c44358ca6 0x10d621a88e89b1b 0x45a474c9810af1) (w 0x1c0c08b4d8f818e 0x364e32e86c29b23 0x1b0a4bbc97711f5 0x3cc3944d958cc6)) (q (w 0x365e07984b88e53 0x30626ccc67b0d29 0xbc1fa4c198e5e 0x36760ec85789b37) (w 0x367e2bc89810aed 0x2d1a6d0c0f90969 0x7c67b4b478092 0x18c6a04da3894a))) (q (q (w 0x251c568830a9b4b 0x36a628086a89b4f 0x2e226d5c6d50a25 0x6b41e04dad8eb6) (w 0x36c633e86949b5f 0xc2a6d9c1ff0615 0x2f863a689e917c2 0x32762668c9d0269)) (q (w 0x352a059c04d0165 0x7641764db586a6 0x1cfc4ed89429b6f 0x12926ddc2e71b73) (w 0x31c4ec4dbd8926 0x2d3e1fe8b4e9b7f 0x20a26e0c2cb0615 0x3cc51989371276)))) (q (q (q (w 0x11c2084829872a 0x24ee5d6872a926f 0x2fe26e1c2d30615 0x1eb26e2c47707ee) (w 0x7ec2ca47ad8de2 0x372636c8c1a9b8f 0x153a1e1cc1b0785 0x43994dcb88f6)) (q (w 0x3736154805900a6 0x1b52142c2850e5d 0x1cb26e7c72b03fa 0x2a921c7c399071e) (w 0x14046944dd18926 0x2b7e0ff8ade9a53 0x290a6e9c1010da9 0x152a6eac3bd0432))) (q (q (w 0x107c2a34dd78322 0x6bc1a04a7394e6 0x34843168a608683 0x1b526ecc6e712f6) (w 0xdf40e74ddb819a 0x238c69b88e49bbb 0x2d269bc8d3105e 0x14408b4ddf81aa)) (q (w 0x6ec2808bd280a3 0x3786031811697a7 0xe5435b4de381de 0x8ac0f0822c9bcb) (w 0x12dc20b81169bcf 0x37a64bd8942882f 0x105e24984170951 0x176a6f5c0130f85))))) (q (q (q (q (w 0x3c6f54ded9a3a 0xfbc2524deb8012 0x37c62ee8d289bdf 0x37ce44787a11121) (w 0x359e1f883f91acd 0x1efa6fac37107b1 0x5c6004df78666 0x173c2e687be9803)) (q (w 0xc5c0e08df49bf3 0x76c1a782ec9beb 0x37f6340842c9bf7 0x37fe16681db0b01) (w 0xc241af8257044d 0x15cc4b14257872a 0x2e321afc5b50bf6 0xe5c3954b8d8cae))) (q (q (w 0x195c4af438d871a 0x10d440088190f92 0x375e4c28dd6872f 0x2c5a700c31705ed) (w 0x17744d983451b6e 0x235428088309b6f 0xfbc1ff8d669c07 0x12dc07e80b09acf)) (q (w 0x124c1f78d67085a 0xa41364e05817a 0x381e07e84b684db 0x38260ed835905d9) (w 0x7fc6c386b30b2d 0x7fc358815a8d67 0x234a0adc30f061a 0x1ac6353882f0a02)))) (q (q (q (w 0x111634e84450bb5 0x198c2b985fb0ba9 0xffc02a84268bab 0x165e0ff85969c17) (w 0x37aa703c3ff1c0d 0x37cc27b84fd10b6 0x37ae21a88871122 0x165a6f9c6430aed)) (q (w 0x18245104e0d8be2 0x16d42bb4e0f8cc6 0x2eee07c8bba9c23 0x384e44885d51111) (w 0x7dc0ff85d511c5 0x385e2f581f49c2b 0x195c708c5731c21 0xe9a70cc88912b2))) (q (q (w 0x10d412843a7886a 0x291621a8a4484a3 0x2ada55cc4351571 0x10d459e4ab7886a) (w 0x2c7e21a8b1e967b 0x1f22364c4350d91 0x10d451747c9886a 0x2c6621a8b18945f)) (q (w 0x2c82004c4350011 0x10d41344b21886a 0x3e21a800e84d3 0x2e52009c4350025) (w 0x10d46194b95886a 0xebe21a83ae9867 0x269a4c4c4351311 0x10d462949a7886a)))))) (q (q (q (q (q (w 0x2c9621a8b2498a7 0x326a1bdc43506f5 0x10d45284c9b886a 0x24b621a892c94a3) (w 0x35ca5a0c4351681 0x10d404d4d73886a 0x23fe21a88fe8137 0x37da1dac4350769)) (q (w 0x704416443585a6 0x2c040994df78366 0x38760118d669c37 0x244a70fc0090f85) (w 0xe443964e218cb6 0x3896009878e9c47 0x24009800f0f3d 0x38a63018ab69c4f))) (q (q (w 0x33a61b781bb19d1 0x12da715c5bd12d9 0x25ec5824e2d87ee 0x38a671483d09c5f) (w 0xf64718c36d074d 0xe9c1e94e3387ae 0x38cc15682b7156e 0xf641b983a69c67)) (q (w 0x32f271ac2c307ae 0x32f60f485c30cb6 0x4c70fc00f1c3d 0xf6415b83a69c6f) (w 0x7944534e3987a6 0x32c6fb48a78b86 0x79438349e193c2 0x33e455b4df78b86)))) (q (q (q (w 0x1b41204e3b83d2 0xdec4de4e3d87ea 0x26f632c837103aa 0x1e2e00480130f15) (w 0xd941d3892d07ad 0x257a71fce3906ea 0xb5c1d54e418a02 0x18c44d24e438c82)) (q (w 0xce0408032934b 0x1b6a722c3530d39 0x189c17240bb8176 0x39264bd8dee9c8f) (w 0x3892684c5b91a11 0xef2712c009001e 0x356e1728d5b04aa 0x392e1a3834f0e59))) (q (q (w 0x221a726c3571041 0x1a62727c80f018e 0x13f440a4e479c8e 0x2abc304860714a2) (w 0x1a1440086631442 0x394e2ee857a9ca3 0x390c17e4e558b86 0x2c02721c1e90cb2)) (q (w 0x32c4024b0188ee 0x4f272bca930ffa 0xae41284e5989b6 0x191c6ee4e5b855e) (w 0x397623786c09bbb 0x2abc57084730a79 0x397e27d8bcc8a7b 0x2062730c00f0f85))))) (q (q (q (q (w 0x3743de4e6381de 0x186206ec7fd01aa 0x39962de85fb0572 0xbea3c5c00f0f15) (w 0x2d8c4e04ddd9bba 0x8fa5b1c65906e2 0xfc46bd4e678b86 0x2e406286da9af7)) (q (w 0x8342dc823c9cd3 0x39ae14385f6841b 0x37725d0c3e31741 0x195c6f94ddd86fa) (w 0x37ce64a85c30bba 0x2e820efc25d03bd 0x9761f88d7b0db6 0x2a5e530835d152d))) (q (q (w 0x2e862df8c850b55 0x321641980c1102d 0x1714736c65313b9 0x39c628d88d89cdf) (w 0x39ce41b80c11035 0x39d641680c1101d 0x2b3273bc19d12d1 0x7944fc4e798b7e)) (q (w 0x39f62ff85a69cf7 0x120473fc4f90fa5 0x3a062b5856719fa 0x1f4a716c9171c59) (w 0x15b429b853109fe 0x3a0e0dc848d1d02 0x153a494cad51251 0x3cc0d68ce718de)))) (q (q (q (w 0x270e0d789c298df 0x339a5c8c0ff1721 0x146c73b4cdb99b6 0x3a162498e7781fe) (w 0x24a6253819f1251 0x20cc2498c85102e 0x1fdc02f81129d0f 0xb0c71486c69d13)) (q (w 0x3a2e302861c9c53 0x20cc642819f0dc9 0x1a445d4e8d902e 0x146462e89089d1f) (w 0x3a465a488e098bb 0xd141be8c851851 0x65c4b44c29902e 0x3a5640b84931d27))) (q (q (w 0x15e422982af1c79 0xbdc5ba8cbd1572 0x170c0f4865b01b2 0x23841c98b84997b) (w 0xabc11c81f711fe 0x217c55c836706f2 0x8e402188ba9c7b 0x79c72d80d50482)) (q (w 0x170c71e885d05ee 0x105a06ac1e910be 0x25ec38081e794b2 0x238271ec7450e96) (w 0x83474bc4b707fa 0x22ec3b88069122e 0x32f442480db160a 0x1a4c0f4885f0926)))))))) (q (q (q (q (q (q (q (w 0x3a1a424c3b30b5a 0x3fc249884901aa 0x38cc5a688f481ab 0x3082424c85f0382) (w 0x34144194c2181b2 0x212446c8c21197b 0xb645d948498926 0xbdc5b882f90afe)) (q (w 0x2ad434c85d9068a 0x17c3fb4ab58cb6 0x6240e18e889767 0x19ec47a8e330387) (w 0x129c4ed87d7156a 0x217c2498ce9190a 0x3a5255ac81703d2 0x2ad446c8c218a36))) (q (q (w 0x3fc06a88a11092 0xe5471e830c81ab 0x23d440b89c11142 0x2dc06c82cb0c8e) (w 0xdf417b82f912be 0x15e2424c65b0a02 0x2dd44e0c5dd0b86 0x2cea55ac1e90cb6)) (q (w 0x2ad405b8ce98a56 0x17a44fb4ab591e6 0x14dc29887d309fa 0x7a432d82fd1c86) (w 0x1a41068e9093ef 0x27dc05b80db1176 0x7a41d98ab511ea 0x37d2106c5ad11e6)))) (q (q (q (w 0x8344508be3125a 0xbe2106c8f310be 0xe4c614830d0596 0x20cc32d819f1c7a) (w 0x9424fbcc85102e 0x37c2f58acb0522 0xf4432382d90d4a 0x2f8c49682f705f2)) (q (w 0x8344fb88a106e2 0x7a432d885f1092 0xdf45ae40df91e6 0x21262f58250841b) (w 0x7a4249820d1979 0x23cc06f88d91842 0x27de4fc825081bf 0x37a4fcc45107e9))) (q (q (w 0x27da06ac0d501fe 0xa2c517885d16e2 0x35ea06fc23d0482 0x1364696485d81f2) (w 0x2ad632e8cfa93ef 0x19ba5aeccd311b9 0x171432a82fd0c82 0x2ae417b4be383d2)) (q (w 0x13644c84c2181b2 0x108c288885c9853 0xff447d88fd185a 0x37a42ec4931c0e) (w 0x13ba06fc1e913ce 0x37c036806907d6 0x13be3a68d3481bf 0x203c46983fd19cd))))) (q (q (q (q (w 0x32f66c8878693cf 0x2fd219bc65f066d 0x2fd62be8579005e 0x2f8c5fa863d19f5) (w 0x7a42e2865517c7 0x19045fa82fc99f7 0x33ec06a4d058c7a 0x33ee0798c5c81ab)) (q (w 0x224269ac1ad1ac5 0x13fc0094d91969a 0x39bc6c84e3389f2 0x364606a888d111e) (w 0x2242721c51b1d25 0x7ac4fc4e8995fa 0x334431e89c10eea 0x1944349895912ba))) (q (q (w 0x27724fcc88d0b8a 0x27e46c84e938ca2 0x317443f40d581aa 0x124c72149f981e6) (w 0x381c0298ae89b23 0x1fdc0d4893295d3 0x205c25784df1d06 0x45c00c84a89c87)) (q (w 0x245c2ea8e969d2b 0x2b4c47a86f903ee 0x1fdc02f8afd1a82 0x3cc24981890372) (w 0x137c40b8e871d02 0xc54450850f095e 0x22841c9831d11b2 0x23d274bc31d062a)))) (q (q (q (w 0x124c74b88291c86 0xc544508e8701e6 0x390e18e88d9102e 0x1c0c48b879318dd) (w 0x31be3bd877112f6 0x31bc2528ae91af5 0x124c0d689690a2e 0x338437280b901e6)) (q (w 0x8c2498e43035a 0x205c07983151142 0x2fd417f4969863a 0x238416585b90ae6) (w 0x3a345a4830d06fa 0x205c07984931c7a 0x3a32574c1e90cb6 0x205c07984930b3e))) (q (q (w 0x3212637c8d911e6 0x3cc62e88f50c2a 0x23cc6378ae9102e 0xc7445089690726) (w 0x85c06a8999062a 0x25a60dc8d0a8c2b 0x2ba6510829914a1 0x31be32e868519ba)) (q (w 0x15e422481eb07e9 0x171435186430eea 0x1d942144ce18ca6 0xfdc596886e9a17) (w 0x245c1888ce703ee 0x3cc3bd87710e9a 0x245c6168e129c87 0x384e56986f903ee)))))) (q (q (q (q (q (w 0x1fbc02f81a90232 0x3502743c0f3091a 0x6e43f7805f1c26 0x15a2709c0f30312) (w 0x2343f74e8d9d0e 0x24cc0c2829d009e 0x65438883c11a82 0x280c3c387510df2)) (q (w 0x124c28785571212 0x3364616408d81e6 0x1b04444886f0be2 0x616321856f0ae6) (w 0x187c3008e331cc1 0x13fc2be823503d6 0xfb47438e8d09f2 0x384c0468e43094a))) (q (q (w 0x17143298c6b0926 0x614191887f1122 0x124c72b8e13011a 0x85c4cc880501e6) (w 0x31ac32e832310fe 0x22342e286531122 0x124c4a88e43094e 0x3544cc8805111a)) (q (w 0xe4c30a8887042e 0x354446832310fe 0x17942b8408d8c2a 0x3cc6c8808c830b) (w 0x85c06a8999100a 0x1f9458a408d8c2a 0x12cc3c18a590f4e 0x35620185270be6)))) (q (q (q (w 0x100e2e281e917c5 0x7a42d685c301bd 0x185627f8e7e81bf 0x24ce29885370fa5) (w 0x2fd24a8ca2f1a3d 0x100a5f1cd3116e2 0x187a201c655063a 0x38cc70f4b019602)) (q (w 0x15cc3344cd989f2 0x94447f8e7c9a63 0x38da6c8c6430d12 0x29c2709c4f709fa) (w 0x149c1fc8a33142e 0x387e0298116942f 0x356e3ad86e71ab5 0x245c38089db082d))) (q (q (w 0x244420bc7370e7e 0x18c431e857c9c87 0x29844e98d209cc3 0x85273fc2cd13a7) (w 0x356c3f34e878516 0x2dc3b28e1a9d1b 0x124c6168b490f06 0x7dc1874e1b87fa)) (q (w 0x3a6628d8baa9d2f 0x146c74dc39317b1 0x245c3b2885c9d3b 0x236a42ec7710eee) (w 0x1eb42ed4e9f9d3a 0x33361f68ccc8f5b 0x25ec52c8e050949 0x1d143a585290a4a))))) (q (q (q (q (w 0x22c41c9893f17b2 0x22e4702c3530926 0x2344798ea19142 0x1ed44a48b9a9d47) (w 0x3a9624387d29293 0x35cc30f84810ba1 0x163447085bd10ae 0x1db43f283130d7a)) (q (w 0x1e1c3bf8a590e9a 0x3fc12382991212 0x19ec29583b1059a 0xcd424984af11ea) (w 0xb0c1eb838907b2 0x32c7328e908627 0xe9c419827301fe 0xf641eb83131c6a))) (q (q (w 0x85c4c7885f0382 0xc4e16188170766 0x1fdc530847d132d 0x6240d981bd1066) (w 0x215e66188328ba3 0xf5c1d48b3d01fe 0x23d428d85d107b2 0x124c18988d9014e)) (q (w 0xecc10b898f10be 0x23cc04682c3102e 0x3bc67443139d46 0x330e06388f5132f) (w 0x143c3fb81931ac5 0x1b92674ce811d06 0x124c67488330316 0x3bc0e180ef018e)))) (q (q (q (w 0x137c06384931986 0x15220e1c109095e 0x65c35681130836 0x245c3c980ef0a36) (w 0x2364253877112f6 0x23406384930386 0x29643f2833c8387 0xcf6077852b1212)) (q (w 0x70e18981c31d45 0x1b943bd81791aad 0x31c24984a71676 0x1bf41df431381de) (w 0x1bf619389f68837 0xe9449f852b17ad 0x31c72149f781e6 0x38144034cc381e6))) (q (q (w 0x70c37e808d0046 0x355e0ca811499d3 0x33a667483130119 0x1d12547ca8f0ef5) (w 0x273469046df8dbe 0x1be448c870c9ae7 0x3bc0ca81151c6b 0x228c40c8e43818e)) (q (w 0x70c04686fd19d2 0x39962df867499d3 0x3a064a78a5b0fb9 0x3a0e0ca83931241) (w 0x234702c0231c09 0x3a9e19386e09d47 0x31aa170c5c505c1 0x137440d85c50ca6))))))) (q (q (q (q (q (q (w 0x197405388a49d53 0x263c4bf86530cde 0x3a8c44c81c3042e 0x25fe046831319d2) (w 0x2344518ce91d3d 0x2cf471c497f92fe 0x6cc59e83d899d3 0x27162ec89c49c73)) (q (w 0xf5a674c1b319d1 0x33a667483a9055a 0x3a7e0e881d30471 0x35f445981791211) (w 0x1dec381874d01e6 0x2e82751c771122e 0x62450f4ba18cbe 0x3ab60c483d89d57))) (q (q (w 0x342a751cea3094d 0x187c3c1804f08ee 0xa4414c894f047e 0x6ec5a083d71a17) (w 0xbaa757c2c31d3e 0x1764373857903b2 0x29841ae8a970ef6 0x3abc72b87fd152f)) (q (w 0x1bf440882cd07fa 0x18f473c82df0926 0xc8c2e386530cde 0xf5c6858e389d5f) (w 0xb7c06589e1105a 0x27861618e9f0766 0xd140ec8b55129d 0x279471c83d919f2)))) (q (q (q (w 0x27961668e9f0766 0x27844f28a971059 0x203c46982cd07fa 0x39e416184931d5e) (w 0x171c329866f0c7a 0x2bc46e49e18646 0x334c4f0867b1036 0x386a4f0c5c70646)) (q (w 0x3fc30f812308ee 0xf5c1488299047e 0xb0c74f81b31c72 0x76403782408247) (w 0x1b9c23e82eb0ff6 0x29841ae877b10ba 0xb3409188370196 0x2342498cd311ca))) (q (q (w 0x19d425784dd0586 0x70c4bf83230b8e 0x194c73c41238a86 0x2344f08b4d0246) (w 0x8c0e1897f0646 0xd1461e8d7c8247 0x31c0798cc31c7a 0xe240c483d290bb)) (q (w 0x31c75149e1868a 0x48e04684930246 0x279641a80cb1981 0xa4414c8b01047d) (w 0x1d940d98e3907ae 0x23ec57c8783106a 0x194c73c88e307fa 0x236c28c85c70586))))) (q (q (q (q (w 0x23424988190dfa 0x218c0e1897f0646 0x27844884a978246 0x1c0c3738d7d1166) (w 0x2786191877b0e9a 0x3cc0ec841711d9 0x194c3378e61059a 0x278425483ed0b8a)) (q (w 0x70c4bf83230926 0x27860468a97018e 0x2a5e07981971261 0x2d5628c8b01818e) (w 0x39ba61ec1b319d1 0x25fc4f088f70646 0x2c02091c1230386 0x18d433441c38a36))) (q (q (w 0x27866b9874492ff 0x3fc28d8bd70fb9 0x124c36f830c8fbb 0x202c4844b01859a) (w 0x13dc27e87d29017 0x70471f8b3897af 0x217c10b88a1131e 0x10143a34b39902e)) (q (w 0x34ac4194405840a 0x24243bf897b14c2 0xe2c7114ce98926 0x14ac3d088f49a17) (w 0x48c06588330a02 0x2c026b9c8d9011a 0x29144af4b018726 0x35cc5804e1b8a02)))) (q (q (q (w 0x37ca6b9c0ff011a 0x274c4194df387da 0x35cc74d49d38a02 0xab41344d73811a) (w 0x12a2711c9fb06ee 0x388c41980cb1be6 0x25ec04686570926 0x205c07f89090efe)) (q (w 0x228410b898f10be 0x48c46c8d731672 0x37cc28088569be7 0x23646b98b3901fe) (w 0x267242bc123011a 0x26cc33c83451d1a 0x26761ca82cd192a 0xdac5228e5b0989))) (q (q (w 0x214c72d810e86d7 0x43e2e185dd06d6 0xdae28184fb0fa6 0x2ce642b8e9d0119) (w 0x23d428c80ff19d1 0x330261ec85f187a 0x30f441980cb0a36 0x215c59c88a1131e)) (q (w 0x48c0468217102e 0x2ce62958baa90af 0x67c69087391165 0x6b437248b3859a) (w 0x2341898856987b 0x33a63408d7a90af 0x15aa0a3c147030d 0x3fc405418789b2)))))) (q (q (q (q (q (w 0x14ac04682cd072a 0x43c6b4899c9ae7 0x37ce36d83e2933b 0x35465ac8d5107e2) (w 0x355a711c3271851 0x388c40d4d5781de 0x200470d4e2391ba 0x234a70dce4f1cae)) (q (w 0x318e1938c631cf2 0x383c71fc50f1d35 0x386e32882df1c36 0x394470784f714a1) (w 0x29464008685155e 0x154435383451161 0x19b470d880f14a2 0x1a1463188110b7e))) (q (q (w 0x29463288d611c46 0x3a02631c0cb106d 0x386e1668e0f87fa 0xb34528ce0f14a1) (w 0x13ec28188f09c47 0x39464338c95021e 0x215c09187dd1c45 0x48e04682cd1ae6)) (q (w 0x3cc06384931879 0x23472181228fbb 0x1db467484a48247 0x81458a80d50b1a) (w 0x14641668ad9074a 0x1e0c3d3877f12f6 0x124c51d8a590fca 0x397a06ac0bd07fa)))) (q (q (q (w 0x7444e04ce98a06 0x3fc06a8b3a9383 0x35604685190046 0x25ec5308e51106d) (w 0x18ec32e894f0efe 0xff406a849305c2 0x35610b898f011a 0x25ec5308d2b105d)) (q (w 0x3fc28d84b50efe 0x23424980d51136 0x194410b898f1cf2 0x85c4c784af1902) (w 0x3fc5a440d58a86 0x23416f8e57129f 0x35ce3288e791022 0x73c1ec86891259))) (q (q (w 0x35cc32883770376 0x263c4008807101e 0x253a6b9c0d5042e 0x1714057882d0196) (w 0x1bf444c4e23811a 0x3546b98e231ca3 0x388c6958e509c47 0x35cc06a8217131e)) (q (w 0x34ac37e88d29a57 0x194410b898f1cf2 0x2cea06acd7301aa 0x1b7c6be4d2b818e) (w 0x34ac28786c50712 0x31c24986850cba 0x35ce0638be68dbf 0x356046831301a9))))) (q (q (q (q (w 0x272c5d0800307e9 0xc3c0ec81f71a12 0x7746ff4ba1935a 0x1ffe31d87fe9a13) (w 0xe2411687431b0d 0x388e07f8a8a9bff 0x3342202c1010809 0x8aa3ffc8210ffe)) (q (w 0xe7c68482e914e6 0x7fc6c38c43080a 0x25ec3b287910ffe 0x245c3a687250dce) (w 0x28ec3c3877f0f06 0xb34249851915f2 0x170405747ff87fa 0x2be6401887314e7))) (q (q (w 0x245c4f486b30965 0xa3413446b39232 0x2be40ff8ad884d3 0x35424983fd0ffe) (w 0x234a3ffc2cd0046 0x13bc1e94af99656 0xb9c25383450ef6 0x124c0e080ff1b72)) (q (w 0x2cac40844ef859a 0x194457c84ef1ca3 0x397e1bb81ce89df 0x30a431d865f105e) (w 0x32c3288af90ca2 0x13be32884ef1ca2 0x1a0448b8d671475 0xb9c5ac8d510e6e)))) (q (q (q (w 0x10d468446818926 0x10d63bd87710e9a 0x77436d83e3094e 0x4043408db905d2) (w 0x2cec24982cd01f2 0xe9440546818a32 0x146457cc0ff1017 0x13be3ff82cd09de)) (q (w 0x1ffe39f89db14c1 0xba40ee8df30869 0xb343bd86e705ce 0x14641668af8886b) (w 0x30a626e87e295f3 0x354632f84af0a86 0x26fc305866b0b4d 0x11641288815152a))) (q (q (w 0x5c432186870d12 0x34a428081cf04ea 0xddc6a88e4f0376 0xb7c32880b71cae) (w 0xc94408865f1002 0x2a542d34d5189de 0x1a2440a82510c16 0x73c2f585e90d0e)) (q (w 0x200432881bb1a52 0x359e2b985b70cbe 0x10d60118435094d 0x37ce0fe83ff0e8d) (w 0x382419883a30e5d 0x2ac186815b05ce 0x1dec3b8874d0dce 0xb3424984a71676))))))))) (q (q (q (q (q (q (q (q (w 0x7dc1fb87468157 0x2052198c5a70b4a 0x10d2305c2510c16 0x37cc6b387fd0156) (w 0x2ae24982cd1022 0xa5439b8e2d1659 0x2ac1a287c905ce 0x16dc32f88010662)) (q (w 0x204424982cd0ae6 0x11b423285688157 0x203c07f80aa8663 0x263c0118d510d02) (w 0x347a055c4ef064a 0x95c17244358c86 0x1b9c6c3839f1a12 0x95e166874d0e4a))) (q (q (w 0x1e1c51d8df113cd 0x395c366874f04ae 0x8c34980cb019a 0x3e4202858305be) (w 0xff40ff82cd0e8e 0x1acc3b884a70926 0x263c19280ab07fa 0x1f8a055c49309de)) (q (w 0x197c57c889909b2 0x34f212bc6511136 0x201c435825703fe 0x35424982cd0156) (w 0x95e23e8b808157 0x200469983a70a79 0x13ec34281cf0cba 0x395c328837712be)))) (q (q (q (w 0x2f62236c4af05be 0x1b0c51083890a1e 0xe9a359c68509df 0x3184173474f9a66) (w 0x279e16686850dce 0x19b41cb855109b9 0xe5e32e85b70c12 0x279c1fe87870965)) (q (w 0x2abc28783971022 0x12bc3598d33074e 0x200432886930926 0x2ac40d846d0cba) (w 0x11b63098b94872f 0x154619286511639 0xb34309c1ff15fd 0x358443e83fd13cf))) (q (q (w 0x124c1cb8cb70cba 0x1aca1cbc0ab01aa 0x2094674865d0c02 0x11cc55746b38196) (w 0x1a9a51dc6850d86 0x1ace34286510d66 0x13be342860909dd 0x13bc44d83fd0c25)) (q (w 0x354435865d059a 0x20943598a450926 0x193a309c8430196 0x139c27486c50676) (w 0x1a9c2f58bcd04a2 0x210c328899b18fa 0x209219dc65d0d0a 0xd1452282e70ffe))))) (q (q (q (q (w 0x15cc64386070676 0x124c16684ef0b6e 0x1b0219dc65d1086 0x27a4259850f1c1a) (w 0x124c2538771122e 0xcec44d83fd0d0a 0x21ac452865d0c26 0x2ae06a80ab072e)) (q (w 0x1dd219dc63b1a3d 0xdc42e0895911d2 0xc64668439786ea 0x20141b8833b09d3) (w 0xe5c19d8cb689df 0x1a4c2778cb70c7a 0xcee05580d50ca2 0x17c428789770b2d))) (q (q (w 0xff434286c3155e 0x13be44f887e872f 0x317a055c0ab0676 0x6ac4d5433b9822) (w 0x6dc38187ef0bd7 0x359448488230f0e 0x34aa309c18901e6 0x12bc61446b381e6)) (q (w 0x150c05581090ca2 0x23a65aa80aa8fff 0x1b8a4bbc31918d9 0x222443489ab81e6) (w 0x150c08484af12ee 0x1ffc47485190ca2 0x7323ffc0ab01aa 0x2114665857909fa)))) (q (q (q (w 0x2bfe2b98af98bba 0x31c0798e3d1af9 0x1be4397815a963b 0x18c4d6811703b6) (w 0xe7c1d18e3d082e 0x124c07982cd163a 0x26b20adc6b3018e 0x105c2b985dd1b3a)) (q (w 0x19442dd86b381e6 0x86c08b4b55818e 0x2a2c3c389ad0e06 0x3cc1668909082e) (w 0x2422545c0c70926 0x13dc3c54b95997a 0x56c5f388749823 0x2e525aacb55018e))) (q (q (w 0x35ea614c0ef0a56 0xc644c84c6187ba 0x39f265ec88709ba 0x1a2413a8251152a) (w 0x14040dd8d290c86 0x20fc5498377039e 0x2dc32883190cd6 0x19443f186511656)) (q (w 0x73c0318c28839f 0x2a4c4ac8d28839f 0x157c33842758d26 0xdc40ea88c116c6) (w 0x194405b82750632 0x230656d88888fc7 0x32f40e787e309d2 0x2d540848493095e)))))) (q (q (q (q (q (w 0x1f8c27488688fc7 0x2ac06a87ff16aa 0x15e41ba89808fc7 0x1ffe2ee8d1f0eea) (w 0x346c28c89ab1111 0x1f8c055865f0c76 0x2dc54b49ab91d2 0x26ac4348371154e)) (q (w 0x2ac06a851911d2 0x24c2474c7e30c82 0x24c6077852b0316 0x265a4d5c9f70155) (w 0x221c1b88aa7016e 0x202e295880a932f 0x346c24982751181 0x197c320863b132e))) (q (q (w 0x2306060893084eb 0x23a43f182750155 0x2dc49842759356 0xdc44e38aa71042) (w 0x26ac13a886910e6 0x1f8c31d864111d2 0x2a5a13ac0ab01aa 0x70c05547e38a36)) (q (w 0x1b7e07986de91d3 0x1a144488371154d 0x11dc59149318c8e 0x15241e483a7009e) (w 0x1fbc0cb853d0232 0x245c38187910bd6 0x184c25a84fb0f0e 0x224428d883f1526)))) (q (q (q (w 0x150c24984af0632 0x194435386a501e6 0x12bc63680b71262 0x23a42a181090ca2) (w 0x2a4a29ec0ab04ea 0x2ac29e837706e2 0x15d229ec0ab0fc6 0x21a22f5c31909ba)) (q (w 0x12bc474853d12ee 0x2ac08480d50ca2 0x346c448453d8a86 0x14f431d865d0386) (w 0x2b5a29ec2750156 0x2394596817907ee 0xc3c55781f703fe 0xe245458e3d0a1e))) (q (q (w 0x9d407982cd163a 0x397a0bcc0ab018e 0x13a444846138ca2 0x62c2878d6489d3) (w 0x184c1d38823155e 0x23a63428887107e 0x15d42f5855f163d 0xc641b881d512ca)) (q (w 0x12bc2748d3311d2 0x9d405581090ca2 0xc3a0bcc1790a7a 0x13a607982cd1c7a) (w 0x3cc41b80c11169 0x19746b088dd0c26 0x2ac24981790c76 0x1bea0bcc53d04ea))))) (q (q (q (q (w 0x62c08a855f9bd2 0x3bc30988210182 0x17ae43e88730d0a 0x35413a853d02f2) (w 0x17c442541798156 0x14f62e0857a84eb 0x129c3bd87031bc1 0x2ac063886b0926)) (q (w 0x2ac077817901aa 0x13a2055c17909de 0x154444e40d5818e 0x1f945fb41798156) (w 0x13a628c890914b2 0x13a447786df1025 0x269a0bcc0ab02f2 0x23bc0bc888b0632))) (q (q (w 0x2ac44e885909d2 0x13a6079881282f3 0x5e4055889d196e 0x71e26c81c682f3) (w 0x1d1408b8c091359 0x37e43b686f90e6e 0x173c1918877059a 0x237a2a8c0c70b9a)) (q (w 0x184e2db8877116a 0x124c2a8866f05c2 0x71c40980c70ca2 0x13a60e384e885c3) (w 0x2dc0608e0316c5 0x1b7c20186128dbf 0x204c24983190956 0x71e46a84e9038e)))) (q (q (q (w 0x13a40e382e11115 0x2ac44e817911aa 0x164c18486bc82f3 0x1dfc3d187df096a) (w 0x19045828b02838f 0xcfc445837112f6 0xb8624985cf0b9a 0x269440980b70fc5)) (q (w 0x222c1b882e10632 0x124c28c81c7067e 0x23bc2e685cb0b9e 0xb8632f88df0cba) (w 0x124c19f852b038d 0x71e2e685cb0b9e 0xdc418c84d90ae9 0xc2419e88128613))) (q (q (w 0xb8446a81c71116 0x197432f88ef11be 0x173c2e5889d02f2 0x17941d340ab8156) (w 0x19b419284dc82f3 0x16c432884af0cde 0x20920e3c5430156 0x211406585fd19d2)) (q (w 0x16cc44d868119aa 0x19443378327131e 0x201c44980ab0b62 0x226a170c2df038e) (w 0x19bc4c785b31a62 0x227c43f82e1114a 0x71c05585b10ca2 0x70e0e384ef0386))))))) (q (q (q (q (q (q (w 0x19444078aff1021 0x73c44441c78b62 0x21d20e7c88710d2 0x73c063815b0d66) (w 0xc9419184ab038e 0x16c432881c30cde 0x16cc4c7415b8156 0x16cc6b98868839f)) (q (w 0xc8c255815b039e 0x2ac2d886510cde 0x105c10e89ac82b7 0x35606380f301aa) (w 0xc940e3815b0bd6 0x194433784ab0646 0x87605581c30b62 0x8744488d3311d1))) (q (q (w 0xc9419184ab038e 0x16c432881c30cde 0x37aa0e3c15b0156 0x71c0e785eb01aa) (w 0x1a4c255832302b6 0x16c432881c30cde 0x227c57c40d58156 0x15cc2d88651042e)) (q (w 0x38f420b8ba082b7 0x31c2b98651095e 0x21fc45781c7859a 0x19bc0ad886b13be) (w 0x19b444c84d9100e 0x194405581c30b62 0x35cc43f415b81aa 0x226c2d9886b13be)))) (q (q (q (w 0x226426c880702b6 0x19440e1866d01aa 0x2e3a06ac0ab0b62 0xc8c3ff415b8ca2) (w 0x18ec2d886510632 0x16c40ad41c38c7a 0x150c25784dc843b 0x2ac0e1821c85c3)) (q (w 0x226a0e1c0d50c7a 0x2ac10e865f039e 0x73e06a81c30c7a 0xc2610b889f0651) (w 0xc7443f80c71691 0x197c44d830910d6 0x70c0e780f30212 0x35431e821d01aa))) (q (q (w 0xc945da40d58156 0x15420e1c5b10ca2 0x12ac0e7c88b01e6 0x876249865f159a) (w 0x73e2498319039d 0x1dfc187858b19cd 0x124c166833f0e8a 0x346c445430981e6)) (q (w 0x73c337863b0612 0x70c409821d11be 0x3542e785cd113a 0x2ae32880ab0b62) (w 0x257c22b84e70fa5 0x28ec30487c91336 0x34cc1d38aaf1a2a 0x360a06ac65710be))))) (q (q (q (q (w 0x195c2ee85b51072 0x3fc40541c38ae6 0xfd41ba8722839f 0x15dc2bc80311302) (w 0x15cc32b85dd0b6a 0xc260e788f4843b 0x223416688e101aa 0xcf60558817062e)) (q (w 0xc2220bc2cd039d 0xb34470833d0cc6 0x2ac40b8317111a 0x35633180d48613) (w 0xa343e2885304a1 0xdc442f83d307b2 0x87616f821c867b 0x3fc23e89831211))) (q (q (w 0x6240de84e98fee 0x223419ec519067a 0xc2440b8857043a 0x2ac47080d511ea) (w 0xc0405b8b3a843b 0x14ac07f8417111a 0x70406a88f510be 0x238410e881711b2)) (q (w 0x15f210ec3090156 0xc2632b85771c2e 0x17ec68c81790c31 0x16c420b88f51936) (w 0x2ac470885f043a 0x7cc39183f482f3 0x15cc2ee85790aee 0x26e444683710b62)))) (q (q (q (w 0x87405588e102f2 0x87632b85ec82f3 0x5e22a8c6090b4d 0x2dda0bcc0ab11ce) (w 0x279a03ec16100fa 0x17422e6c3fd0926 0x124c0e088d90a36 0x21e44c789a88ba3)) (q (w 0x205c0bc85d10b9a 0xcf446c45eb8156 0x217c4298c531bea 0x59c47a433d862e) (w 0x205c2f5888d067a 0x1734446433d8156 0xf5c14c89f08bd7 0x263c42b892d0b62))) (q (q (w 0x22342e885eb10f2 0xcf41b283710f92 0x217c40b88e702f2 0x85c19541798156) (w 0x2f4c642433d85be 0x174628784af1ce2 0x5e22f5c3151379 0x24422f6c88d0626)) (q (w 0x1c4c0efc9ad03be 0x1a0639c82ec8c27 0x1f222f6c0ab0bd9 0x2382359c6190bfe) (w 0x2e543718c850386 0x14ac07980630212 0x314a0e1c1790156 0x7a45f146df90a6)))))) (q (q (q (q (q (w 0xdc42d887c5862a 0x21e442b85ed0cb2 0x70e05588e70386 0x1b8a189c3131119) (w 0x354470875d0ba2 0x18c084849301e6 0x3542f5887881ab 0x5e405588f50626)) (q (w 0xb1431040d58386 0x35405588a082f3 0x94447f85508157 0x17f447840d58cc6) (w 0x2ce405541c38bf6 0x15461a28d4a8627 0x18dc319814d09e9 0x13d632886b0829b))) (q (q (w 0xe5469089791b0d 0x181430b45d1859a 0xefc4cf8ad08bd7 0x332a2f6c3951416) (w 0x1ac62e085731716 0x347c6cf826b0af1 0x177432b863b0c7a 0x67c416475d8b82)) (q (w 0x367c13285788fc7 0x202e6a588f48fff 0xca242bce9d0155 0x16ec5958a1909b2) (w 0x15e439181cc90b3 0x194468f86430eea 0x23ea457c5c10bba 0x22d63b889170a36)))) (q (q (q (w 0xca426c8e1b11a5 0x1ac405583b310ae 0x19bc33685dd108a 0x23a63ae86510b82) (w 0x22441cb83890f09 0x7fc26c8887169e 0x222443785b30652 0x19bc358866d11d2)) (q (w 0x17742e088450eba 0x194405583b30926 0x21647078874872f 0xecc166885710e6) (w 0xe5c43486510156 0x236442b888c872f 0x17d42c846b1872e 0x16d470588e10f9a))) (q (q (w 0x15fc2bc83ed0b62 0x1d9470482ed03b2 0x1dc43bb86e713d2 0x32c1a884a70ef6) (w 0x140447a862b1066 0x26cc4cd864313a6 0x22e447384931a3e 0x16462ee86570156)) (q (w 0x1dde1f68db91b6d 0x1543738dfb0f99 0x1ddc2548abf0ef6 0x24ba3bbc0ab0926) (w 0x2c5c0fa80050052 0x140464a86870bba 0x1e261fe87888f9b 0x6d43e683ed12c2))))) (q (q (q (q (w 0x1ddc05b80c7102e 0x16c42da88e107fa 0x9e447a86431b3e 0xdfc52287a1192a) (w 0x22e447384930a02 0xd142ee865710be 0x223443c86b10b22 0x16d4663437f872e)) (q (w 0x16cc1fe8dc68eef 0x7744f4877711c2 0xb8c3b881d903b6 0x129c31582d1059e) (w 0x239c24989d30d3e 0x177432b80ab1172 0x16c0fd42e38b22 0xb441678595157e))) (q (q (w 0x2d641fe87a30c56 0xfb447085b113b2 0x9ac58b87770af2 0x190c344838104a6) (w 0xecc24982e3192a 0x195c05588b911ce 0x32c2c883450bba 0x1ac41bf888d1066)) (q (w 0x21220fdc39710f2 0x140c35142538d12 0x296c25a42cf8bd2 0x13640da856c85a3) (w 0x1a9c12986a885c7 0xcd41c04253948a 0xc261fa830886ff 0x94a1c0c2cd1a41)))) (q (q (q (w 0x76c17243978a02 0x273456882e68b23 0xef43a88753128e 0x1aa603388ba8d3f) (w 0x31f2358c1011be5 0x14e461a47cd8ca2 0x21663308d5e9093 0xb3a474c1d71381)) (q (w 0xf8451542cf8cae 0x23fe24c8d3e91e3 0x292067c023019d 0x1a4c70c40a58046) (w 0xc6e18d80de925b 0x26a1cbc657072d 0x37ac447409b800e 0x24c618a8e28925f))) (q (q (w 0x3a0a4b0c6311a09 0x17040ad496581da 0x1f1632d87c482b7 0x9724bbc3151c75) (w 0xdf44dd425d87ba 0x195c47443dd8cb2 0xc6e32b831a91d3 0x209a04dc1bd0135)) (q (w 0x25e618f88278cbe 0x174c45749819036 0x339c1fb8b2d0b4a 0x197c6f186f9122e) (w 0x124c4c085730b6e 0x1f3460849819a62 0x182426e8a2f12be 0x3a4c643831f0c0e)))))))) (q (q (q (q (q (q (q (w 0x20ec2db8573079a 0x1944257898110fa 0x18f40ad498183f6 0x265e18f815b99a2) (w 0x239443e8adb1036 0x3a6405549a78926 0x124c61e88d29357 0x2b924dec0f30156)) (q (w 0x143c37c8aaf1232 0x3cc0558d3512a6 0x357430189509383 0x214434283050a1e) (w 0x26f432e81ff1382 0x34dc0cf8112860b 0x3cc56d83050a86 0x2ac249869300c6))) (q (q (w 0x214618f8cd2860b 0xe4c3c249519022 0x1e160ff83fd0b66 0x2ac249830512a2) (w 0x271c4104305934e 0x26ac56b8873033e 0x200a4a8c6850156 0x21d41fe895110a2)) (q (w 0x7ec4c089a7060a 0x25462ee89fe860b 0x177445782f30eed 0x387459688de9303) (w 0x339c0fb84a907ee 0x246448b83111776 0x1bec37c852312f6 0x3cc6f18adb172a)))) (q (q (q (w 0x2ac2498063072a 0x2d3c4f988108953 0x269e25784dd101e 0x26063288981104d) (w 0xfb42ca8ac30f45 0x7fc1fe85b30ade 0xbcc40885790af6 0x17042ee88af063e)) (q (w 0x12a4328898102b6 0xc7c59c88028953 0x260625480ab104e 0x56c69a831f1005) (w 0x26ae25480ab0a32 0x2b5c0cf859f1041 0x260443a83fd0156 0x260625489ab10e6))) (q (q (w 0x12a44c089971005 0x221a182c1fb060a 0x390c44844a992ca 0x27042c5808c9303) (w 0x224444588890cba 0x2ac0d68ad70fba 0x2aa254c0ab0952 0x85c4ce47dd9302)) (q (w 0x28624c0c8010046 0x150c26e84a90b7e 0x12a60848651095e 0x71c1a28b4909e9) (w 0x2ac0798cc31166 0x1974349892f0b8a 0x71e25487dd0d0a 0xb34754854314a1))))) (q (q (q (q (w 0x56c2578327100a 0x71e18281c70156 0x12a60d4805f0235 0x13d667082af0c41) (w 0x26020bcc48d02f1 0x31743fe810101f2 0x20144078e7f0a32 0xc4c0558493064e)) (q (w 0x4060ad8305038e 0xb3445783451b75 0xc9c66447dd900a 0x71c18981010fba) (w 0xc1420183050b8a 0x217c1b587a08203 0x223407f8b00838f 0x205a182c0ab0202))) (q (q (w 0x2bf447a4313832a 0x28ba3eec10106d7 0x121c39186170bfe 0x1ddc2bb81f307ea) (w 0x177432c85b50ae6 0x1dec5f087709167 0x26066258594925f 0x2dcc3c2c78511c1)) (q (w 0x2ac2498cc10a1e 0x267608087dd0d0a 0x2eac40b897101bd 0x267443c80ab0cb2) (w 0x3a4206fc101060a 0x3fc06f850f16e6 0x37e3ee86850202 0x4da080ca010df1)))) (q (q (q (w 0x6b43fe43059a8a 0x33dc62e47dd834e 0x3040628023106e 0x18163028250933b) (w 0x3cc66d862b0e8d 0xb7c286899c9357 0x19444d3499d8156 0x2ac4ce88031036)) (q (w 0x26742868e74933b 0x292286c0df03f6 0x265c0fd499d80b6 0x369a286c36b0a1a) (w 0x30440f49a79232 0x1704571481f9002 0x7ec257865d0cb2 0x14340fd88510a1a))) (q (q (w 0x346414885d4937b 0x124c68f8a2f0f0a 0x1e1642f80ab0d0a 0x21e24e0c06b0269) (w 0x14340fd89bd0f0a 0x16dc3038c868a1b 0x30441047858ae6 0xb4469c49bd9006)) (q (w 0xb460ff852b01fe 0x2e122b4c4830ad1 0x20ba4e9c1ff0b66 0x30407989d31166) (w 0x2ac1ca881f0926 0x15742f5881493cf 0x19b464a84f709fa 0xbcc2bc863d0c86)))))) (q (q (q (q (q (w 0x22bc2e0815b145e 0x26f44f386510bba 0x37c2cf881f1ce6 0x7ec4cb81fb0a1a) (w 0x193c00984a2932f 0x257c3e682d709ee 0x343c3048a2f04a2 0x15cc2db8785190e)) (q (w 0x128e32e86850ca2 0x128c69b80c11021 0x26f41c980ff13a6 0x124c34984af103e) (w 0x271c35780ab0a86 0xc7c65344a38d0a 0x37c0fd89970946 0xa3436344a38a1a))) (q (q (w 0x14dc24086010c3a 0x1e844cd8bd7145e 0x207e2ee865710be 0x23d445982d111c1) (w 0x217c2868493103e 0x7ee0fd84a310f2 0x128e6d78a030ea1 0x2222286c0c713f1)) (q (w 0x1944635481f93e6 0x31c28688909167 0x2ac74d88048a1b 0x257e06f8e4f0a36) (w 0x16c426e88b30a19 0x257c063888b011a 0x7ec06f84af1c9e 0x13d2286c0ab0766)))) (q (q (q (w 0xe5c280869312b2 0x2342d88e57107e 0x14340fd80c71116 0x177427a495f81be) (w 0x204c09185b1072e 0x1434280895f1002 0x37c72b81fb0156 0x13d6193815a872f)) (q (w 0x7ec20181fb072e 0xe5c42b88d8872f 0xe5c67d88168a1b 0x23640fd80ab0636) (w 0x2ae1cb850d111a 0x23d418d81c71909 0x37c286888d0156 0x3252055c39703f6))) (q (q (w 0x2ac06588330a02 0x105c47a868501be 0x71e1cb888d072e 0x32141be8e4106d5) (w 0x7ec10b80df12e2 0x71c32c80ab072e 0x37c05b8ddc8a1b 0x14340e386590156)) (q (w 0x321418d81fa8157 0xe5c0e380df0156 0x37e22483f48157 0x15cc3bb826b1b3d) (w 0x396c12580d4838f 0x190c31a86a681ab 0x92e1a88d4a83f7 0xf6218dc4dd13e5))))) (q (q (q (q (w 0x942134c3d304d2 0xd94629428d851a 0x1436163861e872f 0xf7e1ef83e10965) (w 0x9a61bb81bb04d1 0x12d20d4c1a91495 0x220a24cc5230932 0x368207ec6d501fa)) (q (w 0x7e452144b38936 0x1b474743a38746 0x257e193833690af 0x1f224b8c6570eed) (w 0x265e1eb83d90522 0x26f6192831f10fd 0x4544e3c73919e5 0x71e2da81c693cf))) (q (q (w 0x24fa4f8c5bd13e1 0x24fe1d280ff14fe 0x27de12382490761 0xed61ba83a70769) (w 0x19741da8185074d 0x274e07f89d2830b 0x17962f282670c39 0x19b24fcc2471575)) (q (w 0x1a0408d49ff8eba 0x1ce639c89528d03 0x1d1c18786291301 0x16ae74b85aa92a7) (w 0x26064d5862d12a5 0x15d61b883190ae9 0x3a2a239c4730c39 0xd961b287c918a6)))) (q (q (q (w 0x279a4d5c53116e5 0x942500c0bf01e6 0x1a2473d8e5b098a 0x28ae2e185dd0c86) (w 0x1c6249fc52b127d 0x3cc4c04a5185a6 0x35024c0c1ff07fa 0x211a52dca030df2)) (q (w 0x25744d988450c86 0x211e2e085dd192a 0x257615287530775 0x296a53fc0b7022d) (w 0x2602545c3950a56 0x11e421649818b66 0x62c08c4a9788f6 0xf02557c06301e6))) (q (q (w 0x3fc45b4abb853e 0x2afe28c88b7874a 0x94255dc3991575 0x75441f4ac3856a) (w 0x220c07b80fc83ab 0x3f673586b481ef 0x16aa35ac0f91ba5 0x187a2d5c3f70962)) (q (w 0xfb458b48839876 0x3a624d80e895a3 0x21a224dcb670269 0x2b964028adb9302) (w 0x1fae0d381af0fd5 0x141257cc39510f9 0x112c2ae8aff89da 0x2c06051817102d2))))))) (q (q (q (q (q (w 0x25fe4bf85bb18d5 0x20f258bc4d318d5 0x17f45cb483d89ae 0x2c7e31b84c6963b) (w 0x314a591c0c70229 0x373a1a1c3d10686 0x29c44b4b3983f2 0x169c52a85a49677)) (q (w 0x2d3e2958cb894ab 0x1a6a5aac36118a5 0x276c0f34a6394c6 0xfc44ea41e78e02) (w 0xa445b049d583ba 0x1a1c27b8c9496b3 0x2d8e025841096c3 0x22121bac3751959))) (q (q (w 0x2ac4664b678156 0x11be237861c96ef 0x232a02ec05d1b19 0x1cc09e4b858156) (w 0x19242d7407381c2 0x28822d7c667098e 0x2d440044a218cca 0x2d6c082810300e6)) (q (w 0x140427e84d50382 0x2d445eb407389ee 0x1cc26a81c1064a 0x2d6e2998bd680e7) (w 0x3a945c5c6511aa5 0x159c29789bf1ae2 0x38da5c7c1c109aa 0x1cc5c74b97890e)))) (q (q (q (w 0x120e2418bd680e7 0x13540e08b5b0ad5 0x120c0394b5b9716 0x2e3c5ad8b8f1716) (w 0xdc40ea86de80e7 0xb7c32c8df5062e 0x2de4009407380e6 0x304c070811d0822)) (q (w 0x31a426a8e6713e2 0xf5c14c89fb16b2 0x7040398321055a 0x4762438d7081c3) (w 0x38607081d589fa 0x32c241c9cd19e5 0x1f0c166830d0e8a 0x32ec0718103002a))) (q (q (w 0x31a426a80e1026e 0xe241ec834513f6 0x1cc19082ad07ae 0x2b2c0e440158382) (w 0x7041568b59002a 0x56039832109aa 0x75421e87c91351 0x7041908b61002a)) (q (w 0x18c458f401580e6 0x7045a8801480e7 0x18ec5d7401589aa 0x46c00c84ac81c3) (w 0x25ec3cd8703018a 0x101c4b141d58f26 0x5c08a443d8c0e 0x23444247c38232))))) (q (q (q (q (w 0x15cc2db85a49353 0x26f444649f18cbe 0xd7c02685d49597 0x16461ad8590963f) (w 0x131a5adc5bd1b21 0x15f25bcc6410c9a 0x9d46324b8b8b6e 0x6ec59e83d284eb)) (q (w 0x2e862698d2c971f 0x23da5d5c315193d 0x30e44024baf82ca 0x14ec29c8e36976b) (w 0x15f4693877497a7 0xfd25f0c5c10ca6 0x15f42bc8453000e 0x75c32981d10b82))) (q (q (w 0x17744b84be390be 0x15aa5fbc1d112e3 0x7445c64c0989aa 0x2f46ed4b8d83ae) (w 0xb341fe87469823 0x1e62609c1ff0926 0xc946964c2999a6 0x30f62328410986b)) (q (w 0x103a604c5351811 0x1a0a0ebc1d703a2 0x1dcc673440f873e 0xcc61988a088d07) (w 0x1dce33084d3098d 0x1b2a41ec3271079 0x2942634c2cd06a6 0x1f0c5de830d00a6)))) (q (q (q (w 0x1f0e2d08a230232 0x288e05c80c50db1 0xf62528c0631b1d 0x2c8a364c3d30d92) (w 0x3544b14c6d832e 0x16f4321868b0d1a 0xe1206acb730bf6 0x16f619a82470752)) (q (w 0x258e03580670f39 0x1a0e24986831221 0xbaa643c9251c8d 0x2a8a54fca9f1512) (w 0x27346434aa3835e 0x327e1ae8cfe990f 0x32b6055849311ee 0x72a65bc4071639))) (q (q (w 0x72e123826504de 0x29b2132c1ff15cd 0x261c5514a6d8b82 0xff44a9498788fa) (w 0x40408c495383fe 0x2ffa551c053040a 0x13b40ab4ae780c6 0x118c2fc415782e2)) (q (w 0x13b61a68b3888c7 0x5ae0b5838302e1 0x2e2a1c1c52f0c7d 0x2c225c5c6530ae6) (w 0x17044ff4bff89ae 0x1e6c6ec879293ff 0x1973 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139534415212847257),(17,67),(25,59243416400319521383055493),(30,13208337187768711176199),(32,999917878961578119),(37,9076798002144061571207),(40,10330361342607443001351),(46,1261030437330010129),(57,1103503968993730758),(62,47189743978921096183509525336372183057),(68,544759511306622050728527675525),(70,761166618121920564),(77,58337533764408135539343493),(82,15717068780757343856017412),(83,69827377766487),(85,2072663),(86,1121530462063632537),(87,1121523865665151129),(88,1842008535035191302),(89,9076770979996205637767),(93,15089733905814147612676),(103,15717068780756244143063044),(106,1148544913472037026),(110,6678405983748827086872),(111,14027366532),(112,1130522268155822230),(114,1261025489527668755),(116,1540282755445891091),(123,14648255077280830210052),(126,945896811412547758550583722047),(128,154484739457046),(131,136905707823257),(135,1139524516520935581),(136,9076798003793396162695),(137,3025410157021814226952),(142,8302025743298578620569),(145,761166618121920577),(159,1139547610493419735),(163,47525620721578902731620965680362438670),(166,9039904516195933970589),(167,38387453493361538668937248),(170,1013430876934611104),(171,465521675725580317569332691084),(173,16980582584),(177,1121530463204942039),(178,1148554809681100897),(179,17114833084),(181,5111711971772587458231506138464396),(188,1062977070509138065),(192,1176501089039917271056484411686916),(193,214020291254243630300654520572190951057104303491694596),(194,9408979025199747293346),(195,9187491980683265704089),(212,1261043631469543441),(225,1076487319165960318),(227,9003074084488598683816),(228,65289115463598735545761925),(229,1144041864137384101),(230,13691822245),(231,8523538482),(234,194065949990917),(235,134155989524643),(239,11364509429636018675716),(240,1315079681783144452),(243,1932092070575652884),(246,129757942939685),(250,810742502202318980),(253,139103456428220),(259,252559716987521837668862312452),(262,9334881263145278742681),(263,16712122584),(264,75264709141079201391853694),(265,126455112851590),(266,126455515504774),(270,139103792021668),(280,1950076232515371028),(290,1769972931565568044),(293,572010483352510493),(295,1540300898059345990),(296,102266259734690),(297,9335151500564068843677),(299,12101532540045590077457),(302,69288585408782522599772922436403740678),(303,1878069767647412269),(304,468419446592536584),(306,1396172512890789910),(308,626471412655424642681155109021),(310,98967322140813),(314,7748497032860723172618638864425054),(318,170427591024662),(319,12101532540045589946385),(320,1648378493358686257),(322,15089936610131060293671),(326,860289795288826018),(327,9408965512751396298927),(341,11216408561937858002960),(359,139104999809181),(360,572013783364026409),(366,8560118005452541927560),(368,119307212955735),(369,9187491979583754051737),(379,846777897163456660),(384,76471679362599595298521236),(386,614083548268930287712825688198),(387,15237560097920201842711),(388,76473118397801174584852612),(393,136349642924065),(397,9187577554025062252696),(407,1139547611432681641),(408,8302025742748419883142),(411,9187577554024525136041),(413,609138741206458775317888958598),(414,1116994422614433833),(415,1878068121400131637),(416,11806353092076256960529),(417,619028357324096069213833412762),(431,17114652870),(434,76473265890690621108625570),(437,17047683159),(442,139102986444973),(445,9408978994413287415970),(447,7084410015749225414812),(448,169329153187869),(449,9076811514592278274198),(454,1783483730917580844),(455,14905541226988472623148),(459,1139516821281841314),(465,1396185707030372393),(467,1148524020670759074),(469,9408979023552426016954),(470,17047224511),(471,631407757753825344061393076372),(474,9408979023550479835298),(475,4686035998007800414273),(481,1000352269719158943043914375200),(486,16711999704),(493,80273342496835),(494,1139511872942481555),(495,188022797295683),(497,27381252195),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(506,13691822212),(513,16711590057),(514,463918595878305799),(519,210015244632123),(520,126457663250566),(523,8523538485),(525,19647332235236435579535368),(534,15053020595190753755202),(536,923326993851793540),(538,16980402364),(539,932334193106534532),(541,986377388634980484),(542,9408884439714182652111),(544,1711554783766782029),(546,14021164875007729827884),(550,130857454641328),(559,115465402853049207104331808),(561,1648386740300013614),(566,9408947491206262562978),(567,1062963875161890992),(569,1062972121566273712),(577,229252201357332),(588,1540300897656692758),(589,40878466961410820707698436323297886343),(592,436886549196644360),(593,29319919505389520752607257),(596,1261043631469527057),(597,1121531562716307637),(601,188022797295635),(605,7563957791726800871560),(610,1062977069301235887),(612,999917878962077846),(615,11363464594523139842073),(625,186923352809492),(626,9335151509364054392996),(628,9150233632238901846048),(630,20771337532983820851159295846537904132),(631,1139547607807819828),(632,11806353092076257116189),(634,139104932405401),(644,138553499295900),(646,1071984268623224977),(649,119688342092277903713206338),(670,136905036955812),(672,1148545462288638128),(678,1585320401457250321),(680,103912372445249),(684,8191327264457945718919),(687,18858303508),(692,8302034753246746378385),(696,1148557009912430780),(698,1139547609419489461),(701,129757942939812),(704,421971238626495623837598853285389619216388),(712,11363757328498919055401),(715,13208364209916567142441),(716,13208364209364596580390),(717,1261043631469543432),(718,1062976519612530855),(719,139103321890973),(720,3449113),(721,11806479192864883712025),(724,1071984270166769830),(725,6288156113757567189795192640692274),(726,99517144965267),(727,71939609662750368669941926),(734,9408974489714014150812),(742,56630687735849),(744,4685936901221530279965),(745,1139542110049312935),(746,17114652838),(747,1144052860663316666),(749,200118431744044),(754,1139541561568633005),(755,68727664451613),(757,1062977069368598703),(758,4685896368825353682976),(759,1148555905367113890),(763,1648378493358686254),(764,1648386740299874350),(770,1076474122878681250),(773,4848067889464883355353859535077400),(775,1144045712428351662),(777,14316060539023584862212),(778,1117016417478754461),(791,1441205211435089980),(799,9076798003793396162710),(820,140204444541154),(826,136904768684216),(827,9187523502578430640168),(831,208915598417979),(832,18135842811238431282331656),(833,391851654515171353),(839,74357940935341591244529842),(840,126456656355462),(847,314465182133603519358027825172),(852,9150274191577006022788),(854,1540284404713701401),(856,391858250913751047),(857,626468995062089370050976153762),(858,1787976885251268612),(867,140203706269886),(868,7121289991448763343008),(869,2398355985747843219478),(870,1751936540138848260),(871,170432825442329),(872,126033542186047456325828627),(873,22817570867),(874,1787965337157812228),(875,227053312294950),(876,1823994134176776196),(877,1842008532686258180),(878,7748447747163028619411),(879,1139516821214732450),(880,140204444541112),(881,463922444504473622),(882,369312763308326932),(883,3547445),(884,1544788004340932633),(887,3481873),(888,1751958533056086060),(889,14942340130748496445506),(890,65289927187903518518485139),(891,153933305774088),(894,136904298537113),(896,3514649),(897,3547417),(899,127556503576740),(900,3514653),(901,3547421),(902,170430141308981),(903,3514655),(904,3547423),(906,3252517),(908,262463237744553761983627837444),(911,13023869716791220813832),(912,3481897),(913,139101979844796),(914,3547433),(915,15237560095721782919194),(916,1860038328989302809),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(924,11400524722452163641364),(925,360326457660178440),(926,1139538264174731440),(928,421967749342159461738097653846165642330116),(929,2548009),(931,3210102802481169088534),(934,3547447),(935,1148557006153965730),(941,3547457),(942,1139547611499757736),(943,139103792021700),(945,3449161),(946,3481929),(947,3579091724402914983968),(948,14610298737421724516418),(949,80273342496875),(950,1878068121400131634),(953,9187491980683735875782),(954,1121526065158439108),(955,134156258173092),(956,68724980097053),(958,9076897086833086128283),(960,193520556818509),(962,140204444541135),(964,1540300898461999186),(965,981897982156013608),(966,864771401797632064),(967,1134987379439861884),(971,235851753979921),(972,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(976,17114833116),(978,3449191),(979,3481959),(980,886442145340542819275419435046),(982,4021867631414518071340),(986,208915733127228),(990,684627416702812184),(991,1860053722890649650),(992,1008886589873487968),(993,8539156906375245376196367035342870),(994,1044941229039984809),(995,572024229395562561),(996,1139516821281816738),(997,1134992872366907445),(998,1148557009912176828),(1000,229256563556412),(1001,136354073264332),(1005,257506036793998641153001570312),(1006,702645111263600673),(1009,8264843959344669401113),(1013,702640713217089569),(1017,1139547611433074872),(1023,73753182904654541010378920),(1028,1144037465621381325),(1029,1144050651304042556),(1034,981897982155882520),(1038,1013431976445812881),(1039,9187577545775771336756),(1043,139104932913336),(1044,4686035996358532931609),(1052,139101979811997),(1054,9408979025201223508121),(1056,1148554809747972277),(1058,1139547609687818408),(1059,1139547611298758824),(1060,1148538315932745878),(1061,9187550532977523703905),(1063,1148555360644874430),(1064,140204444131481),(1065,16980082875),(1066,130857454805197),(1067,1116985626589282441),(1068,1139547610023649464),(1069,1148557009711014095),(1070,7121271971546185244697),(1072,237503035449404),(1074,136905708019881),(1079,1035926876180766772),(1089,106394253821198330204241952),(1098,810733703222796349),(1103,1139547607808778304),(1107,134155586609321),(1108,1013431976714764495),(1110,1148541614803321039),(1111,16980582588),(1112,391848905736101908),(1113,1148557009912398040),(1114,1535784104292442194),(1115,8523595863),(1117,136349240836228),(1119,69823657410009289765077124),(1120,69824827072537),(1121,9408708773486836179104),(1125,981902380337037398),(1131,1008926177124515936),(1140,16979927203),(1142,1387137825643986969),(1144,3911083585281550499844),(1148,175926223011869),(1149,1540287703718486098),(1150,12618036870511105556559),(1151,188022595969049),(1152,3579028655863706583048),(1153,3579091706258489769992),(1154,1720444885033271358),(1155,210015244755038),(1156,188022797295638),(1157,1711554783767003204),(1158,4685909895567288565780),(1159,463924093771915289),(1160,169328817643545),(1161,9002880402216092672153),(1162,9408812373322977894598),(1163,3383639),(1164,3383607),(1165,2547993),(1166,154485544861718),(1167,2287634973514098982932),(1168,279252316102795286),(1169,210015244755041),(1170,3416445),(1171,4612235510914549776416),(1172,3210102799730980626452),(1173,140203706269907),(1174,1139518469944688692),(1175,12581147889260707692582),(1176,77077212224100530763669666),(1177,1148554259522642124),(1178,1589840493758890006),(1179,126457663250575),(1180,9150274186628532019249),(1181,262463237744553761984097738756),(1182,170428463489046),(1183,69824827408437),(1184,1148557009912430812),(1185,22817726484),(1186,9408839395470833500310),(1187,3383679),(1188,4686035998007800373308),(1189,572025877991792700),(1190,4612235510912603635741),(1191,6912925716),(1192,76473782561668017671315637),(1193,3837386685925317484566),(1194,101715093749800),(1195,8707854093673433104436),(1196,130304208502836),(1197,16443154556),(1198,125730683595907181408682001),(1199,9187577554024525013145),(1200,1112516663658848420),(1201,7895895594564756512854),(1202,4362510361),(1203,274854729019115366590001463342),(1204,1013431976714281105),(1205,4686036005155297280032),(1206,1148545463832068262),(1207,188571747647508),(1208,16980435108),(1209,4612235486722340978717),(1210,14832672933),(1211,70124818832140790737944736),(1212,1139547610426024089),(1213,3416405),(1214,436900846404632596),(1215,140204444541144),(1216,56630687637529),(1217,1544788004810915872),(1218,3514721),(1219,3578961117263532654609),(1220,1013429776952918153),(1221,11400380605617169367072),(1222,1878030185027371028),(1223,101709120864280),(1224,1139547611432943800),(1225,3449173),(1226,115465033918161135642271766),(1227,76471679362596846855012512),(1228,101715093651496),(1229,1148557009576886460),(1230,128758156608456365703134519302),(1231,3137857),(1232,2398355979149968146454),(1233,160950945671151468505186172948),(1234,1112492474403037332),(1235,1860056471401119782),(1236,7896017204396461719604),(1237,1148555359436939483),(1238,169328347742233),(1239,136905774579798),(1240,136905640345652),(1241,16980345020),(1242,262470492037476332793191841836),(1243,1121530462735098040),(1244,16980549684),(1245,9002857885867424587923),(1246,1121498022309003316),(1247,1013430876934627488),(1248,65287897906426778783719557),(1249,193520556580881),(1250,127555160875089),(1251,154485410668564),(1252,68723503702036),(1253,1139538264241840292),(1254,3416373),(1255,139102986543292),(1256,139101979771037),(1257,463918595878404137),(1258,3025504746359159422981),(1259,436893148883714068),(1260,1878038432035807252),(1261,3514709),(1262,1148554810553598136),(1263,1121531562716209321),(1264,1400655221797306397),(1265,7895931627206777421888),(1266,9297861642867513679925),(1267,2213847997219260776468),(1268,3383655),(1269,572010485097414688),(1270,139104194724048),(1271,9335065933273479381197),(1272,136905171460294),(1273,136905574113496),(1274,1148554810553467064),(1275,17047216301),(1276,12886466733),(1277,9334921797191997825177),(1278,68723033915421),(1279,9335174031759163949224),(1280,3210003713942310068249),(1281,1860038328989499417),(1282,4686035980413802266662),(1283,1396185707835703334),(1284,117661570228358),(1285,4685765761686709780512),(1286,65288783381671362859958405),(1287,2109531549725444853037173026586632),(1288,19647332203721134262427668),(1289,1387154318989631508),(1290,193520556818497),(1291,572025877991907393),(1292,1121530463204991192),(1293,1441221704109391904),(1294,8781695128560922337447),(1295,69822545395737),(1296,1148557009174118615),(1297,1823994134646661126),(1298,3137847),(1299,4686022485557972975654),(1300,1135011022027219100),(1301,1139548708326940834),(1302,572017632325673008),(1303,1139514621721690274),(1304,3449129),(1305,1720444885033271361),(1306,210564866326588),(1307,4612235510913610252320),(1308,169328817643556),(1309,1148557009710866622),(1310,2793801),(1311,572025878662758438),(1312,1540300898461999129),(1313,170428463489062),(1314,1139514621251829917),(1315,4686022487209387999264),(1316,11843278096073809510436),(1317,1261025489527685137),(1318,209465488941153),(1319,572010482547007513),(1320,1261037035473543190),(1321,95668787273862),(1322,74357719601440902301991080),(1323,69827377766480),(1324,3514711),(1325,3468379734763265794056),(1326,572025876515127325),(1327,1396185707835727910),(1328,186922480082973),(1329,114856734558500736306462780),(1330,193522570108960),(1331,76167935017930528055935000),(1332,68723839246361),(1333,7564052382712339865754),(1334,1121530462802124996),(1335,869299193499615293),(1336,188022797295686),(1337,136904298733721),(1338,19647332235247982129446932),(1339,130857454665901),(1340,1720444885033214017),(1341,228702781087782),(1342,571992889354297352),(1343,1261089810957910024),(1344,9408970004258610659534),(1345,563017029469569044),(1346,68725315641373),(1347,101716705206406),(1348,68723503685652),(1349,572004985794142216),(1350,1071984268556165296),(1351,1535745066797269000),(1352,572025878662783014),(1353,98966515687445),(1354,869298093920936096),(1355,15053020599039849799746),(1356,73753035303646266628481146),(1357,114907488952417),(1358,1711554783766609940),(1359,562982942327210004),(1360,563017027657572372),(1361,3800254476759400103943),(1362,1878069772278186061),(1363,9187347846801680384148),(1364,1950128462002274342),(1365,22818234436),(1366,208923115102330),(1367,1261055727171248153),(1368,108210298332288151586324518),(1369,257522661627167870579594543126),(1370,1148554810553204905),(1371,869298644079460514),(1372,851279847053607069),(1373,11806488200064071442464),(1374,1265559329550417942),(1375,8523620439),(1376,69825498357785),(1377,837766849014022289),(1378,92368640614409),(1379,170430141308966),(1380,1396172513494769689),(1381,833264897378222132),(1382,1121530463204991160),(1383,864776896871931929),(1384,1139540462862106693),(1385,2287567419519688425480),(1386,2793753),(1387,391851652635893780),(1388,4685864852974482112550),(1389,6641584527903524552729),(1390,1261030437799796743),(1391,1396172513696096278),(1392,1148557009711120574),(1393,75264709168100798686216344),(1394,6641584554842633461812),(1395,10920940922624901677081),(1396,5172640922157994983524606187921570),(1397,1540278906014556182),(1398,1261030437799796758),(1399,572025876515356704),(1400,153933775577096),(1401,4611978786491584528416),(1402,208915598377011),(1403,1400667318371532822),(1404,1144006668691431464),(1405,13245230641827243393032),(1406,1040471),(1407,1135030266232406171),(1408,41875083615627495819983196100263772296),(1409,9187325324955051303060),(1410,22818234450),(1411,26297162157932335048474646),(1412,9187586561773535666329),(1413,292754868647698440),(1414,314470321470415540720478142508),(1415,1337586683192967176),(1416,1148538315999994054),(1417,10920940892388331929625),(1418,7748766872050519959116362566647870),(1419,9408961008055076266199),(1420,58337681387915715420618897),(1421,186922815430681),(1422,1108013067185807558),(1423,17114652807),(1424,77076142290422957662797969),(1425,1261037034869563414),(1426,9408708773487171616928),(1427,869299194036486289),(1428,262466865186185465618499870747),(1429,136905574113464),(1430,136904701427878),(1431,1535784652907249672),(1432,1121520016703291573),(1433,9076811514592278274246),(1434,1711437685778194461),(1435,74357239909522245437104278),(1436,262463237744544753136515039236),(1437,7896071224503520993344),(1438,869298643609600157),(1439,869295895300382880),(1440,68009198625294443101831325),(1441,7047444454062500708488),(1442,136904701575352),(1443,7969822193993922060423),(1444,56630687481876),(1445,170432825565209),(1446,8523849815),(1447,22952271959),(1448,1013428677844263072),(1449,8302021240249377882269),(1450,869298644079485090),(1451,1144052858179518559),(1452,869295894897680544),(1453,76473819464162810965336226),(1454,1121519464866627680),(1455,1121523315909263513),(1456,16980386011),(1457,609136020754362200886062203079),(1458,9076843046387409543207),(1459,139102583685172),(1460,846777897163235461),(1461,139105000128700),(1462,126458199326803),(1463,1148553160883462334),(1464,1022420481855627428),(1465,140204511650014),(1466,1022418282630906004),(1467,16980574422),(1468,999917878962077875),(1469,8707800057628622971040),(1470,9408852906269715513494),(1471,127008023036070),(1472,12101532530699741241361),(1473,869295893890195517),(1474,1139530566855147724),(1475,828761849185075333),(1476,175928370536496),(1477,136904701411492),(1478,16980148387),(1479,68009198652320438912565405),(1480,22952026199),(1481,8301827554674377588872),(1482,3468379712770348843016),(1483,8302016732800855998516),(1484,1720444885033402430),(1485,14093884498192760496193),(1486,11438129878859730870294),(1487,1130537662727880868),(1488,1121520016703291561),(1489,186921540362265),(1490,306262368525139988),(1491,306262368525123592),(1492,1387177408263856148),(1493,7121258456904314945672),(1494,1787965337627713540),(1495,76171514154723913533194337),(1496,193520556793888),(1497,136349105725449),(1498,54407270264842463094243336),(1499,153933775577107),(1500,4686035998008270110752),(1501,170430141284371),(1502,170428463259667),(1503,1585336894333083680),(1504,1148557008100319422),(1505,186919459913733),(1506,9408956492909435797708),(1507,9408979024651467980990),(1508,34087008149524),(1509,13208337187768711561257),(1510,981897982156210240),(1511,1589840494832894014),(1512,1130525566757953671),(1513,9408843898519966613556),(1514,9408965508355497582782),(1515,1139547060267884750),(1516,51682885484597),(1517,32038895664264827462058000),(1518,194066554028057),(1519,1148557008100319295),(1520,9187496469987362930820),(1521,163),(1522,114859759342582637286236192),(1523,56630687506452),(1524,193520556818457),(1525,1261030437799796741),(1526,1261030437799796756),(1527,1148541614467260561),(1528,170437120507942),(1529,1148545463832150192),(1530,1099005867595169941),(1531,16980435107),(1532,12101532530699875459097),(1533,11806488233050628382752),(1534,1441220604597854240),(1535,9187586561773468557465),(1536,10920940888539839766533),(1537,14021164875011286728748),(1538,1148555359436914878),(1539,1441187618108071968),(1540,9408852905719489626265),(1541,175926222913568),(1542,1391629878721429524),(1543,153933775577108),(1544,1787965339506745350),(1545,463918593932075030),(1546,1148557009576493229),(1547,32947139699609123953328172),(1548,33551602663459632861003820),(1549,14905446628855839596585),(1550,38387896201692564689485856),(1551,257511175503540295367743766536),(1552,55617266207344130883035289),(1553,1724914395572043808),(1554,108202698242201285109817351),(1555,22817759300),(1556,9187307291312135372926),(1557,1535794549719973938),(1558,1540287703248683030),(1559,1139547059999326365),(1560,9335151509363249086651),(1561,9408947485158948569250),(1562,1121515067424448665),(1563,62871780364736985262334088),(1564,571978045544669192),(1565,1585381974309847072),(1566,126457864577158),(1567,170982581968993),(1568,572025878662660121),(1569,170430141087763),(1570,14647975838707683164185),(1571,572025878662840352),(1572,1441221704109490201),(1573,2941239),(1574,122408425186410819356295234),(1575,136904701386933),(1576,34087008182297),(1577,106115355779234),(1578,9261364504478491115668),(1579,9076798001593969074199),(1580,869298094524858513),(1581,175926223011865),(1582,572010484829003798),(1583,74357498236005667501834374),(1584,3911115110478472429574),(1585,1144000075715223573),(1586,1720444885033402462),(1587,1148555360443285679),(1588,4611978786491584479254),(1589,1148554810553598168),(1590,1261061225534660630),(1591,77078356174464369454448802),(1592,170428664791062),(1593,170428664791065),(1594,193520556695584),(1595,574473698510493251341944684678),(1596,1396172513696170031),(1597,1396172512689307655),(1598,1148557009576632508),(1599,208923115102268),(1600,9187487472683981283480),(1601,170428664692761),(1602,136349912072213),(1603,1878069768117198884),(1604,131407076188294),(1605,968373436022988947),(1606,136903627546777),(1607,1585320401456857105),(1608,1585320401456799761),(1609,9408852908468806017232),(1610,16980590812),(1611,1711436585125961788),(1612,1544804499364626494),(1613,1148544911525945506),(1614,40878426359450087458638480498427609236),(1615,562995036955230237),(1616,127557107744932),(1617,127557309145264),(1618,140204444418232),(1619,1148554809278136473),(1620,139652338819167),(1621,4686035996356855111709),(1622,9371513490829813891101),(1623,119687567256963715040862274),(1624,1121531561642467481),(1625,176476179898393),(1626,16711876792),(1627,1108013067185873103),(1628,194068164812829),(1629,7969822190145161560199),(1631,1099005867595309229),(1634,69827377766417),(1637,136905037242564),(1638,136904700698693),(1639,1540287703718486038),(1640,16712122552),(1641,17114800312),(1642,136905171460193),(1643,9187523506980571775128),(1644,68010231742057156204273716),(1646,1148557009912316094),(1647,869299194305118383),(1649,14020966716623856967712),(1650,9408884439712303276198),(1651,1540278906820018201),(1653,9076770979996205965462),(1654,1148557008301646014),(1655,11474370266987869519910),(1656,8302034753247350628505),(1657,169328817643540),(1658,1071986467646464175),(1660,70124818809619494066225312),(1662,1013431975707672733),(1664,140202632265903),(1665,8302007728900203028615),(1667,53332153090077),(1669,1819512527936544812),(1670,7121298999747529646233),(1671,1139538264241643693),(1672,123159866687513),(1673,846776247090618516),(1675,1148548761964372158),(1676,140204712976574),(1678,1711436586065338413),(1679,16980590780),(1680,1387144422915194909),(1681,1121530463137833175),(1682,8523368657784919343254),(1687,15237506058024618049574),(1688,17114800359),(1692,170432825843750),(1693,8301904132363334844569),(1696,1261055728781828104),(1697,391851654045237273),(1698,1116979029519540358),(1699,4685909895567288565785),(1700,572010485298765849),(1701,69825498456124),(1702,262470492037476332792856092678),(1703,391851652635926553),(1705,1121530462063829145),(1706,1319590975911280644),(1707,1261055728781828116),(1708,140202632405182),(1709,71945804071843358302318007261224648710),(1710,1148557009912447198),(1712,136905774579814),(1713,423386195876323348),(1716,9335047910074916995096),(1717,122113314174702019414401056),(1718,7121298999746992775313),(1719,76473561164705936614850716),(1722,67103352950413652806238343),(1723,864795044384989340),(1724,119687567288493311217205314),(1726,1396163717401845785),(1727,1540300897388216345),(1728,136905037242437),(1730,9076870068535266394247),(1731,1396172513494868009),(1732,1261021640901402632),(1733,31132127436007019819221000),(1737,1148555360645005502),(1738,1148555359906750654),(1739,1540282755446259737),(1740,208915733127276),(1741,13691822229),(1743,73753182904654541010337960),(1745,841825523876198499368908808213),(1746,1261055728781959193),(1748,1139540463197847709),(1749,2576128492272046993798198600974340),(1750,238050777505840),(1751,11806353092076257017881),(1752,208915598770267),(1753,1396172513494843433),(1754,572025878662881333),(1756,20737351700),(1758,22817726532),(1759,1878038432035807257),(1760,170436315299878),(1761,170428463538214),(1762,12102005474083972915225),(1764,2150098845719447346883892655210500),(1765,193520556679200),(1766,1338760365869130634451910846971913),(1768,1878069772278227021),(1770,792375319292019495444523851813),(1771,235851754487837),(1775,63475284052849770200481939),(1777,1261055727171215380),(1778,1720444884832075841),(1779,732948758678933967724783665156),(1782,114861382656092463096758337),(1783,22817685581),(1784,139103321989277),(1786,9335065917328211706009),(1787,13154754729),(1790,123315119627687931564097602),(1791,472924530878593241725456924680),(1792,7121289988698641997972),(1794,563008233376587829),(1795,188022327492615),(1800,134156258173124),(1801,9335065932723052249140),(1802,1148556451766411303),(1806,3911115115426409390098),(1807,1261021641035644935),(1808,869294245831483545),(1809,423386199231971366),(1810,1135026966690889852),(1811,1035947774888738918),(1813,1148544911861424294),(1815,27985616978),(1816,9408708777335999340706),(1817,1013431426018943123),(1818,154487222706229),(1819,981897982156111924),(1820,58337459990954185596313753),(1822,1400667314545934356),(1823,122601385500725),(1825,47833118318617),(1826,1711436585125814325),(1827,14020912673427993042980),(1828,27985068109),(1829,14905446628856040955950),(1830,6198808639032118452264),(1831,1008905282778824725),(1833,139103791775908),(1834,139101375635620),(1835,98966516727829),(1836,614085967227482249434072514696),(1838,9408965512753544028359),(1841,1134990677303287831),(1842,1121523315305283753),(1843,828759099802173576),(1844,1842008533156143110),(1846,140204444549304),(1849,1144000077460652053),(1850,1008892088639291413),(1851,53332153090113),(1852,1121530463137497257),(1853,1139538264241578153),(1854,9076843046387410395302),(1856,47833453961266),(1858,6510272577),(1859,126455716831366),(1860,139650057035828),(1866,102769025213233672015216645),(1869,51682885509173),(1872,9150449820414983725109),(1875,1148554809680666777),(1877,88519209295897),(1878,869298094524989473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8462b98d610421 0x1cac1c6829f1b5d 0x24945fe8ce3188a 0x1e6c3c9875b0e06) (w 0x222c440850f0a96 0x306c6034cbd835a 0x11e4603c6f3136a 0x338c2a78bb108f6)) (q (w 0x24943ac879b0cfe 0x330637d87010e06 0x330e33e8ded0d29 0x1ebc23d84790ed2) (w 0xe341e04cc7924a 0x153c3cd875b19c6 0x249433f8c1b198e 0x153c5d88a96871b))) (q (q (w 0x1b6436d838d0f26 0x2edc5f58aed01d6 0x3ae0d68cc1188a 0xe3655d8c4d0e59) (w 0x2a5e2ef85c30c41 0x119c5dbc44b1c6d 0x2d9425c44e789ce 0x1ca607989170e52)) (q (w 0x221453c8a251a71 0x170463581631122 0x194c37e886903fe 0x2d9626c83cd1112) (w 0x159408f84650991 0x21fa4dfc533137e 0x2d962e080af16ca 0x1bf45b289ff111d)))) (q (q (q (w 0x2225b2c65309b2 0xca2044c43309fe 0x114429e4c458b8e 0x330603184a08a7b) (w 0x19b433784d70651 0x197410b85c1198f 0x13c0018c769993 0xfb422884a107ea)) (q (w 0x39ec2bd88050ae6 0x332443485c5107a 0x5644d8837f04ce 0x2d9c2b886af12ae) (w 0x14f471b483d911e 0x20f466e8a3b0a72 0x1abc4ab8b670cba 0x197441f83b5111e))) (q (q (w 0x357229ec88f0ae2 0x13ec71b853b0c1a 0x14f441182cf148a 0x1abc41f89570ae2) (w 0xb3e4478b670d0a 0xcd429ec29904a1 0x1882306ccdd1aba 0x17046688cc7046a)) (q (w 0x139c32e89b10f92 0x15c4167826b0c1a 0x255c4478b67107e 0x35da41ec9590d5e) (w 0x2f4c281883d076a 0x15c4167826b0c1a 0x1abc41f895912ae 0xb3e4478b670cba))))) (q (q (q (q (w 0x264458b874f1889 0x221c2698b6519da 0x19744d8883f059e 0x2f4a167c88f16ce) (w 0x2ac4474571889a 0x20f62e3813e8c1b 0x255e16783951121 0x2b440285211a8d)) (q (w 0x1834442819d1362 0x2b6167889112ae 0x2b443f8323065d 0x18344428661111e) (w 0x2e8c1f6892c815b 0x21a4031888f151e 0x2a3a496c1a1015a 0x255e056886900c6))) (q (q (w 0x76437f872115cd 0xfb42e0857b0236 0x16cc4ac89571746 0x2b44348063125a) (w 0x208c0848e570342 0x2b44d889fe925b 0x223c496880509ae 0x2242496c60d110a)) (q (w 0x1e9455849578a42 0xddc45747a58e9a 0x2a3e447892d1323 0x13ec15a84c51c6d) (w 0x29144c385030fde 0x22bc42285c1068a 0x20fc26b8805035a 0x221449680ad10d2)))) (q (q (q (w 0x2a3c43f888f0c1a 0x2b44d889ff12b2 0x6dc62c40ad911e 0x384c0aa8e36856b) (w 0x2ed20aacb6116a2 0x12045cb44c58312 0x134c26281548c1b 0x22445b2880500c6)) (q (w 0x221c4478b67059e 0x20f20aac1ff015a 0x2b4443888f09a6 0x223c5b3815510d2) (w 0x2ac691888482ab 0x2b444381551112 0x38da056c88f1362 0x33642b3415589fe))) (q (q (w 0x58a167cb5119fa 0x2d9419485c70ca6 0x15b4297860c898b 0x62c578483d8ace) (w 0x552496cb65100a 0x2d44167883d0a5e 0xe945e441558376 0x62c4488e57059f)) (q (w 0x2014306856b0a6a 0x15aa41ec1551046 0x14bc24e87731b8a 0x20f65b28805107a) (w 0x224431585350f51 0x2b240ff83a5061e 0xf2c07683cd1112 0x1be44f48919107a)))))) (q (q (q (q (q (w 0x208c49686ff0eca 0xc8c434806302aa 0x5562628b65100a 0x15ac2b38465176d) (w 0x1a2c3b986710796 0x1b1c360892b0c66 0xc8c73243cb8a6a 0x27d42d881548ee7)) (q (w 0x32220aac4d318d6 0x18dc4bf80730096 0x19841e5853502aa 0x1704635415589a6) (w 0x83a3d4c6530797 0x20f6269820f8cc2 0x2d9440285c715b5 0x24b641e88851112))) (q (q (w 0x138416a803518c1 0x183456c842500e2 0x16242f98477091a 0x399c35e861f009e) (w 0xe94295829903d6 0x2d041eb8cf916b2 0xb0c58d88230376 0x29644bd87650fca)) (q (w 0x234673877f0f06 0x20fc191886f0926 0x2b433d88891116 0x20f44428b65100a) (w 0x20f44428adb125a 0x7ae4448b65100a 0x188430f82730a79 0xacc3074273866a)))) (q (q (q (w 0x1d0c367453d8c2e 0x222c26989a88c2f 0x32940f588908e87 0x16c473647738ee6) (w 0x249a3a1c7730e86 0x194c44647738a1e 0x24b623683d8924f 0x256632e883f0366)) (q (w 0x1b84434890f1111 0x2014487c88d0b8e 0x223432e866f12b2 0x221c0dd892c92b3) (w 0x1974337883f12b2 0x11b41eb492d911a 0x197433781bb12b3 0x24b459e83a9111a))) (q (q (w 0x243c3374987907e 0x261c443888d0cba 0x20140d98958921f 0x223432e866f121e) (w 0x20fc4968b3d0752 0x212a487c885124e 0x2ce2493c65d16de 0x2604444492d85a6)) (q (w 0xc9443488051a62 0x2234442890f0646 0x326c2dd8570921f 0x221c41f85fb02ca) (w 0x8436c457182aa 0x1654396827f0802 0x18ac16a825517b6 0x1d941878ae7045a))))) (q (q (q (q (w 0xe8448c89e90e42 0x2b4c37c86ff073a 0x7fc0318aed0b66 0xecc445888101da) (w 0x221c0cb85711112 0x9fe446890f02aa 0x197413f886510d1 0x230c71c427f911a)) (q (w 0x6cc33a846d1187 0x9fc4028acb09ae 0x223432e83b3107e 0x6cc461427f921e) (w 0x243e669888c9187 0x2b7407881fd0201 0x125c6aa89598c5a 0x25ec39084a71bce))) (q (q (w 0x46c1f886fb0dfe 0x18c66085b31cae 0x6842b8888903fe 0xc8c1928869100a) (w 0x22040aa8887121e 0x55613f8823111a 0x221413f8aaf1045 0xc8c3a1457182aa)) (q (w 0x1dec381857110d2 0x22340848b1b09ba 0x554442827f1046 0x20145658cd284ff) (w 0x9fe44683b304fe 0x334c191832515c9 0x223413f897f1112 0x207a0aac155110a)))) (q (q (q (w 0x201419188691302 0x2234329888d064a 0x14f629e862084ff 0x223413f820f1109) (w 0x1f9c3d287e084ff 0x32d444645718d6e 0x14844b5427f84fe 0x29c05647438312)) (q (w 0x22143308cd08f4b 0x1e960aa88910f4a 0x1f860aa83a51121 0x62434c82c714dd) (w 0x32442a589250fde 0x1f8448289350fbe 0xc9440280ad0cf6 0x3b40aa8891111a))) (q (q (w 0x14844468325100a 0x255a3f0c1551122 0x27142a3481f82aa 0x1f9449289850d2a) (w 0xf2440f89050fbe 0x19ec33587e10712 0x2b413f81551122 0x1e94446427f911a)) (q (w 0x194c595427f84fe 0x55445b88908793 0x169c02683308cd7 0x197c2db857313e2) (w 0x169c0268a868663 0x134c1e645a58b4a 0x9fc44381eb0f4b 0x7ae44681551122))))))) (q (q (q (q (q (q (w 0x1df432784f30bad 0x2c6c56a8de284ff 0x157e2af8de289e7 0x7ac442852b0cd5) (w 0x1b7a0aac1551122 0x2d20f5c2b30f92 0x199c65b40b585b6 0x175e2ef8e1085b7)) (q (w 0x19ae58881110821 0x1b7e02c80530da9 0x1f861af8b1f1411 0x18b424b8b39061d) (w 0x10041fd8c60903f 0x24564958914921f 0x13e444a8e571505 0x21fc33d8b650c1a))) (q (q (w 0x24ae44680ad02aa 0x67c34c82310fb1 0x208c44a8e5701c6 0x2d9440284f90c7e) (w 0x8c633080ad0cf6 0x119403984c50ce1 0x221433082311c6e 0x223422584e71256)) (q (w 0x8c62ae815510fe 0x221c5b28d571009 0x124c253877b0e06 0x55443f84f91cae) (w 0x1834446888716ca 0x119448a44c5910e 0x25fc61e460d88d2 0x183471b81111622)))) (q (q (q (w 0x224432e84c5110a 0x139c443855d0462 0x2232088c88d0896 0x9f40c042318f52) (w 0x38c08a8aed0172 0x13161fb84011092 0x9ee63c827b0b31 0x9ec3e180f10301)) (q (w 0x21fc4458881177a 0x16cc5fc418182aa 0x25444484c50302 0xb84442848f02ca) (w 0x1b042f8880503aa 0x1d3422585430872 0x1d8c3c889e90e06 0x338c33f83c10f2a))) (q (q (w 0x1b141c48793124a 0x1d6c27384eb0cba 0x8c423b854f0f36 0x21fc44680ad0222) (w 0x3a14442409582aa 0x8c404a818189ae 0x444446815510fe 0x4440aa887f033a)) (q (w 0x44423b87c6812b 0x224433d815510fe 0x141444680ad012a 0x1a4c22581110a86) (w 0x31ea04ac88d015a 0x2f4c5b9403d807a 0x19943a78a3a8223 0x8c6217880883ab))))) (q (q (q (q (w 0x288213dc2c71ad9 0xb6a170c6010a76 0x11e42a342db8b6a 0x3f435c448f8a3a) (w 0x13163328c3281fb 0x199426283b51829 0x13ae2068d2489cf 0x28a2ccc5151369)) (q (w 0x2fa235cc1bd058e 0x3b4402474f8a42 0x6ae0d58a4a8f8f 0x20263428ae90d89) (w 0xd02411cc6b1121 0x284c5304849872a 0x25ec3cd86e70196 0x35c04448958f26))) (q (q (w 0x39ea002c1b5000a 0xfd2044c5730b72 0x2062015c02b08aa 0xa3248ac87b064e) (w 0x45a133c33504ce 0x2fc415428d958a 0xc9c16e492b901a 0x196c65f42dd80de)) (q (w 0x25ae055880c92af 0x2a224c3c0ab10e1 0x20ca4d4c9fd0196 0x332a4e2c8f313fa) (w 0x25c222ac45908aa 0x11662ee8e1112ea 0x1332108c5b70421 0x96c34b44118822)))) (q (q (q (w 0xef61aa83bd04b7 0xa1e482828718c9 0x1a5e26a852f0ad5 0x124c0798af70621) (w 0x25d63288b76920b 0x2ffa4f8c65113e5 0x160c10849fd8cc2 0x27fe18c8b308423)) (q (w 0x25a204dc2490135 0x7046044a138a02 0x292e2da8b1c9477 0x1832536c65314d9) (w 0x171c16e460d8a76 0x43e474810e85bb 0x265a474c8e91455 0x140413441d383a6))) (q (q (w 0x211e329884684d3 0x26fa4cbc63b16b5 0x99c13949bf89aa 0x26a61ae89a884e7) (w 0x2b9a515c5cb1831 0x195c4a84a6f8b66 0x3de1ef80f692a3 0x32721efc5b312a5)) (q (w 0x3344ea495399d6 0x2a0e0788aa293ab 0x207a03ec18d00f9 0x31c44743e187c2) (w 0x17640f6481f9032 0x24941f68e45190e 0x9ac0b841ed86a6 0x223a543c26d02d6)))))) (q (q (q (q (q (w 0xa2c52a4a89882e 0x26aa547c61b0b4e 0xa2c2d349ab8d16 0xa2e33186430bde) (w 0x3f223ac48108e9 0x37f43dd842d0a46 0x148e57e88f681fb 0x1eee53c899f1891)) (q (w 0x1d6c33d83bd1805 0x267e3ef89250fce 0x46c08c80f11cd1 0x144c21686df0233) (w 0x39a407245138a3a 0x46402c80530db6 0x3962e187c480a7 0x347a08cc35d099d))) (q (q (w 0x133e32b85dd173e 0x29b4007840b1495 0x12a205c65f0ae6 0x3792025c6650a6a) (w 0x1f160cf83951846 0x7cc0f480df151d 0x38443bb85730cce 0xcda06fc65b0b6a)) (q (w 0x32646734337863a 0x45a2c5c58b0b12 0x2ce202bc057018a 0xb4c3138303077a) (w 0x2dc1464a4b85aa 0x22a629988a8851b 0xe541868a4b0621 0x2e0c1734a4b8046)))) (q (q (q (w 0x19c2536c2cd061a 0x19c605689b1063e 0x3892547c4871c49 0x134c3d44aa38902) (w 0x2ac637e887a955f 0x27343a983bb054a 0x112c2b54ac59a42 0x6246284acb8ace)) (q (w 0x23dc1ca84d30ad6 0x2b143fc4ad5955e 0x19c40df82cd0f96 0x19841ca8ad51032) (w 0x62441a8aaf11ee 0x223a338c4d30ad6 0x7044ff8819143e 0x2abc47b86711146))) (q (q (w 0x19c6269856b0312 0x25be249896f1859 0x339a562cb6300e5 0x16ae48b87290b56) (w 0x1ca64678ab11cc5 0x207c4b78421022d 0x1e1c38188190806 0x232210c493185a)) (q (w 0x1e1c3a684211696 0x2cac47b88e3185a 0x124c5588819156a 0x233c329887b11d6) (w 0x108643d8ba10e52 0xc744518965111d 0x21ec21089150646 0xe4c0318a5a8843))))) (q (q (q (q (w 0xc7c4fa85228e53 0x27ca291c95b09b2 0x10844c088e31362 0x35f40638e3c9363) (w 0x26c61ca80f31362 0x26c440c85231511 0x20640318a8a8a47 0x148e210852309b2)) (q (w 0x238c3c2c7850fc1 0x23dc25784211302 0x13641e549b18a46 0x23dc32989b11032) (w 0xc9445189b18a46 0xb346dc82e894b7 0x233c52d8ca69513 0x148c4514a5b955e))) (q (q (w 0x2d5c45b4523864a 0x194c4db48b7919e 0x22de52d88f7116e 0x296c47b8523119d) (w 0x15543384523916e 0x18822aac523036a 0xeec471829d0b76 0x273448c87531b0e)) (q (w 0x1f2c690818f0e6e 0x389427f8457106a 0x15540c386970a66 0xe9419288a30842) (w 0x148c1668a5b11ee 0x61e45b831f111e 0x34843fc89cd12b9 0x20d43e58189037e)))) (q (q (q (w 0x10840c382e30ada 0xe9419288a309b2 0x223c1668a5b11ee 0x2a3a0c3c8b7063e) (w 0x2a3a171c11f0706 0x26fc17185670a5e 0x148c33088b709b2 0x278418642e3830e)) (q (w 0x18fc5a980e3106a 0x112c2b08aa3059a 0x19840c382e30aa6 0x228c44783a50a46) (w 0x23dc45b8325063e 0x29f20c3c4d914b6 0x18c4f988e303fe 0x134c0c388190842))) (q (q (w 0x26c44678aaf11ee 0x20f446742e38ca6 0x10840c388191302 0x148c1e688e28a47) (w 0x16dc2b985aa8aa7 0x31c5288e3d0df2 0x124c079865f059a 0x155462780ac8aab)) (q (w 0x238c2a984d3119e 0x108417188a30a46 0x37520c3c1871032 0x23ca171c74d0eb6) (w 0xc841eb4421830e 0x282462f45238586 0x15561fa80030aa7 0xb3443d80ff07bd)))))))) (q (q (q (q (q (q (q (w 0x25b447b4561911e 0x12dc0fb851907ee 0x246448b8c430966 0x3e405e82e90e6e) (w 0xb3421088db0926 0x2eba2d5c8f30b76 0x108446d850f0a32 0xc94686467191e6)) (q (w 0xe241a28e4b1146 0x1d34373830d05ca 0x1b6407f89090f0e 0x207c06580cd106a) (w 0x23ac0fe81f91512 0x19c416688f3117a 0x388c44788e30b56 0x238c33882cd0926))) (q (q (w 0xb9643d888f0ac2 0x2e2c2fe84530aa9 0x194c66a85730eee 0x197c2dd82e503b2) (w 0x236c257856111c6 0x2caa172c8f30842 0x23cc172895b063e 0x1084257831b11c6)) (q (w 0x23cc47182e512b6 0xc6c4c0887a8637 0x15861528c1e8aab 0xc6c07f86e310f5) (w 0x155442888188637 0x146447b82e511e6 0xb9621088db0636 0x358a18dc5fb124d)))) (q (q (q (w 0xfe412e4555818e 0x93c70388fb0966 0x1e444bd8917094a 0x9cc23b85490f26) (w 0x228c161852307b2 0x124c43188eb0246 0xb9410b89150b8e 0x236c28c881911e6)) (q (w 0x10642a4425d8842 0x25ec48b8793049e 0x93a259c5190ee2 0x129420a841d1306) (w 0x93e28c84930966 0x108446d82cd04ba 0x97466988f684bb 0x23cc1728217122a))) (q (q (w 0x85c48a8cd284bb 0x2792259c8f305ca 0x23ac09188a30366 0x146412e82e51032) (w 0x108446d84b311ee 0x108412788da8247 0x48e25988f70246 0x93e17285c711e5)) (q (w 0x108446d81910245 0x236c0ce812284bb 0xb743fc44b38842 0xb0c71c8b590336) (w 0x236c43184b31146 0x85c48a88190842 0x48c0c488f305ca 0x2cf2091c25d106a))))) (q (q (q (q (w 0x8fe11f83d916b2 0x335a12ece430245 0x93c12e88a30646 0x108425781230212) (w 0x2b2091c2e511e6 0xb9409188f30806 0x414081878e849f 0xb963198c5484bb)) (q (w 0x129c24a849718c1 0xc5c5924421895a 0x233c64688f28967 0x314c1ec45ab849e) (w 0x306c59c8b128ce3 0x1b8e2e388cc8d2f 0x153a3e5c0631205 0x19ec6f2481f835a))) (q (q (w 0x1b8474448518be2 0x85c19489811112 0x20a2431c1550212 0xb4c365488f8a32) (w 0x2bac18646cb8692 0x379245bc919122e 0x24143a685870fce 0x3cc249858b0622)) (q (w 0x39a40f34587872a 0x37443f380fd07fe 0x19ec3a2874b0e9a 0xc440fb8b2c8b17) (w 0x3cc44083f70b16 0x22244148527072a 0x234056867b0b0e 0x162e0aa887f1116)))) (q (q (q (w 0x3f46f282d30509 0x37443f283bd061a 0x29643a887cf0e9a 0x22dc48287870efe) (w 0x149c2c3858b096e 0x220433d8829072a 0x222c0468493015a 0x2014079815510fe)) (q (w 0x34c444840fd96ca 0x288c74a428581fa 0xef4395872d0daa 0x1db416a82d30606) (w 0x25ec10282030b0a 0x189c6384303924a 0xa144448c830606 0x1dfc3ad874d0e06))) (q (q (w 0x2b44408ce70f0e 0x21fc445808d0926 0x2d9440280f302aa 0xa162c1886e811b) (w 0x17ec71585571439 0x222406a86e112fe 0x171c41f83f7050a 0x23607e8891011a)) (q (w 0x350207ec2bf1585 0x2012142c0ef157a 0x2344348b6510c6 0xc0e31b8ac4811b) (w 0x236046883d1109 0x291a25bca230e59 0x1e5c3ac45278a42 0xa7416283c10fde)))))) (q (q (q (q (q (w 0x221c1938805035a 0x155e0aa887f011a 0x149e1ca819d0a4d 0x23444385878cf6) (w 0x162e0aa887f015a 0x21fc0468527110d 0x1db6448867b02aa 0x1704329858b1045)) (q (w 0x1e5e1ca84f08b17 0x23444381810b15 0x9d20c0c15510fe 0x152c3c885bb128e) (w 0x21fc0468887035a 0x10b213ac0ad02aa 0x148413a458b80a6 0x9d60468887100a))) (q (q (w 0x267c4928d1d071d 0xe3e3d8867b0fbe 0x9d633482751121 0x280c14e87911105) (w 0xc6c28783890946 0x223c44881650bf6 0x20140d680ad110a 0x55443f808d110e)) (q (w 0x155c43444a38b76 0x44465e8389089a 0x1b840b285fb0636 0x221c0aa887f015a) (w 0x291a088c5bb011a 0x21fc0468887035a 0x1484056867b02aa 0x444448808d110e)))) (q (q (q (w 0x55443f839b0c86 0x128c32181111122 0x4460c0880504ea 0x221a13ac0eb10d1) (w 0x55443f808d1d0a 0x1db63b680ac8947 0x1b123e3c1810f8d 0x1884321844917a6)) (q (w 0x17844538df713f2 0x113c0e2816a8fdf 0x55454b848b012a 0x25604680ad0d26) (w 0x9f45ce8d1d0f85 0x1d6c3a689251b5e 0x6b43cd87930f2a 0x1b7c1028ad2838b))) (q (q (w 0x2ec423c87690daa 0x2f4c0e2881f1b96 0x2e454987ef012a 0x155c5e480b7018a) (w 0x222c66987c70726 0x60440281ad1102 0x55443f808d110e 0x221432981111112)) (q (w 0x1db42e280ad0946 0x2014440888b04ea 0x21fc04688870302 0x36c2046c0ad02aa) (w 0x2563d9842d0bb6 0x236046865d0ed9 0x2ec46e58c750b15 0x44606b89c0815b))))) (q (q (q (q (w 0x1a520aac6390d55 0x2b20c0c5470886 0x315c2ca40ad832e 0x18b42488629061e) (w 0x236046888c838b 0x9d6515827914a9 0x10aa221c0430429 0x3c470f44a380b2)) (q (w 0x11c623889368aaf 0x17164628dd71055 0x2d0c050844f0115 0xdb413382970117) (w 0xac404540a1956e 0xc5c62c408b848e 0x6f406989630142 0x2c6406c80db109a))) (q (q (w 0x28618b884d037a 0xac61e98b5507ad 0x347a227c1eb1be9 0x243405b82fb0c8e) (w 0x23440c483890cb2 0x113c46283d91952 0xdc40f583d106f6 0x2ee21bdc84d062e)) (q (w 0x31fa227c8d11952 0x1b8c2e286190fae 0x234449886030a1e 0x7044f183c7188e) (w 0xd1416183b30312 0x3944268ab706de 0x25da1e3c37b0b56 0x213407283c70b86)))) (q (q (q (w 0xf1e33d897281cb 0x33ca1b2c3650d49 0x99c30e45c58196 0x14dc30084810d8e) (w 0x347c27b84fd1196 0x1a144268c950bba 0x12ce259808c8bb7 0x15fa300c0cb1751)) (q (w 0x2adc04646398bbe 0xd444c582e68cb3 0x232a352c0cb059a 0x232355c4f709fa) (w 0x16d44ab46df86e2 0x123c21046e38ae6 0x1b9c1718a388edb 0x1f0e29d8bc485c7))) (q (q (w 0x28da16ac2d51259 0x25ec1ae8a610c4a 0x233a3e3c54f0f26 0x3cc53647ef849e) (w 0xb061608240900b 0x208e39b89191695 0x842308c6110ffd 0x30fc5a5483f8bf6)) (q (w 0x2fc606811890c7 0x1b92434c0ed059a 0x18b44c6486f8c5a 0x31c59186e50df6) (w 0x2d2c512890690ff 0x199429c863e9103 0xdcc0ab81688c7f 0x220e2d5881882af))))))) (q (q (q (q (q (q (w 0x3252442c0ab1189 0x226044899708b2 0x187a443c459108d 0x22262b185a58b4a) (w 0x12b2445c65f10c9 0x1124310488d947a 0x1dd43ff803107ea 0x194c44340318ca6)) (q (w 0x221e1f980088fff 0x33920c3c18711b5 0x12242b6488f8416 0x1a7e1cd869e8913) (w 0x3652448c0ab1055 0x229e33485fb0c86 0x22f62d482330899 0x7ea481c4d70ce9))) (q (q (w 0x101c2d441fb8aa2 0x36d404645a98bfa 0x195418e8e789213 0x2012493c08d122b) (w 0xd4c45283230376 0x20dc3a5873f1222 0x3cc0638cad03ce 0x2ac12784d91036)) (q (w 0xc9c1e44805859a 0x2454046880509ba 0x27ca402c3cd11a2 0x70c108492d8caa) (w 0xa12498c3ed0bae 0x21f4468849300c6 0x105434b4285900a 0x338c06280b91446)))) (q (q (q (w 0x8c2af84a50cfe 0xffc055824f0926 0x1c8437d892512f6 0x65438087590dfe) (w 0x24c4252469791de 0x18c34b8d40926f 0xa14468880510fa 0x1a5e74288dc850b)) (q (w 0x8c6e58ce3180d 0x136434b495d8cfe 0x234449682851036 0x1a5e62788a4850b) (w 0x31c2af4285850a 0x234468881b0abf 0x258e402887d050a 0x5a24b6c4d90799))) (q (q (w 0x6cc0b8897395fe 0x2fd4452802b08a6 0xd141a98b8b0af2 0x1b9c17482e703b2) (w 0x16dc4b684a70ef6 0x32b441b86530ae6 0x2344055824f0926 0x258c142808d059a)) (q (w 0x260e1fa8be092ef 0x1efc538867d195d 0x93c2498023122e 0x1dc449b498b8156) (w 0x10fc2198d791316 0x194c058858307c6 0x25dc16686b11822 0x21f4142808d0046))))) (q (q (q (q (w 0x23bc4688493100a 0x25de0018982926f 0x84449b85b70676 0xa14402865f0ae6) (w 0xa144b688dc850b 0x135c1e6428592c6 0x24de142881b100b 0x1df45d3818902d1)) (q (w 0x70c2f0849d04a2 0xfb401584530bfe 0x20dc5c5857917ea 0x26b408c834503b2) (w 0x24dc06380631222 0xb3414288670cbe 0x8442db85730ca6 0x24dc0768a5082d3))) (q (q (w 0x5a60b4873f0e02 0x85c0b487ff11ed 0x70e3288a1882d3 0x22224ec20b1cf9) (w 0x219c53488f70ca2 0x5a443e888b114a 0xc9c26b8b44926f 0x21f414289371036)) (q (w 0x20f446e416982d2 0xcde32a8336926f 0x23432a8d230509 0x16ec4fe496382d2) (w 0x260e0b4808d050a 0x2ae445780eb11ed 0x23bc43380230bfe 0x2344c1881b0422)))) (q (q (q (w 0x1a5c4b188dd02d2 0x23234bc169011a 0x16fc32f816913be 0x94234bc69710fa) (w 0xbbc2ff89310d1e 0x36045c5826f159a 0x21f403184a107da 0x15cc2db8211122a)) (q (w 0x195414288670cbe 0x1a5c41b8169011a 0x260c40d896311ba 0x44403383e882d3) (w 0x188c34c4285826a 0x1a5e1c4831a85df 0x2f92433c35319e5 0x1bec38089250eb2))) (q (q (w 0xe2c365493186aa 0x258e19186e08717 0x3a9c4b18e85100d 0x169c2f88de492c7) (w 0x28143e781f7128e 0x5a24c1c67b0f6a 0x29c0b4498b8dc2 0x203405788c4931b)) (q (w 0x265e1938b5e815f 0x38fc06a499f901a 0x5a42b9898281ab 0x265c403835301aa) (w 0xb345f185bf0cbe 0x222c4cf8915011a 0x1b845a6816881ab 0x35440788c5064e)))))) (q (q (q (q (q (w 0x14a41ff8d4c81ab 0x3a6c74088b10a4a 0x257a1ffc2cd0046 0x2ac4b588c509b2) (w 0x35606a81870ca2 0x2524294c96302d1 0xc9c053898a9163 0x161c0b4495f81aa)) (q (w 0x257c44b89638dc2 0x257e19380d51116 0xc9c4af88270fdd 0x31746d1894292bf) (w 0x25243ef835312f6 0x14a424980231736 0x2034445880702b2 0x3544af896b1032))) (q (q (w 0x1ff41ab88b08a53 0x25ac40688190a52 0x222c06a895f100e 0x203c18e896281ab) (w 0x16fc4fe833709a6 0x209c40c433781aa 0x16fc18e89fd066e 0x223c522433781aa)) (q (w 0x22cc40486a70982 0x19442df865f0d0a 0x94c0fd849c8a53 0x5a432885bf0cbe) (w 0x7ee06a8be30a52 0x94e06a84d312fd 0x5a44c1863513e5 0x16fc32f84d304a6)))) (q (q (q (w 0x2341a982cd01aa 0x1d6c3174253866e 0x94c40787d9093b 0x14a619b808d06a6) (w 0x12743bd8d810949 0x391434c85d90c4a 0xd4c129880f0a52 0x5a434b8337011a)) (q (w 0x16fc129880f1b6a 0x70a129c337011a 0x270c3f441c389a6 0x187c3a58485130a) (w 0x17f40fb823314be 0x1fcc19b808d0b52 0x20640e1880f0cbe 0x12762df80d504a6))) (q (q (w 0x70c4078d6903f5 0x28420fdc5bf01aa 0x7ec3fe87dd1cae 0x2341668395093a) (w 0x20640e1880f066e 0x7ee2df80d504a6 0x130429c88bd1029 0x5a42fd816505c2)) (q (w 0x203c3f989f103f6 0x197c12988190386 0x240a0e1c0d50b7e 0x3542df81c3064e) (w 0x3544c783c881ab 0x134c40740d5842e 0x5a20e1c3cd09ae 0x2c421041fb882e))))) (q (q (q (q (w 0x8c4bd833f07c6 0x16942ae833084a7 0xf242db85730cbe 0x1e140fd4331879a) (w 0x16dc05784ab011a 0x1a72057c65f0386 0x70e49287d1199a 0x20340fdcafd02d1)) (q (w 0x15cc2db81630cd2 0xc4219bc80f0ca6 0xb56011830d05aa 0x345a1e6c3a502d1) (w 0xe24453449d8c0e 0x39243a243cd879a 0xffe249870d07fe 0xcdc4bf84d70f09))) (q (q (w 0x135c5a688c48983 0x14a62608169066e 0x234171c2e310c1 0xcdc32f85291612) (w 0x226406a8873079a 0x16ec2608169015e 0x160c2f88274879b 0x281c0fc872e84eb)) (q (w 0x1d344928dd1012a 0x9d46f287e70fbe 0x2c0c50b82cb0c96 0x20b44fe80d9118a) (w 0xd5c1aa8349011a 0x16ec1e6834506a6 0xcdc011865f0cf6 0x21cc057889911aa)))) (q (q (q (w 0x256260816901aa 0x61c4f884d71109 0xb8a04ac337012a 0x24b404640af86a6) (w 0xcdc4b6809483f3 0x8c1ad84ec812b 0x27f459d888284eb 0x4ac33942e3913e)) (q (w 0x6c426b80a3150e 0xf1c0538825112e 0x184442282cd1146 0x5a40ec82e3011a) (w 0x1154334857908a2 0x15cc66a85df0bae 0x25406a865f0ca6 0x228a171c48b0b76))) (q (q (w 0x5a423e88af14ae 0x15cc2ef8669038e 0xb8c3f882df0ca6 0x225a0e3c09501aa) (w 0x27f43708883131a 0x71c04689bd113e 0x26f20e3c5bb012a 0x1b84287838917b2)) (q (w 0x29c0b481650636 0x2542dd80ab1146 0x123c60b42e3912e 0x26142c881810d2a) (w 0x1f7c3f286e7124a 0x138449185210fce 0x15cc42585fd179a 0x228c0b482cd0cf6))))))))) (q (q (q (q (q (q (q (q (w 0x27f44f8897f011a 0x16ec0e382e309ae 0x354011886b113a 0x6445234181812a) (w 0xf220e3c521074a 0x1b840fd42e3864a 0x2c847188b18866f 0x6061718180878f)) (q (w 0x7ee257878503f5 0xec2171c0090611 0x9b45fa43098efa 0x94a0b6c16d02de) (w 0x290c24784910076 0x1d344c28309061a 0x1f9c3ef87e502da 0x1d0c1ea83890d6e))) (q (q (w 0x19ec4d487fd167a 0x17c42ff881902d2 0x335430888470cd2 0x204c2c186530ae6) (w 0x23416680d51002 0x16ec403865f0956 0x141201dc0950302 0x326c0b2844d0a72)) (q (w 0x5962dd85430bf6 0x5b605e80cd04e9 0x5b424781fd0841 0x25ec0e189851486) (w 0x1f9c3ef87e50e9a 0x2cf41ea83890d6e 0x18442f885ff0e86 0x19ec329857319aa)))) (q (q (q (w 0x2064284816502d2 0x200440188130a86 0x7ec406809501aa 0x201c2dd84ab011a) (w 0x59601d865f0302 0xec0b2865108b1 0x5960fd880c8077 0xcda0b7c395015d)) (q (w 0x3fc634808d063e 0xec04a8393033a 0x19a4227416582ca 0x15cc01d8393033a) (w 0x5a20b2c09502ca 0xe241ca81818636 0x70e2dd803b012a 0xec04a89fd1211))) (q (q (w 0x1bca129c5bb02ca 0xfb41c7848f184e 0x25ec4c2843f0bae 0x1a3c3ef87e5102a) (w 0x17fc12886b705ae 0xb6c04689570be2 0x2bc329857319aa 0x19ec12988131006)) (q (w 0x3545f180230cbe 0x16ec0b2803b012a 0x20fc0b440af8386 0x2062057c0af02cb) (w 0x16dc2b980af12a2 0xecc06a83c90652 0x1a2430541c38076 0x33545f181c30d0e))))) (q (q (q (q (w 0xf241948d0f012a 0x206401d83b301aa 0x70e2b985b7015e 0x272c66582f30e45) (w 0xf2419481c30bd2 0x206401d83b301aa 0xee2db8573015e 0x70e04a85fd19a9)) (q (w 0x332c22889791089 0x3543f78b850bd2 0x94e0e1803b015e 0xfcc12e8231117d) (w 0x2f8c2a189f10bae 0x2543298d31015e 0x389204ac03b09ae 0x94c4fe809505c6))) (q (q (w 0x3540e185730b6e 0x332a04ac03b015e 0xc3f783f50bba 0x2bc06a865f0aa6) (w 0x15cc04a84330872 0xee01d88050b6e 0x275a04acc1b1341 0x15c52540af834e)) (q (w 0x21ac726887a81ab 0x225c1ab882a8387 0x94e0dc84888463 0x9760f988871715) (w 0x144c2168479029d 0x9b64f5802300a6 0x1aec6d782a10719 0x1c044a38759081e)))) (q (q (q (w 0x6b41ca80230df2 0x2bb4073826c84eb 0x9b60d6839504ea 0x1f9c38180ed0b35) (w 0x249407680d484eb 0x1f7c3ad874d0e06 0x232444b8de50fce 0x19ec01d8afd10e2)) (q (w 0xb8e06084f281ab 0x5a418e85f101a9 0x19542b98b2b0cd2 0x222419840d5811a) (w 0x3542db85730cbe 0x2cac18e87ff030e 0x42426e808d0caa 0x29f206ac1f90076))) (q (q (w 0x197c10885a703ee 0x21cc03185b70ae6 0x7e4269808d122a 0x9d46f242118076) (w 0x17c433481690cf6 0x18c2b981870422 0x134c046891510e6 0x22643ff803b03f2)) (q (w 0x23406a84d3122a 0x2fac38c40d583f2 0x2fec55d8bbd15ba 0x8c3ad874d0e06) (w 0x344401d4211872a 0x134c44b427583f2 0x65456943099132 0x23462780d48637)))))) (q (q (q (q (q (w 0xcde627808c81ab 0x228a0c0c5bb0301 0x167414e8a2d1882 0x2cb4229844903ee) (w 0xcdc206840b001e 0xb5c34785f105b6 0xec08484dd0caa 0x1b8c128854303f2)) (q (w 0x35466a85ff011a 0x377a1c6c65f0ae6 0x12fc26183e70efa 0x1a3c12e838d18be) (w 0x195432f825105ae 0x23437185730b76 0xec08484dd05b6 0x33542ff854303f2))) (q (q (w 0xfd45c541f981aa 0x7e400381d103ae 0x1ffc2dd808d0caa 0x60649380d50302) (w 0xcdc0c08d310759 0x3542a182748303 0x11ec418826c83f3 0x26141df854f06ae)) (q (w 0x37943f387e50eb6 0x9761ca8acf0cf6 0x23ac25083ef04d9 0x594031825d106a) (w 0x17c401d83370302 0x9763ff80d519aa 0x2f3412882d70d1d 0x7bc2fe85ff0bae)))) (q (q (q (w 0x209425083ed1716 0x15cc66a825d1086 0x23432a865f00c6 0x35401d83370302) (w 0x19ec3e241f983f2 0x17c443d81c302d2 0x15cc66a87ff0cd2 0xcdc410886b0076)) (q (w 0x249c0fc80d50302 0x6061c98bc881ab 0x70e287838919b9 0x24420fccbcf0a95) (w 0x2243ff425d9046 0x45a044cbf70ca2 0x1ce2136c74b0e02 0x294213ac91101da))) (q (q (w 0xe3618783379236 0x8c3958b39175a 0xcdc5a5438f859a 0x2b040b4433781da) (w 0xf3634188708793 0x46439f8701181d 0x68443480d487e7 0x107c2a7440b8076)) (q (w 0x276c4c2811b095a 0xb0220fc03b0e02 0x21ec3fc85bf0646 0xec027806300be) (w 0xfb45c542c18112 0x228c0ec82c10942 0x107c39f8d21135a 0x22416681a10816))))) (q (q (q (q (w 0xb0606a803b017e 0x1cfc38080bf0ded 0x22416081870232 0x102e01d80d5059a) (w 0xdc1418063040d 0x64076830f127a 0x160c64f84ad092e 0x1cdc48c80bf0046)) (q (w 0xb3408c873f13b6 0x61c205803b01aa 0xf2200cc0890582 0x15cc01d80d50cd2) (w 0x125c0ed838e806f 0x1b9443f839d0742 0x31c07681971792 0x81e1a28eac8233))) (q (q (w 0x15e2141c189181d 0x194c06a82df0062 0x592018c5b70ae6 0x35401d8873066e) (w 0x5a20b2c7a51116 0x22641a98d311306 0x2240c382cd0cbe 0x16dc2b9816501aa)) (q (w 0x25da01bc0370f4a 0xcc4018833b0bbe 0x6ec2b985b710ca 0x20ac06a82df0cbe) (w 0x5a2018c019006e 0x251c3c2833110a2 0x12a43fa81b90e6e 0xd4c488873f0e02)))) (q (q (q (w 0x3540638089119e 0x20ac01888970076 0x5a200cc019006e 0xe4c63440318f0a) (w 0x354431803082cb 0x644628089119e 0x279a00cc0370076 0x7ec00c40318316)) (q (w 0x1cc72e83028033 0x23201bc5350c66 0x6d4285403b863a 0x10e421785650ad6) (w 0x226328866c80e7 0x230a06ac93f10f9 0x21ac33b895508da 0x136441d865d1d02))) (q (q (w 0xb3400c887507fa 0x6443a83fd01aa 0x3544cc8cb481ab 0x1de404640d589b2) (w 0x136406a8cb11042 0x150c05581870926 0x7ee27f825282d3 0x1cb2129c36f0119)) (q (w 0xe7424b86d906b6 0x279c5d280210742 0x21fc49086e51506 0x21dc43680ed032e) (w 0x31c166801910ea 0xb0632e84ab011a 0x642698037162d 0x14e43c543038cba))))))) (q (q (q (q (q (q (w 0xb841da84e70f9a 0xc7632e883b0ca2 0x200c18e82c110f5 0xb0618188731aa6) (w 0xfc439f86f10c25 0x1d1c4b781e70406 0x48c063834d06b6 0x21dc4c383cd0926)) (q (w 0x21c41fe80f3059a 0x364c0478a808247 0x2cf461986030536 0xe240fb827b06e6) (w 0x19741668d7d061e 0xf1a181c2c701e6 0x6dc181808d0632 0x1d3438181ab0fda))) (q (q (w 0xff441d86ad0f0e 0x21c4079801910ea 0x6846a741ab90e6 0x208400c887507fa) (w 0x6ae43888730356 0xc0e00c812310e9 0xc6459281891a9d 0xff441d8303011a)) (q (w 0xc0e00c887510e2 0x23218ec3191649 0x20840dd831d0246 0x21d441d81ab0606) (w 0x263c66841ab8032 0x6ae32e83b30356 0x6ac32985c10581 0xb0618c808c8357)))) (q (q (q (w 0x18f46cf81cb0af1 0x643298cd10b82 0x263c59387ec8607 0xecc0c481a1034a) (w 0x198405388708663 0x29e0d5887d19a2 0x263c1988a1f0119 0x56c14c882106e2)) (q (w 0x1e2c30784fb115e 0x188430c844b08d2 0x170442385dd03d6 0x641d9883b10f6) (w 0xcc643981ab10fa 0x263c18c88630119 0x6ac43e83b3014e 0x48a053c33110e6))) (q (q (w 0x29c00c8875107a 0xc6404683b3131e 0xc6658686bc8247 0x2a9a198c1231969) (w 0xb2c1b782b5051a 0x1c0c20b81cf011a 0x290407788210f0e 0x21f400c88751182)) (q (w 0x136440181230356 0x29c19884d310e2 0x1b6438b81de814f 0x6ae05388788247) (w 0x140c27d82e10f15 0xa366a6842083bf 0x16602c80c3022d 0x30e1018205096d))))) (q (q (q (q (w 0xad61eb839707a5 0x2a72198c18f14b9 0xeea19dc92512f6 0xb4c061835504b6) (w 0xe4c5638d570c4e 0x1d343ad81951d02 0x1dfc49287870e06 0x21b424983fd19ce)) (q (w 0x21d4053886b10ee 0x27ba12dc8710032 0x33d4361436f890e 0x30c64143718c06) (w 0x21aa1c7c3931792 0x21aa1cbc0a7033a 0x21c424980a71cee 0xf262028c10878f))) (q (q (w 0x272206cc0d90119 0x32c404643cd86a6 0x83e26b820e8817 0x1be44988919071d) (w 0x105e07683930d96 0x1d344928ce3071d 0x2b43cd87930eb6 0xe4c07686cb082e)) (q (w 0x6443a887710da 0x83c40180a710d6 0x19aa1c7c39710f6 0x2321cbc4390a72) (w 0xe3c1e342d985b2 0x105e3198b9e878f 0x28ea18bc3170119 0x1f6454e441f8c1a)))) (q (q (q (w 0x1c2c0b044338ef6 0xde4046444f8866 0x78e0f1808c86f3 0x23218fc31f0119) (w 0xbe404644539226 0xbf617e808c85f3 0x23217dc2fb0119 0xdb4046436186c2)) (q (w 0xbfe17f808c86db 0x23217bc2f70119 0x36c04640d381a6 0xbd617a808c81b7) (w 0x23222ac6550119 0xc5404644698cb6 0xe1e16f8386862b 0x232178c2f10119))) (q (q (w 0xd9c04642d785ae 0xda61b4808c86cf 0x2320f4c1e90119 0x7cc04641ef83de) (w 0xcae16f832a83e7 0x7d2194c2df0651 0xbcc04641f585be 0xdf61be808c85e7)) (q (w 0x232236c95b0119 0x2da40464489967e 0x12de517808c8943 0x23225fcb870119) (w 0x2dd404644c196e2 0x134e16f8a288987 0x232180c3010119 0xebc04644e18ba6)))))) (q (q (q (q (q (w 0x139e553808c875f 0x232276cd130119 0x323404644f39916 0x12ae255808c8a07) (w 0x232282c6dd0119 0x167c04645138b5a 0x154e37a808c8a53 0x35da2aec8410119)) (q (w 0xb7c727456585be 0x1676710808c8b37 0x2322cfc2df1cad 0x269404640dd81ba) (w 0x16b6610808c8b4b 0x2322dbc9610119 0x26ec046420d841a 0x100e201808c8b77))) (q (q (w 0x1d721eec3dd0119 0x15d404645bf85be 0xdfe16f837e8aeb 0x2f822e9cbab0119) (w 0x3804046460785be 0x18364fe808c8c17 0x2320b5c2df02d5 0x255c046461193fe)) (q (w 0x37e06f808c8c27 0x2322d5c5ab0119 0x220c04642e585ca 0xac6158808c8c5f) (w 0x2321bdc37b0119 0x39404640a18142 0x1956371808c81cb 0xc0a046c31d0119)))) (q (q (q (w 0x13541cb42df85be 0x59607f81648607 0x14218ec36b1199 0x1b7c4d9405181e2) (w 0xe741d0872c8cb7 0x35c019465f8db2 0xc3c1d1893a8067 0x18a42c940d7859a)) (q (w 0x164e0b388d08747 0x15ea1d1c3a3094d 0x11262ef86210892 0x3b40ff82cd0719) (w 0xb0400c88c7071b 0xc3a334c32310e2 0xe7c06b426d84da 0x35e0ee81db1486))) (q (q (w 0x19a4669833711a1 0xe940c5891e873f 0x424415892b01da 0x13c11f466b935e) (w 0x1c0406381170506 0xb0c0768b4b0e96 0xe7c33588710b8e 0x8fe4d78669109a)) (q (w 0x8fe11f866919a1 0xa0e34682d70c9d 0x193e16b836705fd 0xe142de83cf0535) (w 0x2bec5e5424d849a 0x13e44b4438583fe 0x170404443cf8a62 0x18ac5e540898b7e))))) (q (q (q (q (w 0x12ca298c9e90616 0x14e436045bf837a 0xbfa335c6650d16 0x133c22886471b36) (w 0x11a436f89b31a3e 0x93e055824e8cdb 0x18c6318864105f9 0x55a33bc19114c9)) (q (w 0x5ec52141578492 0x50c59c83e102f7 0x5840ae82630036 0x171439f87090196) (w 0x5d4186401b892e 0x3ec187417382e6 0x1b54376417583fa 0x57c0ba826300fe))) (q (q (w 0xfc41f7818d02e6 0x125c34d84ad0036 0x120c3a28c9f0c4a 0x276c38482cd0196) (w 0x171437387d90e7e 0xb340bd830e8037 0x1f6464b84a680ff 0x57e39f86e713b6)) (q (w 0x14d451d844b19e1 0x2d445eb856c82f7 0x19a4192880c831b 0xe9c66f82508493) (w 0x11ec28a86f287c3 0x2342343c54f0a96 0x92465a46898f52 0x20ac6d488ce8d2f)))) (q (q (q (w 0x1a761a2835106a6 0x1a5a353c4d91969 0x1a2234bc8cd09b2 0x233c1a98a0509b2) (w 0x1a9c18f82cd0112 0x136400c88c703fe 0x15c2044c89710e2 0x2222b8c1ff072a)) (q (w 0x233437e88cd0d2e 0x1a2652687b48113 0x100c0448db51189 0x234234bc897119a) (w 0xc9c34b86ad99a6 0x13d44664697919a 0x1a5e34b88cf09eb 0x9ca083c1071199))) (q (q (w 0x171c29183d91536 0x224462884d0586 0x41c4d78697064e 0x13d627a88cf119a) (w 0x3961d28cab01c9 0x39435bc15b119d 0x13d40d9882b1952 0x1a5c08389af0cba)) (q (w 0x22446288cd064e 0xdec2ee82de81cb 0x41e466824901ca 0x225c42489a70ea1) (w 0x1abc04488c5020e 0x231c072887103fe 0x56a16fc8cd0032 0x225c415824b063e)))))))) (q (q (q (q (q (q (w 0xb7c3fa81bd0362 0x231429088cd074a 0x25d41e542df8112 0x56a1e5c8cd119e) (w 0xb7c46883cb025e 0x334a16fc8cd119e 0x334a1e5c8cd0492 0xe4c57984f5863e)) (q (w 0x21c400c88c703fe 0x306a34bc8cd01ca 0x1a5c44b46bb8d0e 0x1a5e16f81890796) (w 0x6240de8c8f0fe9 0x248c3f289851952 0x231434b88d105be 0x6c411846cb8112))) (q (q (w 0x225c42485ed0fea 0x248c3f3875b0d96 0x1a5c4688ca903fe 0x233400c88c705be) (w 0x3944388089118a 0x99c30c42318312 0x70c53a42df95c2 0x69c65c80cb0a96)) (q (w 0xb7c3018a451056 0x347c2e085dd068a 0x23444d78685109a 0xb3404488c5119a) (w 0x70c2a888ae8387 0x70e04488c5119a 0x7b61a981ed0fa1 0x70c46785c114f6)))) (q (q (q (w 0x231c072887103fe 0x1ada0e1c8cd0032 0x17b646681c3063e 0x1a5e04485871189) (w 0x70e0e184f51199 0x17b40e1869711a1 0xdf406c82fa8387 0x70c1bd88968bdb)) (q (w 0x23466288d086f7 0x8c404488c5109a 0x2843fa837b119e 0x2860e18897119a) (w 0x182c34bc2d70d91 0x92411880a109ce 0x28646681c3112e 0x234235bca351245))) (q (q (w 0xd1446785bd0d12 0x8c404488c50562 0xdec46681590492 0x225c050884d0cb2) (w 0x92435640a18386 0x26a408388ce86f7 0x225c050837b0d5e 0x19c2050c8cd0386)) (q (w 0x1154229825305ae 0x1846ff83d2820f 0xb1c62987f506c6 0x7fc2d9884d053a) (w 0x233c54888d086c7 0x41c1b189fb1186 0x64463884d03fe 0x3944388089118a))))) (q (q (q (q (w 0x70c44b82490462 0x286050882b119a 0x225a072c2d905f5 0xe7c46641078796) (w 0x175447041c390e2 0x12da118c1f703fe 0x24cc2b543638bd6 0x245c28c899486f7)) (q (w 0x7bc17f43cb928e 0x1d345dd8d5a88a7 0x28cc51387e7040a 0xc7c57c8353059a) (w 0x136441e8cb510e2 0x21ec1e3867b10e6 0x21e4357886d108e 0xe3c43945bd9006))) (q (q (w 0x20a4438438f907a 0x21e4423887b071e 0x6ac43545bd8b7a 0x1e2a2dec5bd0bd7) (w 0x250429d85390bd2 0x194c1e38c6f130e 0x16f443e883b10f2 0x199429a88088bd3)) (q (w 0x19c641d89870cae 0x21cc356c83d10f1 0x31c25446cb8bd2 0x5a60b488788953) (w 0x19740b4825b1005 0x21ec365887110f2 0x21f42f488730ce2 0x6443c45bd8b7a)))) (q (q (q (w 0x4ca2dec5bd10ea 0xe3a2f4c067020a 0x11ec211438f908e 0xe3c43c467187de) (w 0x1b2e1e38878871f 0x5a4401825b049d 0xf1c43988710cba 0x21e212dc98702d3)) (q (w 0x5a61c7898702d2 0x21c40b4852b10f9 0x93a0b4c5bd071e 0x32d4438831f150a) (w 0xe3e41084d9107a 0x20f443883fd1a9d 0x20841c78803033e 0x29c435801910ea))) (q (q (w 0x35443c438f90f2 0x354356887081ab 0x330c63040d5871e 0x25ec49284a507de) (w 0x2e4511877f0f62 0xff42498be719ce 0x96c57c8310878f 0x1e1c3a683c7040a)) (q (w 0x21c424980f3185a 0x1e2c22d886d10ee 0x6443a84ff09f2 0xe3c280887b10f2) (w 0x20f406a880302d2 0x25ca06ac5eb10f2 0x96e284802b08a2 0x1b2a1c7c9850159)))))) (q (q (q (q (q (w 0xf1e06a88730d26 0x177425b860305bd 0x1a1441d85c11a3e 0x93c438866510f6) (w 0x13c216fc879078e 0x152c3a9850f17be 0x32c1a88cb90906 0x6ae0d5886b034e)) (q (w 0xb7c0d581df1041 0x21ec06a887302d2 0x5a61e3824f10e2 0x29c457855110d5) (w 0x21ec06a887310f2 0x29e0b4887d078e 0xbfa06accb30f2d 0xdc452241699556))) (q (q (w 0x124c06089288357 0xb7e27e89ce83bf 0x2332044c0ab0111 0xc8405343c7999e) (w 0x22600a80888643 0x25ac27cc83d102d 0x8fa2a8c0890a13 0x8fe5bb85510156)) (q (w 0x15a206bc0d71359 0x64c41987f70a02 0x15a650f81890316 0x12042ee88e906c9) (w 0x42441e885f0656 0x15a447a432b8aa2 0xcac42c885f03aa 0x195c2a8823f0a66)))) (q (q (q (w 0x1f4c00c8e268657 0x154629787d286cb 0x20cc3fb88391426 0xcac50f818b0326) (w 0x15a611f8015102e 0x16f629a83a71781 0xdd42de856911e9 0x8fc42f832b17ae)) (q (w 0xb3a11fc23f107a 0x23d4167cc850316 0x196a195c8171066 0x7541954569847e) (w 0x217c6f8856917ae 0x75611f80890c22 0x29c1d280631b15 0x231c36f84030b26))) (q (q (w 0x22440c580ed0032 0x2244b589b904d2 0x213411f8b770582 0x247a044c1d50156) (w 0x7560cb80ed074a 0x134411fc46708e5 0xcae63a868684d3 0x119e2a58c750b31)) (q (w 0x33a239c0610ac1 0x10ac21180170072 0x39c07886cc802f 0x33e0d287c68073) (w 0x242a0d2c25b02e1 0x328212dc97b124a 0x722211c009110e 0x252a0e4c4d50382))))) (q (q (q (q (w 0x1704272442b86a6 0xca40ad44e58bba 0xd8a2b0c2170766 0x170442386ab0902) (w 0x194442685dd09ca 0x15a610b80a10ac2 0x72c4f688530c09 0x15842b4848106c6)) (q (w 0x1abc2ee88470d56 0x225c2e080a1109a 0x72e00c82170112 0x72e0e585db11a1) (w 0x1c0425481790fe9 0x100c34e89110e7e 0x225c0e580a70bba 0x28440680890b82))) (q (q (w 0x1374194867482f3 0x28410b81790766 0x18f457141cb8b82 0x2842ee86510af2) (w 0x29ba201c5c102f2 0x56a2b0c063161e 0x100c2b4c8af05e6 0x18ec57141cb8396)) (q (w 0x164e1a288ae8807 0x100e2e386510805 0x2a5c31e8235065d 0x11442258e550eea) (w 0x35211ac5dd0b8e 0x18f44d7877507da 0x28440688c515c6 0x43c27d88ca81ab)))) (q (q (q (w 0x325411a80d51056 0x28432885dd0806 0x72c05385c702f2 0x10e428340d58b26) (w 0x5e4640410f885e 0x225c050880d0cd2 0x70c40641cb81aa 0x13742ba41c38142)) (q (w 0x5e406a88970386 0x233406ac1cb0142 0x70e08388d082f3 0x29a0e5c50311b1) (w 0x191c25f42358482 0x100e30186c3065f 0x10be06d81f30c15 0x1b1221cc1cb0141))) (q (q (w 0x12fa1d7c535075e 0x30f2283c30d0596 0xa6459986190b6a 0x314c5bd83d71312) (w 0x1d14492869b0bb2 0x23d433d83a50a0e 0x19641b083450c22 0xb9431883af0942)) (w 0x16ac0718007004e 0xc0426a8137027a 0x36c21c81c90382 0x4f60508317000e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(2,1013422626637553797),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139534415212847257),(11,6652887865706944641841060829634578),(12,2040039),(13,37782842869971352446902301),(17,67),(21,1613965),(24,2213847995569993334804),(25,59243416400322270162124933),(27,77078097902025242631143639),(28,1751936540608749572),(29,136901614182452),(30,108210298305266003730644999),(32,999917878961578119),(37,9408852906269715611783),(40,1261030437329993735),(41,1842126183651868697),(43,1261030437330010117),(44,1261037034399776773),(46,1261030437330010129),(57,76170628670472685797105817),(62,5760466794301891623963564903137297),(63,170427859386395),(68,16980385985),(69,3914977999496187675971710406951044),(70,9408960980012831604788),(74,8194355942810935578127153133518870),(77,7121222419309793493125),(80,14362550358),(82,15717068780757343856017412),(83,1376296),(85,2072663),(86,12987768894067814449177),(87,3579028675657600311316),(88,1842008535035191302),(89,9076770979996205637767),(90,7748474768760792842387),(93,15089733905814147612676),(97,262474420603587145679784583189),(103,4612122911575264960529),(105,84122639949876),(106,139104932773974),(107,6288309586583523405447803697414169),(108,86321931657268),(109,84122639835188),(110,5608481308422950846488),(111,1071986469190164532),(112,1130522268155822230),(114,9002857885865209913396),(116,1540282755445891091),(117,37782843009586240235577369),(123,1788117074863382532),(126,102266460979345),(128,154484739457046),(131,140202094542912),(135,123160135065756),(136,65287897924442826694860933),(137,3025410157021814226952),(140,3911146621930089684996),(142,8302025743298578620569),(145,762591013431352920262653820932),(158,58336316103647886836416564),(159,1139547610493419735),(163,47525620721578902731620965680362438670),(166,9039904516195933970589),(167,38387453493361538668937248),(170,9335178530961013309619),(171,58337054090517623159799948),(173,16980582584),(175,1391681011582468116),(177,1121530463204942039),(178,562997786539630624),(179,17114833084),(180,102767697525126047598149684),(181,5111711971772292256281481385705525),(182,37782842847449505214029845),(183,572025876515299369),(185,170427658018843),(186,170427658084359),(188,16980295766),(189,77077323008161509956657305),(192,35736275591188),(193,214020291254243630300654520572190951057104303491694596),(194,9408979025199747293346),(195,138555176222816),(198,76473708689114533082038432),(210,623989486914594007525918670988),(212,1261043631469543441),(213,5172640922157994947488110506950813),(225,117656200593472),(226,7261870235288784176543076104953894),(227,69827176439837),(229,1008924524299419700),(230,13691822245),(231,8523538482),(233,9334921797191997907104),(234,572010482546974740),(235,134155989524643),(239,47833118122009),(240,1315079681783144452),(241,95119098552372),(243,1932092070575652884),(244,11342749748),(245,139101174374562),(246,1878128596351459381),(247,11611185204),(249,11074052148),(250,774711505958502453),(252,4685968444013859553312),(253,1013428677172764817),(259,869295894963920929),(262,9334881253798960111668),(263,16711868569),(264,8782597832933994645617940105527321),(265,126455112851590),(266,126455515504774),(270,139103792021668),(280,140204375875623),(282,8560118009300698333224),(287,129757339050160),(290,1769972931565568044),(292,1121513967912951894),(293,572010483352510493),(294,42374254122180900571708623038769758350),(295,1015895),(296,102266259734690),(297,106115556941876),(299,12101532540045590077457),(301,229256563884100),(302,69823015329817),(303,1878069767647412269),(304,468419446592536584),(306,1396172512890789910),(307,105016045478050),(308,609137833884810179801274253462),(310,1844845557902167146504),(313,1044949475578585250),(314,3578961117264337903636),(317,869299194304897169),(318,170427591024662),(319,628949711360505988119847649435),(320,1648378493358686257),(321,77078097897519442973646900),(322,35893435875760034625076810092987433105),(323,1720444885033271343),(325,631425288912419899384035377314),(326,841831266569043630429059850246),(327,9408965512751396298927),(341,11216408561937858002960),(344,7121298997547030020148),(346,9334921800491069620384),(352,136902151184436),(359,9150287705673214173209),(360,572013783364026409),(362,93695662009124756369096708),(363,12550823988),(364,12013690932),(365,15503909071),(366,1121489227089125521),(367,139103322087612),(368,140204712845519),(369,47831507509273),(370,1130504672546816052),(375,208915598696508),(376,98417364869172),(377,103916265316404),(378,101715899752500),(379,846777896022474804),(380,9002857885867223318580),(381,9002857885867223187508),(382,9002839868169239298100),(383,9002857882567748780084),(385,77078097834468499038855321),(386,614083548268930287712825688198),(387,15237560097920201842711),(388,9187455935386055524416),(393,136349642924065),(394,106115288604724),(395,106115288473652),(396,519972560624336073418192845337930704044076),(397,2398355973651537510408),(398,17047683286),(399,136901614051380),(400,106115288473640),(404,864792844556238901),(405,14943448025054197596192),(407,1130504671472951348),(408,69827377504285),(411,69822545469465),(413,229256563490836),(414,1116994422614433833),(415,1878068121400131637),(416,11806353092076256960529),(417,619028357324096069213833412762),(431,17114652870),(432,106115557187636),(433,626468995061985794956127911988),(434,119860593524838),(435,103916399468596),(436,139100906020916),(437,17047683159),(438,106115557072948),(439,1139534415682797773),(440,9408965512754483560623),(442,139102986444973),(444,103915459944500),(445,77078171598921847199596704),(446,139100905775156),(447,7084410015748688412725),(448,169329153187869),(449,9076811514592278274198),(450,31435871780650791851032584),(451,9298010295745312423989),(453,562985691508899862),(454,56628405936153),(455,15828567481419085398041),(459,9408947489558740271319),(463,75263528346716224453156889),(465,108211405136932574159224852),(467,1148524020670759074),(469,9408979023552426016954),(470,17047224511),(474,9408979023550479835298),(475,4686035998007800414273),(478,114859759342613973703311405),(481,1000352269719158943043914375200),(483,12618689956779578343446),(484,982955524242549815253500575765),(485,15237582622516415488022),(486,68723839246356),(487,1148541614735728785),(493,80273342496835),(494,1139511871331786804),(495,463918593730748438),(496,77076142290424058650919074),(497,27381252195),(498,887298196832829572),(499,896305396087570564),(500,950348591616016516),(501,124804368744580),(505,37780887443026550422970388),(506,13691822212),(511,477429393619648565),(513,631423775984041746451064201268),(514,463918595878305799),(517,1121531561642238004),(519,210015244632123),(520,609136020532996765652872249478),(523,138004548583588),(525,19647332235236435579535368),(527,77077323008161510090875033),(528,1531282152656896006),(529,1044954974143152261),(533,572025877991792693),(534,15053020595190753755202),(535,869298092444262452),(536,923326993851793540),(537,237502900699156),(538,16980402364),(539,932334193106534532),(540,1008890435613671476),(541,986377388634980484),(542,9408884439714182652111),(544,1711554783766782029),(545,126455515504777),(546,14021164875007729827884),(548,127557107581092),(550,130857454641328),(551,4611956251999162499084),(553,9002857882568352759860),(554,16712114228),(556,139104597369053),(559,115465402853049207104331808),(561,1648386740300013614),(563,7139670653092971817871136736509984),(564,2007092),(566,16442687540),(567,1062963875161890992),(568,15436669071),(569,31434469665955660219809809),(570,8781663611061588770958),(577,229252201357332),(580,869295894763405364),(583,193522570109007),(588,1540300897656692758),(589,40878466961410820707698436323297886343),(590,1148544913673674942),(593,12101532530699741110277),(596,1261043633348616209),(597,1121531562716307508),(601,9408708761391134351412),(603,1139514621251829812),(605,7563957791726800871560),(607,828760197904244788),(608,1022420481855488052),(609,1022418281489924148),(610,9408839394919600980130),(612,999917878962077846),(615,139101375791268),(617,1135011021691519029),(624,1139542110049198132),(625,186923352809492),(626,1139547611298496676),(627,9187347846801478811700),(628,9150233632238901846048),(629,8523368657784918950023),(630,846769648947068980),(631,1139547607807819828),(632,11806353092076257116189),(633,968358592548855860),(634,140204443902004),(636,123709487775768),(641,136903627317300),(642,7748326147773932134452),(644,139103321653272),(646,1071984268623224977),(649,92919001407540),(657,869299193029853337),(659,69827176439873),(660,139103321694260),(664,1022632168038130917407990292518),(670,76775497453693314849685697),(672,1148545462288638128),(678,1585320401457250321),(680,9150598493086072553676),(681,65289927187891973176582196),(682,423386197285666841),(683,153933305774087),(684,8191327264457945718919),(686,1148554809747972148),(687,47832312913945),(688,3800213946562246811668),(690,864795044049289269),(692,139104932372532),(696,38387896273771601955659817),(701,129757942939812),(704,421971238626495623837598853285389619216388),(707,69827377766465),(709,693278461854797997441164771353),(712,11363757328498919055401),(713,16980582461),(715,13208364209916567142441),(717,1008889885857587221),(718,869292595154722868),(719,85772107948053),(720,3449113),(721,11806479192864883712025),(722,1112492474402766900),(724,1044962121573064870),(725,138548733771828),(726,55617007907890002828402740),(727,71939609662750368669941926),(731,1112516663658709044),(733,9002857885865813893172),(735,9408708761390664523828),(738,169328817643549),(742,56630687735849),(744,4685936901221530279965),(745,7121204412059384610868),(746,17114652838),(747,134155922415812),(754,1139541561568633005),(755,68727664451613),(756,64986551926765506207555719),(758,76473560930493464069742644),(759,1148555905367113890),(763,1648378493358686254),(764,1648386740299874350),(768,169333179719709),(771,9187496469986557329461),(773,7121289979352054923316),(774,1121523864993734708),(775,1144045712428351662),(776,1121520016703365172),(777,127558516842548),(778,1117016417478754461),(779,163285999861785),(791,138546787024920),(796,1099002567651262628),(799,1148538315999994006),(807,9002853371271070253108),(810,15503564852),(812,869298643609600052),(815,32038969473756369778688004),(821,140203706245335),(822,139101174267956),(824,1477237858892357702),(826,136904768684216),(827,193522570108957),(831,208915598417979),(832,18135842811238431282331656),(833,391851654515171353),(835,122416726221243987513589792),(836,69827377766460),(839,74357940935341591244529842),(840,126456656355462),(843,58337607600938321272111156),(847,38386863053417298377703444),(850,2398355981899418304541),(851,136904298659993),(852,9150274191577006022788),(856,391858250913751047),(857,626468995062089370050976153762),(858,1787976885251268612),(859,572025880340865084),(860,7674714813513627435144),(861,58488181990138229594941691254874120224),(867,140203706269886),(868,7121289991448763343008),(871,170432825442329),(872,126033542186047456325828627),(873,22817570867),(874,1787965337157812228),(875,227053312294950),(876,1823994134176776196),(877,1842008532686258180),(879,139101174472756),(882,369312763308326932),(883,3547445),(884,1544788004340932633),(887,3481873),(888,1751958533056086060),(889,14942340130748496445506),(894,136904298537113),(896,3514649),(897,3547417),(899,127556503576740),(900,3514653),(901,3547421),(903,3514655),(904,3547423),(906,3252517),(911,13023869716791220813832),(912,3481897),(914,3547433),(915,15237560095721782919194),(916,423386198091046937),(917,1783483730447679532),(925,360326457660178440),(926,1139538264174731440),(928,421967749342159461738097653846165642330116),(934,3547447),(935,193522570108953),(941,3547457),(943,139103792021700),(945,3449161),(946,3481929),(947,3579091724402914983968),(948,14610298737421724516418),(949,80273342496875),(950,106398016484072923171291142),(953,8227810873904600678432),(954,1121526065158439108),(955,134156258173092),(958,9076897086833086128283),(960,193520556818509),(964,1540300898461999186),(966,864771401797632064),(967,1134987379439861884),(971,11806488217657465602077),(972,1143994578694602878),(974,963850593599782998),(975,1035908187637710950),(976,17114833116),(979,3481959),(980,17114800344),(982,4021867631414518071340),(986,208915733127228),(989,4686035992508765798425),(990,684627416702812184),(991,1860053722890649650),(992,1008886589873487968),(993,1148554259388358860),(996,1139516821281816738),(997,3579091711206761898004),(998,1148557009912176828),(1000,229256563556412),(1001,136354073264332),(1005,257506036793998641153001570312),(1006,702645111263600673),(1008,140203236442318),(1009,8264843959344669401113),(1013,702640713217089569),(1015,16913186940),(1028,77078356160953570572337314),(1029,1144050651304042556),(1038,1013431976445812881),(1039,1585320400517603353),(1052,139101979811997),(1054,16711950551),(1063,1148555360644874430),(1065,16980082875),(1066,130857454805197),(1067,1116985626589282441),(1069,1148557009711014095),(1070,7121271971546185244697),(1073,572025878662783001),(1075,1387177409069359124),(1079,229701174859841556),(1087,238710573607624726),(1088,572025878461456409),(1090,139103255052384),(1094,22079373332),(1098,194067829268509),(1108,1013430876934693071),(1110,1148541614803321039),(1111,16980582588),(1114,1535784104292442194),(1115,1860034479557951510),(1117,136349240836228),(1119,69823657410009289765077124),(1121,77076142272404161106780313),(1131,1008926177124515936),(1142,1387137825643986969),(1144,3911083585281550499844),(1148,175926223011869),(1149,1540287703718486098),(1150,12618036870511105556559),(1151,188022595969049),(1152,3579028655863706583048),(1154,391851654649266201),(1155,210015244755038),(1158,4685909895567288565780),(1159,3911173663870832648210),(1163,3383639),(1164,3383607),(1166,154485544861718),(1167,2287634973514098982932),(1169,210015244755041),(1170,3416445),(1175,12581147889260707692582),(1176,1265580219130290208),(1177,1148554259522642124),(1178,1589840493758890006),(1179,1144051208979202144),(1180,9150274186628532019249),(1183,69824827408437),(1184,1148557009912430812),(1185,22817726484),(1186,9408839395470833500310),(1187,3383679),(1190,4612235510912603635741),(1191,6912925716),(1193,4990042280206309504203040901742740),(1194,101715093749800),(1196,373821311207809031),(1198,517287690242321590981206345043609771122720),(1202,4362510361),(1203,274854729019115366590001463342),(1205,139102583455768),(1207,463918594938552340),(1208,16980435108),(1213,3416405),(1214,436900846404632596),(1216,56630687637529),(1218,3514721),(1220,1013429776952918153),(1223,101709120864280),(1224,139104932602013),(1225,3449173),(1228,101715093651496),(1229,1148557009576886460),(1230,128758156608456365703134519302),(1233,160950945671151468505186172948),(1236,8389042205),(1237,140203236532443),(1241,16980345020),(1242,262470492037476332793191841836),(1244,16980549684),(1249,193520556580881),(1250,1135043456008626226),(1251,154485410668564),(1252,68723503702036),(1254,3416373),(1256,139101979771037),(1257,463918595878404137),(1258,369324309858295813),(1260,1878038432035807252),(1261,3514709),(1262,1148554810553598136),(1267,2213847997219260776468),(1268,3383655),(1269,572010485097414688),(1274,1148554810553467064),(1275,17047216301),(1277,9334921797191997825177),(1280,3210003713942310068249),(1281,1860038328989499417),(1283,1396185707835703334),(1285,4685765761686709780512),(1286,65288783381671362859958405),(1287,2109531549725444853037173026586632),(1290,193520556818497),(1293,1441221704109391904),(1296,1148557009174118615),(1297,1823994134646661126),(1304,3449129),(1306,210564866326588),(1308,169328817643556),(1311,572025878662758438),(1316,11843278096073809510436),(1319,572010482547007513),(1320,1261037035473543190),(1321,95668787273862),(1323,69827377766480),(1324,3514711),(1326,572025876515127325),(1327,1396185707835727910),(1328,186922480082973),(1329,114856734558500736306462780),(1331,76167935017930528055935000),(1332,68723839246361),(1333,7564052382712339865754),(1335,1333122117302255641),(1336,188022797295686),(1337,136904298733721),(1339,130857454665901),(1340,1720444885033214017),(1342,571992889354297352),(1343,1261089810957910024),(1345,463898251557543943),(1350,1071984268556165296),(1354,869298093920936096),(1356,73753035303646266628481146),(1359,562982942327210004),(1360,563017027657572372),(1362,1878069772278186061),(1364,1950128462002274342),(1366,208923115102330),(1369,257522661627167870579594543126),(1375,8523620439),(1376,69825498357785),(1380,1396172513494769689),(1381,1013431976446238880),(1384,1139540462862106693),(1385,2287567419519688425480),(1387,391851652635893780),(1391,1396172513696096278),(1398,1261030437799796758),(1399,572025876515356704),(1401,4611978786491584528416),(1402,208915598377011),(1406,1040471),(1408,41875083615627495819983196100263772296),(1410,22818234450),(1411,26297162157932335048474646),(1413,292754868647698440),(1417,10920940892388331929625),(1418,7748766872050519959116362566647870),(1423,17114652807),(1424,77076142290422957662797969),(1428,262466865186185465618499870747),(1431,1535784652907249672),(1434,1711437685778194461),(1435,74357239909522245437104278),(1438,869298643609600157),(1441,7047444454062500708488),(1443,7969822193993922060423),(1444,56630687481876),(1445,170432825565209),(1446,8523849815),(1447,22952271959),(1448,1013428677844263072),(1449,8302021240249377882269),(1452,869295894897680544),(1454,1121519464866627680),(1456,16980386011),(1461,139105000128700),(1462,126458199326803),(1465,140204511650014),(1467,16980574422),(1468,999917878962077875),(1469,8707800057628622971040),(1470,9408852906269715513494),(1471,127008023036070),(1472,12101532530699741241361),(1476,175928370536496),(1478,16980148387),(1479,68009198652320438912565405),(1480,22952026199),(1481,8301827554674377588872),(1482,3468379712770348843016),(1484,1720444885033402430),(1486,11438129878859730870294),(1490,306262368525139988),(1491,306262368525123592),(1496,193520556793888),(1497,136349105725449),(1502,170428463259667),(1503,1585336894333083680),(1504,1148557008100319422),(1505,186919459913733),(1507,9408979024651467980990),(1508,34087008149524),(1509,13208337187768711561257),(1512,1130525566757953671),(1514,9408965508355497582782),(1515,1139547060267884750),(1516,51682885484597),(1518,194066554028057),(1519,1148557008100319295),(1521,163),(1523,56630687506452),(1526,1261030437799796756),(1527,1148541614467260561),(1528,170437120507942),(1529,1148545463832150192),(1530,1099005867595169941),(1532,12101532530699875459097),(1534,1441220604597854240),(1536,10920940888539839766533),(1538,1148555359436914878),(1541,175926222913568),(1544,1787965339506745350),(1545,463918593932075030),(1547,32947139699609123953328172),(1549,14905446628855839596585),(1550,38387896201692564689485856),(1551,257511175503540295367743766536),(1554,108202698242201285109817351),(1556,9187307291312135372926),(1557,1535794549719973938),(1558,1540287703248683030),(1559,1139547059999326365),(1560,9335151509363249086651),(1561,9408947485158948569250),(1562,1121515067424448665),(1563,62871780364736985262334088),(1564,571978045544669192),(1565,1585381974309847072),(1566,126457864577158),(1573,2941239),(1574,122408425186410819356295234),(1577,106115355779234),(1581,175926223011865),(1584,3911115110478472429574),(1585,1144000075715223573),(1587,1148555360443285679),(1589,1148554810553598168),(1590,1261061225534660630),(1591,77078356174464369454448802),(1593,170428664791065),(1596,1396172513696170031),(1598,1148557009576632508),(1602,136349912072213),(1603,1878069768117198884),(1604,131407076188294),(1609,9408852908468806017232),(1610,16980590812),(1613,1148544911525945506),(1617,127557309145264),(1620,139652338819167),(1621,4686035996356855111709),(1629,7969822190145161560199),(1640,16712122552),(1641,17114800312),(1643,9187523506980571775128),(1647,869299194305118383),(1649,14020966716623856967712),(1655,11474370266987869519910),(1662,1013431975707672733),(1664,140202632265903),(1665,8302007728900203028615),(1667,53332153090077),(1669,1819512527936544812),(1676,140204712976574),(1679,16980590780),(1687,15237506058024618049574),(1693,8301904132363334844569),(1696,1261055728781828104),(1697,391851654045237273),(1698,1116979029519540358),(1700,572010485298765849),(1701,69825498456124),(1705,1121530462063829145),(1708,140202632405182),(1712,136905774579814),(1716,9335047910074916995096),(1717,122113314174702019414401056),(1719,76473561164705936614850716),(1722,67103352950413652806238343),(1724,119687567288493311217205314),(1727,1540300897388216345),(1730,9076870068535266394247),(1731,1396172513494868009),(1732,1261021640901402632),(1738,1148555359906750654),(1739,1540282755446259737),(1740,208915733127276),(1746,1261055728781959193),(1749,2576128492272046993798198600974340),(1750,238050777505840),(1752,208915598770267),(1753,1396172513494843433),(1754,572025878662881333),(1758,22817726532),(1759,1878038432035807257),(1760,170436315299878),(1761,170428463538214),(1764,2150098845719447346883892655210500),(1765,193520556679200),(1766,1338760365869130634451910846971913),(1778,1720444884832075841),(1779,732948758678933967724783665156),(1783,22817685581),(1794,563008233376587829),(1802,1148556451766411303),(1806,3911115115426409390098),(1815,27985616978),(1817,1013431426018943123),(1818,154487222706229),(1820,58337459990954185596313753),(1825,47833118318617),(1826,1711436585125814325),(1827,14020912673427993042980),(1828,27985068109),(1833,139103791775908),(1836,614085967227482249434072514696),(1849,1144000077460652053),(1850,1008892088639291413),(1851,53332153090113),(1854,9076843046387410395302),(1858,6510272577),(1859,126455716831366),(1872,9150449820414983725109),(1877,88519209295897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7042a986111175 0xbea0e4c4d5062e 0x7240e5430188d2 0xbea09ec0a1027a) (w 0x29a0e4c6350c96 0x7a405341cb8586 0x15b422b8b7a875f 0xf62250c6591312)) (q (w 0x2dfc29e45078566 0x18b4582453d8b62 0x1c6c4bd89190616 0x7640ff822f0e3a) (w 0x11a45bf82f911c2 0xa7422b82d70a7a 0x12241ec856d04a2 0x23d41d289890a0e))) (q (q (w 0x1140278b470c22 0x14cc00784a1014e 0x1a4020852f0a6a 0x135465d81050276) (w 0x10e418b800d0382 0xbea09ec0a1027a 0x12ca117c6370c9a 0x182a21ccbe30366)) (q (w 0xbf222bc0d904a6 0x12ca244c0d305b2 0x215c12044a18252 0x7a628981e90b86) (w 0x20ca120cc4b1795 0x27ec33c81c7838e 0x217c18b81eb1a3e 0x1672283c8f5027a)))) (q (q (q (w 0xc5c0d984570d2e 0x39222bc67b038e 0x115c2d540e581a6 0x115e47a813d0a0e) (w 0xd1436f86890b55 0x115e09e845711ea 0x141e08181051175 0x115e050850308ad)) (q (w 0x140c42f836d0989 0x114126813a8a27 0x191407080b308e2 0x141c21886030d86) (w 0x1b7c32c8665062e 0x1f0c42f836d074e 0x94c0a984f30a06 0x2ce289853906c2))) (q (q (w 0x2cc126c0db0805 0xe9c32c8665062e 0x2ce281885f06da 0xe9c18b832f1b29) (w 0x1964059860906da 0x36e06d850310be 0x10c427586451b29 0x54c27980db0a0e)) (q (w 0xd8412985390f86 0x2cc304836d074e 0x1314281885f0cb2 0x2ce281885f06da) (w 0x23c460b8b290e4d 0x10a415183f107f6 0x7fc03082291702 0x7a458f80a711c2))))) (q (q (q (q (w 0x1c9449287630d36 0x1e6c3c987910f2a 0xb9423e81d90a92 0x113409487f70b62) (w 0x1afc62984b30b7e 0x239c18b80230cf2 0x64421f850f10be 0x36e13c8c67006a)) (q (w 0x13cc06d824d1175 0x144c29c87c302a6 0x16ac41983a70166 0x94c1b683610cb2) (w 0x4f418b83450dbe 0x115c281885f0cca 0x11a407240b38142 0xf820a9c31701b7))) (q (q (w 0x12f423481ef0506 0xc5c332860b0392 0x140c42f84b30252 0x7240f784c48393) (w 0x217c25981290c16 0x28422b80b30a06 0x7a671787928393 0x10bc28181531175)) (q (w 0x12440f4854882a7 0x7a626484cd0a1e 0xe9c66f85ef0685 0x54418b82f103de) (w 0x2c21c81050c7e 0x217c05981c902a6 0x54605084570a06 0x1cec1f684690c71)))) (q (q (q (w 0x1f4c2e980a700c2 0x7a41fb8409009a 0x130405b810508fa 0x199418b812702a2) (w 0x18fc2df87f70312 0x2cc0e48153020a 0x140c42f84b3027a 0x1332093c0a108ae)) (q (w 0x4e609c8045045e 0x7240a98105024e 0x28422b86650166 0x41409c40b3862e) (w 0x15246d6879a824f 0x143c0d7813988fa 0x19c02089390fee 0x228415281388083))) (q (q (w 0x1d9a09cc1891332 0x6c4419413d86ae 0x62409c813d0fee 0x143c09cc8a10726) (w 0x4d433281270992 0x54645081050082 0x318407a838b0129 0x145449786f3094a)) (q (w 0x7fc09c83930a3e 0x1f4c470843f0b66 0x5441fb8409081a 0x18dc2488b6b0b56) (w 0xd447380230c8a 0x199409389990c7e 0x228402081350312 0xd043fb4095820a)))))) (q (q (q (q (q (w 0x1e6c419875b0362 0x4e60c48a15027a 0x16ac23685dd1335 0x4e61c9813882a3) (w 0x54404a89450a1e 0x2cc4508041026a 0x19940938999020a 0x18ac36b40418142)) (q (w 0xe4c11383850e36 0x1fdc0ec82a500c2 0x6fc17f85b303fe 0x18dc32683f711c2) (w 0x12c5be88bf1aea 0xc4508be30a6a 0x19940938999020a 0x12c02088d88097))) (q (q (w 0x1fda020c0a10166 0xd0414e89390976 0x1e6c419875b1712 0x54409c8a15027a) (w 0x143c450819d0726 0x13b4053404b8f86 0x26744be404b8096 0x4f40e283110456)) (q (w 0x23842d981ff0726 0x199401a8109163e 0x1e6c392874d033a 0x228450a879113d2) (w 0x1b646008bc2812b 0x88410c831101ea 0x2541c98b891836 0x249433f84ed014e)))) (q (q (q (w 0x1d6c3a6872512f6 0x8c50a879b0f26 0x25601a88e71142 0x1dc22780c90175) (w 0x3f4419809d06ae 0x10b423b87f70362 0x8c6e5854f1386 0x36cc053407791ce)) (q (w 0x1dc3cd874d09da 0x11402388e10266 0x193416b84d1081a 0xd423482fb0596) (w 0x1d444ae4045820a 0x1d2c48c8925130a 0x7411240478e8a 0xc4407a86d500b6))) (q (q (w 0x7fc58f88e0803b 0x306c3aa8a31003a 0x372c343895d0ed2 0x10840ce80470726) (w 0x19fc01a88e712f6 0x87c00b401d924a 0xfbc31680a90616 0xd5c37984411bde)) (q (w 0x1d8c5c483bf1836 0x743cd87950eb6 0x25ec49284210cfe 0x11c1c980350046) (w 0x2e2200bc8e7033a 0x1d4c3c98bfd0d76 0xe4c0228999002e 0x67404a851f0a2a))))) (q (q (q (q (w 0x239c0848be30046 0x12c45081510cca 0x28402084d511b2 0x1f0c51040178166) (w 0x18cc32382fa803b 0x11618b83008083 0xe9c128828f07a1 0x169402082d703de)) (q (w 0x182c0e88045062e 0x2cc25784da8083 0x32ec06d88ba808f 0x182c0138317008e) (w 0x11e34b84e6804f 0x12bc02380271cb1 0x9e30583170166 0x71a023cafd0165))) (q (q (w 0x236447a804b8cf6 0x9e01381b30082 0x2cc01380ab0b55 0x9e18b85a519a2) (w 0x112020cafd11b9 0x9c0e086c905ae 0xc72013c3170c16 0x29cc0e0885f0966)) (q (w 0x13a2022c0b3095e 0xf5c0c481bd0a36 0xe9c15983170166 0xdb446c885f0cb2) (w 0x334a03bc045004e 0x20da03bc077062e 0x2d3424988dd1a0e 0x9c36f85ab04a6)))) (q (q (q (w 0x9e0598077008a 0x12cc18b86a711e9 0x274a022c1c117c6 0x30d41c480a70926) (w 0xc5c05984d90562 0x2cc1b581c117c6 0x27d2022c0450d5e 0x245c3c440778942)) (q (w 0x9c05b89430ee2 0x237204ac0b30926 0x2f8c013831700ee 0x250a03bc455008a) (w 0x25403b809d916a 0x2cc2498027016e 0x9c05b809c80ef 0x1dc46c80b30926))) (q (q (w 0x1a40534045808a 0x704259836a80d3 0x236203bc85f0166 0x1dc448b80771722) (w 0x2cc01380b71286 0x102c094808c80ef 0x2f8c0238d6111ca 0x9c02280770032)) (q (w 0x1162e380a6804f 0x29a023c32519a5 0x29a03bc2cd07be 0x11dc2a6408d8dfa) (w 0xf6416e82730ff6 0x38e40d98b590a46 0x1e442e082c318c6 0x3fc48b80771692))))))) (q (q (q (q (q (q (w 0x2f8c1928ca911f6 0x239424984af004e 0x2560238019157e 0x239407f86fd00ed) (w 0x11c00c802711ba 0x161458a4047812a 0xcfc3d387e50b1a 0x1de3bf878314b2)) (q (w 0x9c16681cf008d 0x6e1ae801a808f 0x26c051846b0125 0x1ac0de82470576) (w 0x2843298d52812b 0x13fc08e4047808e 0x27611e80a68137 0x17ec3f08c9b1519))) (q (q (w 0x2dca054c5b506be 0x2ce29d843d0c86 0xf5205dc2bd04ed 0x135420f40c9874e) (w 0x351401a876c81b7 0x1f94419897b130a 0xe944918cab0fbe 0x2dc290804711ce)) (q (w 0x654407411d804e 0x1f8c4074127833a 0x67c40b41298fba 0x170c3af41399066) (w 0x194c0eb83f4827b 0x54645d83e50b82 0x1ef20a9c78f171a 0x4f4303419f92ca)))) (q (q (q (w 0x10ec0a883eb0fa6 0x54c21b84310f1e 0x460088152827b 0x4420a9c3b7049d) (w 0x19941cb41118362 0xce0358032835f 0x17b20e2c65118dd 0x13540bd41c79372)) (q (w 0x7261d48cde82f7 0xc0a0e7c65708b1 0x17243d641d78cca 0x8660ca8c0a83d3) (w 0x259a04ac0030129 0x172460b421f8b96 0x22e14b808a8443 0xa1201bc665006d))) (q (q (w 0x1a841b142258362 0x8a6011865e844f 0x29a117c327014d 0xae4053423d856e) (w 0x78e0f180a6849b 0x29a139c2ad014d 0x16e405342778b86 0xa0e19180a684f3)) (q (w 0x29a142c315014d 0xabc053428f858a 0x8ce11980a6852f 0x29a037c06f014d) (w 0x824053406d80da 0x82e10580a68413 0x29a0f2c1e5014d 0x8e4053403b8076))))) (q (q (q (q (w 0x8de11b80a68473 0x84a053c23b014d 0x85c5294213842e 0x7d610b81f48477) (w 0xcb2151c2170591 0x85c03a42ad842e 0x85e10b832880eb 0xc2c07a82d31b91)) (q (w 0x22ea157c3930622 0x17742bb82b18b82 0x1e3c4dc83eb02a2 0xebc2be413d827a) (w 0x29a43c642b388d2 0x1ef430688ba856f 0x4f41ed876b01d6 0x58c45d42b98562))) (q (q (w 0xac423482b90f82 0x2dfc537879e82c7 0x7641f3822b03ee 0x5441f584690afa) (w 0x9c3de80630562 0x1e7a15cc1630f1a 0x1b3c56481f716fe 0xaee01387bd074a)) (q (w 0xaec3cc855d1175 0x1e3415c871b1232 0x58e15883e702c6 0x15f4137c26f03e9) (w 0x15da15cc6530eea 0x22ea137c57d04de 0x5441f581630572 0xc8446141638562)))) (q (q (q (w 0x334c14182b68577 0x1ef409e88bb056f 0xfac0a882b10566 0x1344071887e857b) (w 0xb0e33083e907ce 0x76416182bd0a7d 0x65c45d86530afa 0x150c21b843b0f7a)) (q (w 0xfac0a882b10566 0x135c1178672857b 0xaf2162c6530cc2 0xadc29f416382c6) (w 0x65c2d982b30586 0xd9409e87bd02c6 0x10dc21d883d11ae 0x194c2be81d90862))) (q (q (w 0x54415888bb07d6 0x183415c82c4827b 0x5441f588bb027a 0xcd41c3413d8562) (w 0xa46148823a82c7 0x19d2158c2770565 0xace45d822f008a 0x1e741fe81531851)) (q (w 0x2343e082b309ae 0x11c3c6879f045e 0xc7a159c8bb0032 0x194c66985c104de) (w 0x1f041fe81530f32 0x54426b84d90f3a 0x1e3400c879f07d6 0x54e15988bb008e)))))) (q (q (q (q (q (w 0xfac0a882b9063d 0x22ec33a82b31176 0x54e45d85c102a6 0x22ec137c5c10571) (w 0x22ea159c3eb02a2 0x4f40e8857d0ca6 0xfac159827702a2 0xade1a98aee8567)) (q (w 0xff456b82070d05 0xacc3ce81cb0506 0x1e7c0a987bd018e 0x54c0cf42078032) (w 0x22ec13782070f1a 0x1ef20cfc3eb02a2 0x643cf81531302 0x67c1f581510562))) (q (q (w 0x7442be41539176 0xfac0a8813d0b82 0x1e740cf88bb08aa 0x6e45c9413d82a6) (w 0x54e0408151851e 0x237a0e8c2770c35 0x3522103c8e70032 0x11c44d426f8a42)) (q (w 0x942158c0191022 0x391a126c24d052e 0x1dec4ed86e70fae 0x23341fe8d968567) (w 0xaf629985508573 0x177c0e582770c41 0xfc04f42c3890e 0x52405a403f8146)))) (q (q (q (w 0xb261a282f6816b 0x2f2a162c0450589 0x1b9c4f487d905de 0x2fc45ea42dd8e6e) (w 0x165c5e585f10c56 0xb960ff891913d2 0x272120c2411b0d 0x2d72177c2351d0e)) (q (w 0x30b452c87e514f2 0x8bc023889901fe 0x124c127801911a6 0xbee215824e85e3) (w 0x15bc2bc85d90d35 0x1d1412089250c46 0x28e43a08d0b03b2 0xb340ff88670b22))) (q (q (w 0x165a120c24f06a6 0x27a463c8a7108c6 0xb3439b8919122e 0xc042e082408603) (w 0x1ad407c87b70db2 0xb344ea83df0d62 0xff42d988d51156 0x124c00c88d30ca6)) (q (w 0xbc4023889909ea 0x1392020c0410d5e 0xba446d834503b2 0x194c166886705ce) (w 0x906139825081f3 0x2362041c0830129 0x342c6e140418082 0x277204ac2a11836))))) (q (q (q (q (w 0x17d45cc42f1808a 0x73c4d943018732 0xc56232846e8607 0xc5e0e5832113f5) (w 0xdc2191c6650769 0x31f435184b70896 0xc964dc86850bc6 0x13ec1d5814d1011)) (q (w 0x19aa0a6c6650a72 0x3400843278c06 0x78c11a4007800e 0x36104804304a2) (w 0xc0a008c4d30391 0x7ac2da85dd0d66 0x9e41058e7c8393 0x3c009813c83c7))) (q (q (w 0x13f427b82098012 0x87439e81cc8417 0xce4321824d0aee 0x1a4c00389b3192a) (w 0x73613b86570bba 0x15642d782930121 0x101c23a84d5103a 0xa8c30e40918a66)) (q (w 0x1082151c60f0bca 0x10d410e4303840a 0x9dc1d782270653 0x37a003c693000e) (w 0x1204039432d8bba 0x9dc1d7857a80e7 0xce62da8854865f 0x17ec5f98a770515)))) (q (q (q (w 0xc840e083d88517 0xc861908d3a867f 0x24009800f033d 0x3e0dd8cfc8013) (w 0x5ec06d81d70011 0x3600682388013 0x2fcc22684810411 0x17ec4d582790396)) (q (w 0x2d4c04d82088027 0x67a04dc1c116a2 0x231206dc06900da 0x322426340418082) (w 0x1b14363864517a2 0x2dc0d2417b8cca 0xac3e884ad068a 0x4f20cfc97b07da))) (q (q (w 0xa5c006823500da 0x9dc06c85ad0c9e 0xebc4cc84690912 0xd061f781e8834b) (w 0x82a1a1c36f0411 0x8221afc80910b6 0x5e43f743618bc6 0x6d4565820886c7)) (q (w 0x14d426a81d700e6 0x824240854080e7 0xdc613b83af0892 0xd7e332853506bd) (w 0x9021c2c32302cd 0x1b141ea868d047a 0xe2e10181e88483 0x5a21cbc1b31419)))))))) (q (q (q (q (q (q (q (w 0x15ec2bc83ed0c96 0xe662ec816988d2 0xbba1d4c2970469 0x822026c09d009a) (w 0xd141cc43ab8a72 0xf5c1398b8e8733 0x3b463642738376 0x106020880e876b)) (q (w 0x8221dbc1cf0f41 0x190c145843d090e 0xf6e4d5853516e6 0x17ec33580b30411) (w 0xf8633582088167 0xbf2192c2e1064a 0x78c5fa825105ae 0x15cc32a83af08d2))) (q (q (w 0xbe21f2c27917c6 0xfb412d43e785ae 0x1134059425b8bb2 0xdc411983e48167) (w 0x8ce4d586630baa 0xb92146c5150519 0x132c264864507ee 0xb9613280e30cca)) (q (w 0xb541ce83a10e55 0x11a41bc845285ab 0xe762608bf486f3 0xfa64088adf100d) (w 0x119a1f5c2d70d1d 0x1c4c6f343f59b96 0xe66008039021a 0x43649284450fa1)))) (q (q (q (w 0x7e19d801f0fa1 0x2ea201c0b702d5 0xa42204c5e1010a 0x1642148c5d5163e) (w 0x2d841a1440b859a 0xd0e29a866510b6 0x39143e8867f0681 0x1a521a0c353124a)) (q (w 0x180c25b41e983d2 0xc963328167064a 0x82434585391809 0xb6c14880df0bbe) (w 0x16d41ed440d8bf6 0x214580441f97c6 0x26ac19c82088857 0x65c5ee43398bf6))) (q (q (w 0x17e02f8dcc885b 0x29e1d78277014d 0xf6e5f1827907b5 0x328a217c1b10975) (w 0x172c6f2443184ee 0x80411544358b9e 0x16841c7405580aa 0x394a100c7550eb2)) (q (w 0xbb41f681d904ee 0xbb64e680c713b2 0x53a1c7c3bf0ea6 0x53e28e84790be6) (w 0x7420aac64702a9 0x14e41b041d18bba 0x2f8c1708941038a 0x194c022866e838b))))) (q (q (q (q (w 0x10de0ff8a5e86c3 0x334a21cc3530d3d 0x2b446df4217842e 0x46c34086fb03b2) (w 0x26cc2ee83450626 0x73440b80c700c6 0x1fdc0cc8c1c8877 0x159c24382bc887b)) (q (w 0x91c0b5443f831a 0xfc04f812b0126 0x10e2049c0870976 0xecc14e82bf0806) (w 0xfc0498304813f 0x23cc1d98087013e 0x19ec1cd8507087a 0xaf447a8005090e))) (q (q (w 0xd4c28785330a6a 0x13540da843f11e6 0x1626a81b50ace 0xdbc5b088a90411) (w 0x268c0ec8970807f 0x1fdc1d982a50546 0x24e14e86a4810f 0x188204fc60f0c3a)) (q (w 0x178c04f82790126 0x27c0658086813f 0x178c16f839b0aca 0xaf40c481bf0ab6) (w 0xecc01f843f0a66 0x1abc26a883306a2 0x8244d581ae807f 0x21e64988ad090e)))) (q (q (q (w 0x7fc03180ed04d9 0x64469809f859a 0x20ca0b5c80f018e 0x1f0c2624189949e) (w 0xa8e5f183751072 0x26a15fc3f10945 0x1254487409b89aa 0xe1447a42df892e)) (q (w 0x23ca0c4cbe30312 0x2fc0d0818907e6 0x205c46c82cd1066 0x23d41c48bc68313) (w 0x3b40cb81d5123e 0x23640c480c71072 0x11f448041d5902e 0x1522182c7f71766))) (q (q (w 0x2ecc23e809702fe 0x1cc415387f7032e 0x1bbc3cd827b0de2 0x1bfc38183890742) (w 0x247c1a2834d06b6 0xecc47389e7022a 0x205c06380ed032e 0x754479818911b2)) (q (w 0x23d42878bde812f 0x6b4125854b071e 0x29a44798351112a 0x205c04b88a11066) (w 0x122c0d5417f91b2 0x5343e985e313a2 0x23d433282e10d0a 0x29a418288f31582)))))) (q (q (q (q (q (w 0x236445081ad018e 0x205c04b817f17c6 0x5365fe83c2812f 0x133c110869511e5) (w 0x11e447681d903b6 0xd142a7862d0c4a 0x120c3cd84a709c6 0xfbc4e6897b124a)) (q (w 0x2e9c37d870307da 0x31c45c8bed0f96 0xfbc110417f80c6 0x129c2568695092a) (w 0x5fa0c4c97b124a 0x205c46c8097032e 0x5fe29d8d58812f 0x191418a823f098d))) (q (q (w 0x26cc68f8c2f0c76 0x2f8c1bb85dd03d6 0xfc444682be8357 0x1fdc5d98d8883ab) (w 0xe24078891c8443 0x125c1f882410246 0x120c25384ad068a 0xb3437d89cd12f6)) (q (w 0x247211fcbe3018e 0x3b41e98a510712 0x90640b833d059a 0x1bec12083450905) (w 0x3b44198a510376 0x23cc45c88e70036 0x6e40b80c70112 0x942120cbe3074d)))) (q (q (q (w 0x2f8c59e424b97c6 0xa9e5f187c884a3 0x2c8215fcbe3096d 0x2f8c619430597c6) (w 0xd365f18c9a867b 0x230a0c2cbe30309 0x2f8c262436f97c6 0x7ae5f181ea86eb)) (q (w 0x3f2133cbe304cd 0x2f8c11240fd97c6 0xad65f182b4844b 0x322113cbe3044d) (w 0x2f8c05440c997c6 0x6965f181a48153 0xd7a139cbe304e5 0x2f8c15d435f97c6))) (q (q (w 0x9365f1824c8577 0xa2a006cbe30019 0x2f8c191428b97c6 0x7265f181c88647) (w 0x2712192cbe30649 0xb3404b88a10112 0x1d142968188870b 0x22e433d8b4b1102)) (q (w 0x62606389c906b6 0x21408b804f02a1 0x32411f822101da 0x62447a86650a6a) (w 0x6ec06389c9068a 0x22447988b9070a 0x205c45081cb012e 0x25c00d88a0822f))))) (q (q (q (q (w 0xa3c3fb401b822e 0x1bec24084a90c42 0x17740e682ed17ae 0x9dc40b801b012e) (w 0x54653488f2822f 0x20cc1a88817022e 0x14040e641178036 0x73633d8aa08313)) (q (w 0x6c04b818902a1 0x2fb208bc117102e 0x4e405f8351138e 0x205c08b801b1066) (w 0x25c280843a822f 0x6c0a881170036 0xc0c185401b902e 0x1cfc3a2847913b6))) (q (q (w 0x22542e284830a92 0xc6204bc0cb059a 0x50c223807b0c4a 0x5842568a61028a) (w 0x1c2c4bd894702ba 0x15243cd87930f22 0x14840c880cb08fa 0xa9c016808a80f7)) (q (w 0xad41ec8133046e 0x72c0de806f03a6 0xa9c0148b42805b 0xad41ec8507046e) (w 0x6f4037802d03a6 0xfc42c040298396 0xba4256820501ea 0x1b9c4bd830b061a)))) (q (q (q (w 0xd2c3cd87930e9a 0x11f403d854906b2 0x14841d280290fee 0x228445c88e70322) (w 0x236441980cb059a 0x1fda014c01b12aa 0x8d420e806f019e 0x81420082770b2a)) (q (w 0x12b453084210c52 0x1e8c0ec8993091e 0xcec54f87d50f26 0xa4479835d166a) (w 0x6c47389550396 0x236441980cb1142 0x16541fd88f08053 0xfc41f78629007a))) (q (q (w 0x1cfc4ed84ad14c2 0x120c2e287450f46 0x1042016c0cb059a 0xf54001812f023e) (w 0x91c14c81f507a2 0x191420b861d0c1e 0x43c228844b0c76 0x17744d98d1f1ade)) (q (w 0x23ca001c65703d6 0xb41a2800306ba 0x1abc01481ff0b66 0x2284419801b11ce) (w 0xc8c0b3400391c2 0x50c1c5807e8053 0x574256844704c6 0x1d1438489db02c2))))))) (q (q (q (q (q (q (w 0x1804241873f02be 0xf61ae81910196 0x8e411a80690429 0x261461d843080f7) (w 0xdd439f850f0f86 0x1ec0ec81e505d6 0x72c166801b04ee 0xa4479801106ba)) (q (w 0x228400d89550322 0x23ca008c8330196 0xb41a2835d02ce 0x23d400881ff0b66) (w 0x20cc47388e10006 0x724450400391b2 0x444d488f28023 0x58a001c8330006))) (q (q (w 0x179c419401193ee 0x23cc00488f50cf6 0x228400d8003002a 0x1af42878aca8013) (w 0x169c1c185f10412 0xc2c18681f701c6 0x16d447a867b074a 0x24644a385730672)) (q (w 0xb3433385c50e6e 0x23cc5a8835d0012 0xc26a80150382 0xe419801b1142) (w 0x2f041c9850f012d 0x17742bd81e506fe 0x69c1d988e702ce 0x120c3a9879711ea)))) (q (q (q (w 0x9dc25683ed06a2 0x32c1c0873f13b6 0x2712004c8330006 0x16cc0164015859a) (w 0x239c00a800903fe 0x26001883306a2 0x14cc40e807d0fed 0x23d401f8bd708b6)) (q (w 0xd4445c88e70686 0xa600d84d51066 0x121c352829d0861 0x1fdc28583890346) (w 0x2fbc0eb808702f6 0x23cc19888f50a6a 0x24643848c790052 0x32c1c087370e7e))) (q (q (w 0x135400182cd1066 0x6c470800911b2 0x246429a82e48053 0xe042e8873711ea) (w 0x236426a80290b66 0xc419801b0012 0x24c226400991c2 0x17ec68c801d0712)) (q (w 0x69c00483511016 0x54001883311b2 0xfa00ac0090b6a 0x7dc47985a917ae) (w 0x24643ec8a070f6a 0xb341c087370dce 0x2413c83db11ea 0x20cc00183510036))))) (q (q (q (q (w 0x17f40484029802a 0xd0c47a803f17ae 0x6c00a84d50006 0x5bc014403f8012) (w 0xe01f88f30006 0x24001841f11e9 0x1e41544003802a 0x91439587330daa)) (q (w 0x50410283bb04b2 0xd4403f83930286 0x5740b082cd18f2 0x4dc06880da8013) (w 0x36c1cb40158276 0x5600a81030a0e 0x28c09980810a0d 0x11dc23e87f700de))) (q (q (w 0x72c0d9811d14ae 0x6c001831711e6 0xc0d980148053 0xaec47a40158036) (w 0x4244c781cb0052 0xa645080030036 0x18ec322831504d1 0xf6468f8c2f024a)) (q (w 0xddc0f585dd1366 0x7fc1668a3f11e6 0xc45081b311c2 0x23ca01fc0290036) (w 0x7fc1668a3f0356 0x22844708003007e 0x30bc151403f8052 0xdcc215407985c2)))) (q (q (q (w 0xb1c21787c3067a 0x4b403c86650366 0xfec146407d8262 0x10a42a483ef0802) (w 0x25ec3b2898504ae 0x16cc3a287490e96 0x1fe0cd847d00c2 0x8ac20581dd0451)) (q (w 0x15243cd87250dce 0x9940ba817d01ea 0x11f40cd807f1b0e 0xb340ff85b300c2) (w 0xb1c03e836e80ff 0x239c45c807f0fee 0xc03c88f30036 0x254c24f822480fb))) (q (q (w 0x1f0c2ac87d2810f 0x22e6a2812b085e 0x20c21787c30679 0x22c04385070242) (w 0x1fc3fb82c706de 0x1e4479807d035e 0xa401f88f50cca 0x239c45c88a10366)) (q (w 0xfe47080030036 0x1e4c2fa8e491369 0xd3c1a3814f0c4a 0x149c4f5854b03f2) (w 0x6742908d4b0736 0x23d447388b900f3 0x1e8203ec03f11c2 0x20e47982e1185e)))))) (q (q (q (q (q (w 0x1d4c101825f0681 0xb341c983bf15e6 0x20c045c353033a 0x321c0ed810c8107) (w 0x2443a9814c8123 0x24e1a9819d0f62 0xfc47080830005 0x5201fc8d900fa)) (q (w 0x228400d8109131e 0x1f626a8d02802b 0x10fc47983530399 0x2dc6a2807d0c2a) (w 0xc0da84d5026a 0x140421f407d8036 0x54c283807c8107 0xadc0cc87f700de))) (q (q (w 0x6d404188f3002a 0x56001801b09aa 0x20c00a807311e9 0xc01f81b509aa) (w 0x26c01f407d8036 0x10da04bc01b0006 0x23d43da87d90e9a 0x20c479807306a6)) (q (w 0x238403e80971142 0xc01f81b509aa 0x5447a403f8036 0x1c440c18b88802b) (w 0x33405e80fb0eb6 0x24d41a783470f36 0x352c4f5854b121a 0x239c45c88f50a42)))) (q (q (q (w 0x113203ec393033a 0x346400e89d104ce 0x56403e401d8bf6 0x1d4a041c0290006) (w 0x6741c983bf03da 0x20c00e88f306a6 0x236401482790006 0x72401f401d807e)) (q (w 0x10840b686988053 0x11e43ef897b124a 0x295c491867b03fa 0x2ca041c2cd147e) (w 0x23d42da834d0bf6 0x23cc01f88e70106 0x236400e88a10052 0x564357807c8053))) (q (q (w 0x7b43c9832a80fb 0x23d41db88f30126 0x67447388b900fa 0x236401f80030b6a) (w 0x5200ec029003a 0x5600e803f07b6 0x11d42d782930475 0x17f420385330ab2)) (q (w 0x228400a80050c2a 0x6c00e84d50136 0x36aa001c03f0006 0x2fe42a484970802) (w 0x25ec3b2879b094e 0xfbc37d86ff0e06 0x7540318ba70236 0x10843148c24800b))))) (q (q (q (q (w 0x25ec4f48015894e 0x104c37d86f908f2 0x18c5d3811b000a 0x6e59784ac800b) (w 0x1d9425382df17f1 0x6c37d86ff12f6 0x7fc06b401b80c6 0x48a00ec6e70e9a)) (q (w 0x1bec37289cd092e 0xd82014c3b501da 0xb43fe403f8506 0x1eac1d1402d868a) (w 0x1f600e81ff0ef6 0x198401f8ac11149 0x20f401f88071132 0xa2041c0030cc2))) (q (q (w 0x2a0c43f8ba50042 0x86063819701da 0xa611c84430469 0x8201fc661007d) (w 0x201c44d8893059a 0x31aa010c019007e 0xfc1848899006e 0x12bc02280830042)) (q (w 0x12010c0030032 0xcdc4724005832e 0x1dec21040378032 0x1f400e85f3007f) (w 0x9b407885b30046 0x760ff82cd00c6 0xde063809f006d 0x204c45789910059)))) (q (q (q (w 0x7fc53380191022 0xdc408881b0b66 0xc01082cd0032 0x23542cd801c805b) (w 0x6441e88d311ba 0xde41e880e803b 0x84001802d003a 0x224c0638004803b)) (q (w 0x842d98807113a 0x6400e889b114a 0x20f444c40058006 0xc00e8005005b) (w 0x4641f88ba6800b 0x18c46f80c7032e 0xeaa00ec019071a 0xc8c0c2884f0f9a))) (q (q (w 0x32203ec2e10d0a 0xd140ec83ed0e0e 0x25ec24182e9095a 0x5dc61d4083939a) (w 0x9ec12886030c3e 0x361c132838902fa 0x24e16387450f26 0x6dc16384090191)) (q (w 0x5fc30183e0812f 0x112404b83c504a2 0x2c03a4097858e 0x2140f881571602) (w 0x76451c83450192 0x273404180b7012e 0x1fa416381b70126 0xb3401e807f0ffa))))))))) (q (q (q (q (q (q (q (q (w 0x8c66987a90b82 0x206400c88111026 0x14010801d00fa 0x20f40b5401d8006) (w 0x760108003003a 0x27a423c84130029 0x1bec37c801b12f6 0x31c0cb8ba70236)) (q (w 0x227425787a90612 0x226c2d9880700c6 0x84002801d0032 0x164c47140058006) (w 0x6447282b71a96 0x6e0638274802b 0x7647b88eb00f1 0xd1445783530046))) (q (q (w 0x560d680150036 0x108431285f31bc9 0x1c044ed8557094e 0x3e439b873f128e) (w 0x6441e88d311aa 0x20f400a88dd0b36 0x206c03c880e802b 0x5401188131022)) (q (w 0x14001883d0032 0x6e4b28004802b 0x1d1439f87090011 0x1ff424182e70ea6) (w 0x35a41a2859f0fba 0x8c17081c5115e 0xb3400c88111026 0x2404588188013)))) (q (q (q (w 0xecc10b80191022 0x1400a801b006e 0x170409f40058006 0x7fc51f88a30013) (w 0xb1400c889b059a 0x5602384d7114a 0x238a00dc01d11c5 0x135c004401d82de)) (q (w 0x646da801a8013 0x6e00480150046 0x6c472808b11ed 0x5600c80150012) (w 0x61a00dc0470059 0x5400d800902de 0x1ea400a8937058a 0xe001800509ae))) (q (q (w 0xae2002c0bf0061 0x146c40b88e10dd2 0x23d2004c003119a 0x23cc40b88630152) (w 0x228400188cd0156 0xd7400240098012 0x23341fe8d42800b 0xdea00ac8170006)) (q (w 0x1fdc24684df03f6 0x20cc0dd80150326 0x3bc49f88f5000a 0x236404488f3102e) (w 0x23341fe88a10012 0x51a00ac8e10006 0x1edc2fb82430512 0x3a435e80f70e0a))))) (q (q (q (q (w 0x29643f3805911fe 0x1d2c3a686f90e1e 0xe945a583f91406 0x19ec077893f000a) (w 0x160c00988f50a56 0x205c00188cd002a 0x2446c808911e6 0x157c46640059142)) (q (w 0x1600288170006 0xc466851b0aa9 0x205c00288d9035a 0x565bb88f28013) (w 0x4e4500401b8006 0x205c00188cd1066 0x86002801b06a6 0x1440b8e351a81))) (q (q (w 0x15aa016c003119a 0x1eec466403189be 0x6c1a988170006 0x24cc0184005800a) (w 0x23d401081b90976 0x18c246828f000a 0x24016804f1766 0x2332002c8170006)) (q (w 0x1e0410f400995fa 0x12e424c828708c2 0x251c1e58985078e 0x2cd43e787d7122e) (w 0x233447a85191172 0x9c412040218006 0x6f418286b907ae 0x152423b847d0fee)))) (q (q (q (w 0x23841e389170f22 0x298a016c1cb0152 0x238431282790bf6 0x249448b83c7096a) (w 0x11f42a487930f22 0x84016806f0fee 0x146c0e580050322 0xaea010c003119a)) (q (w 0x2afc47a402d8396 0x23340108833005a 0x144aa80050006 0x2382010c01b1142) (w 0x233416683df0152 0x23341b580318006 0xc18e40378006 0xc60988cc807b))) (q (q (w 0x228401b802080b3 0x8600188cd01fe 0xd341ea838917b1 0x146c07f805911c2) (w 0xd7441981b3005a 0xc466803d0036 0x841a288a1000a 0x8603586a88037)) (q (w 0xc46681650029 0x5600d819d0036 0xaec139823d0481 0x44190401b86d6) (w 0x140e5833f0112 0x46450801511b2 0x44009827700f5 0x2554269838704d6)))))) (q (q (q (q (q (w 0xcfc19083350112 0x5446c80050396 0x22844aa801b1142 0x23640028003119a) (w 0x38141274005802a 0x1400188cd11ce 0x233407f803d0062 0x239c1278ea10006)) (q (w 0x2e62002c003119a 0x11c40d40118be2 0x2844064013914a 0x6e06a88ce802b) (w 0x14001839f112d 0x1ad41e48b48805b 0x1092018c493059a 0x35e4630806508f6))) (q (q (w 0x23ec47e89c30a22 0x124c3b0877f0f26 0x432000c0010dd6 0x30443d9800104be) (w 0x124c16684050162 0x33405e8a6906a6 0x1ebc04887448003 0xb7401885910e82)) (q (w 0x124c166840503fe 0xc61e680cd06a6 0xc083825d11a1 0xd1475583d8806f) (w 0x92408388d1006e 0x1400188970396 0x6c534802d12ca 0x2172016c0050006)))) (q (q (q (w 0xb400281cb0506 0x5cc3688122806f 0x1dfc3a5873f07e2 0x30b40f3896f15ae) (w 0x101407980c707fa 0x224c0168493059a 0xdc00280191136 0x3254321821c806f)) (q (w 0xb47218036807b 0xdc2af802c806f 0x142e682b0805b 0xecc10b8004806f) (w 0x1662e68014808f 0x1400c801d11c9 0x206c26e87a8803b 0x5455f8543000a))) (q (q (w 0xf32032c003005a 0x239447783fd0002 0x8c00280190026 0xb400a8abf049e) (w 0x141178cd30006 0x16cc018400180ca 0x4c47288ef07fa 0x93c01180050032)) (q (w 0xc0168015157e 0x5401b80008063 0xaca01bc02d0006 0x37bc130830f0436) (w 0x35e42a284b11c3a 0x35ac3a28c110a22 0x2f436c83530ea6 0x1ac401189d5079a))))) (q (q (q (q (w 0xdc24982cd0002 0xc0168015049e 0x36f433e8c2a80cb 0x151c23d84130ed2) (w 0xf3460883f900ca 0x1ac40118037049e 0x5424982cd0002 0x1963c98003005a)) (q (w 0x19453886711af1 0xdc12783cd1822 0xb3400086b10046 0xc01680150926) (w 0x1efa032c77f0ec2 0x143c2588771173a 0x106420a85471b7a 0x88c159406b8926))) (q (q (w 0x15146308def084a 0x29c428885171af2 0x1e4c6b5806500d6 0x1d4c3a287610efe) (w 0xc432e809107c6 0x2f436c80b106a6 0xf3460887af13aa 0x1ac40118037049e)) (q (w 0x5424982cd0002 0x6446f8003005a 0x17e42cb4031800a 0xff42d98c7911fa) (w 0xc43a2877f0f46 0x30443d787b70122 0x1ac401b8353079a 0x8c1668abf0002)))) (q (q (q (w 0xb400a824f0926 0x1dc58340018006 0xb3429583a5169e 0x334c009867b01fe) (w 0x20441fe8493049e 0x2344c780150032 0x1400180010082 0x204c1ff4031805a)) (q (w 0x140008041011a 0x54127803106a6 0x164018c003005a 0x1401682b10006) (w 0x11c17d881a806f 0x11e001802d002a 0x173400287a90039 0x11c26c80150156))) (q (q (w 0x1040028031006e 0x6001802d0002 0x1272001c2770651 0x187a002c7e10522) (w 0xa2c5b9401d8396 0xb619c84810a6e 0x2e22018c0670279 0x41f540379492)) (q (w 0x1660318a7c808f 0x41d782770079 0x41b48852807b 0x401d836080cb) (w 0x1600288e080cf 0x29a035c9190a61 0x40278bb3051e 0x18ac3168ab280df))))))) (q (q (q (q (q (q (w 0x3fc1fe81ff07be 0xe646cc40758b66 0x44cc881680ef 0x37423b80ae80f3) (w 0x4f427080d303a2 0xbc14b800d0472 0xfb415f8369016e 0x87419784c10986)) (q (w 0x413b83af0bba 0x19243b984d0801b 0xbe417e834517ea 0xa3c12687eb05ae) (w 0x1a40828235009a 0xebc2db83e508d2 0x433d81a504ee 0x4f403682ee805f))) (q (q (w 0x1b401788f480db 0x11a424485b707ca 0x205c0008277075e 0x5403c800d0c5e) (w 0x2dc19d402f8002 0xb5c4e182fd0f26 0x8d4147824d0fee 0xd5c1f2806d00d2)) (q (w 0x205c0d284891066 0x34317802f0cca 0xebc234827700f2 0x1ed2006c001002a) (w 0x23d2017c00100ee 0x1de000862f0b0e 0x16e115805b055d 0xbcc03ccc310495)))) (q (q (q (w 0xcb44b886550bfe 0x42ee8469039e 0x189c554879a80f7 0x1fe293867700fb) (w 0x1484293807d0a95 0x1ec47081ff033a 0x1de006807711ea 0x184152871f1385)) (q (w 0x1d140cf803280f7 0xb2c16c830b027a 0x150c23482ff002e 0xce00081b101b2) (w 0x24644928af50615 0xd141df87510ea6 0xc940ce83930066 0x189c36b40338002))) (q (q (w 0xe4c47c894d0ea2 0x20e419807d86ae 0x121461b40858066 0x92c09884bb0412) (w 0x6c4043814b01fa 0x424f8505016a 0x141c00b813d0106 0x7bc0f982f505e6)) (q (w 0x16cc03d87f7010a 0x18bc20688e103fe 0x3403b8665064a 0xafc03c40178002) (w 0x1d5c1df40778bfe 0x8ac0ce83930e42 0x4cc072804f068a 0x7cc2f48507027a))))) (q (q (q (q (w 0x36401981b103b2 0x1fdc2c388f508d2 0x16cc041800100f6 0x23d420688e103fe) (w 0x3400b862f0b0e 0x6c42f440338002 0x7fc2d9807b0fee 0x55409e81cf11c2)) (q (w 0xdf40e383dd03e6 0x42ee80d9041a 0x23d40ff807e80f3 0x403c8833064a) (w 0xcb432a807680f3 0x177403c88e1039e 0x3423480170066 0x3640b88cd0002))) (q (q (w 0x5e40b80271141 0xafa006c001001a 0x1b426080690752 0x122413b8971043a) (w 0xce00083af08d2 0x4309864b06f1 0x5c742800c80ef 0x117c140400d8002)) (q (w 0x254199840f03fe 0x10d450d83bf1836 0x5e3dc81ad072a 0x5a203ccbbf0b15) (w 0x44bd8925155a 0xbdc2608a9880f7 0x246413e89b480ff 0xf0437c893117fa)))) (q (q (q (w 0xe4c05682011762 0x152c40f845d01da 0x20e47381ad1b96 0xd1403d862718e5) (w 0x338c02987b3021a 0x1d6c3a68703124a 0x6b4041879b0f26 0x14e0008277075e)) (q (w 0xa14041c39d05ed 0x9dc1d7846904a6 0x9bc47a40858002 0x23cc4668087864a) (w 0x2144508053049e 0x11a403f40538002 0x239c075407f8002 0x22e006802300a6))) (q (q (w 0x5a043c001010d 0x1c0448c89470eb2 0x372c03c8c4d0df2 0x5e0d6854b091e) (w 0x93c47980871199 0x102203cc00d0116 0x11f41ba87f703de 0x153c287851b119a)) (q (w 0x1d3c47a81970a96 0x10b400088a104a6 0x1e4006802300a6 0x23cc19288cc80a7) (w 0x17a03cc001049e 0xe4412c80e717da 0x13c42d181150236 0xcec22787530df6)))))) (q (q (q (q (q (w 0x9bc47a807906ae 0x12c47940878342 0xebc2b088e08097 0x433681c903b2) (w 0x21c45081a10096 0x14c4198109190a 0x2332025c023001a 0x1a445f38d010f86)) (q (w 0x10c1f288e10052 0x112411a82390b6e 0xebc13b81cb050a 0x2564210408b8002) (w 0x1bec22e897b094e 0x2fb403187cb1202 0x239c02588f50116 0x321404388a10342))) (q (q (w 0x3402988330212 0x21bc080400d8046 0x96c2bc404b822a 0x14e00084690afa) (w 0x4317803b02b5 0x282c4bd86d2810f 0x1f741f681ff0ea6 0x201c40d87fd0f2e)) (q (w 0xd141be857b1022 0x177410785690956 0x642e088af064a 0x21c31780010cc2) (w 0x4006824f002a 0x2afc73b8012810f 0x1834050849319a6 0x4006831f0b82)))) (q (q (q (w 0x12ac2c388068027 0x170455f80150cc2 0x40438013001a 0xbfc3a28dc08117) (w 0x14e000846900a6 0x1d34392805b1711 0x1e6c39280550eb6 0x7fc01b829f07ea)) (q (w 0xde1aa83490b66 0x42348bf500a5 0x1e4c312807a80a7 0x1dc202aca1512fa) (w 0x1b0421085f11a5e 0xd402a850f0a3e 0x15bc17f80b701ba 0x76402986430c96))) (q (q (w 0x204c2348345006e 0xe4c0ce85b303fe 0x3ec05240358002 0x246400f833b07d2) (w 0xd41df87510ea6 0x201c408819d0726 0x1ff200fc1590002 0x201c0ff801f00fa)) (q (w 0x1974669855d0076 0x4c408808b1036 0x3400c80230b82 0xf9a009c001010e) (w 0x19a00fc00106ce 0xd6127801b0cc2 0x2e9c3cd87250071 0x39c0788c61002e))))) (q (q (q (q (w 0x7fc2d9814f15a6 0x27ac03188e311d6 0xde0008395035a 0x1d644188985002d) (w 0xd1420d83bf0182 0xe5401b88af06fa 0x403181ad0032 0xde1f68ba6802f)) (q (w 0x15a41be857b1ce6 0x42447b88af0bba 0x2c2a01cc0010b82 0x5c01c83251c2a) (w 0x6b4127801b00c6 0x228a00bc001006a 0x1984255801709de 0x42e0824f0036))) (q (q (w 0x5e00680130046 0x19ec577834500fd 0x316c05b82c88037 0x6b410083931792) (w 0xbc400d88ef0002 0x170423483af0076 0x81a01ac001035a 0x6b40758b0b03fe)) (q (w 0x335a01ac03500c6 0x416084ab0cc2 0x1fc1a286b68073 0xec17888a50cf6) (w 0x170401c8469075e 0x42a1800d0212 0x264c028842080a7 0x1a6421987d50e06)))) (q (q (q (w 0x95438a82d480a3 0x24643908a6f1bce 0x1f6c37c86ff018a 0x18c0768aed0096) (w 0x65c00085b303fe 0xd444e889b00a6 0xe400b80190046 0x3400981090b82)) (q (w 0x11a4041400d8a86 0xebc01d80450002 0x2ac0bc40138002 0x44cc8032802f) (w 0x82c24080068067 0x34019880f007a 0x417e40078002 0xd600082c08067))) (q (q (w 0xb62022c00106d9 0x4234404b8002 0x15600082d680a7 0x7ca02dc00103dd) (w 0x41be407d8002 0x20e00084be80ff 0x13ca043c00109cd 0x4294408b8002)) (q (w 0x24600081e0811b 0x16ea049c0010b6d 0x406f40978002 0x27e000862e8137) (w 0x1952050c0010955 0x418f40a58002 0x2a600080d8814f 0x193a055c00104a5)))))))) (q (q (q (q (q (q (w 0x411340ad8002 0x2c60008568815f 0xeba01dc0010075 0x401340b38002) (w 0x2d60008998804f 0x122205ec0010509 0x41b840bf8002 0x316000832e8183)) (q (w 0xde2063c0010649 0x411940c98002 0x1e003809e8003 0x203c065c20f11b1) (w 0x27c006808d110a 0x6fc246818c819b 0x382067c4d5041e 0xd145e58d1f07ee))) (q (q (w 0xc2c1dd80e30c56 0x24644f487570622 0x184116871b0e42 0x63c06787f7054a) (w 0x236426a88330b66 0x83c06681ff072a 0x27c006824f06c6 0xd8c10788a1000e)) (q (w 0x203a003c24f004e 0x27c00680070a12 0x83c06388f4800f 0x206a063c24f06c6) (w 0x31c407896b06be 0x1c04f800d00a6 0x10416288d8800f 0x2fd43248b36818f)))) (q (q (q (w 0x13426a8b470126 0x1b4034809d0092 0x2cc05a8053017e 0x1244a780148093) (w 0x15401980b7018e 0x1b40348235049a 0x3402980b5017e 0xce13b80b30b06)) (q (w 0xbe4bd8925005d 0x12601d809300cd 0x2cc13b8033102e 0x3406580408067) (w 0x4d408880308083 0x66423940318152 0x2b407e80a2809b 0xc4283807d0102))) (q (q (w 0x8605480530042 0x5c448383451469 0x23c2648e330a1e 0x3f414d84710132) (w 0x3240a481350496 0x12c04581030426 0x1fdc24680210016 0x1abc26a83ad009a)) (q (w 0x83c45083950cf6 0x2e05481b5004e 0x17c400583311065 0x7fc2c1867b0ae2) (w 0x83c2d980271142 0x1841ab8a0e8017 0x20cc1c482a50346 0x14d4039817b0fee))))) (q (q (q (q (w 0x16cc00588f517de 0x160c10784d51142 0x2e01381ff0d26 0x306c3a289250cfd) (w 0x7fc0354021812a 0x2c03a80148063 0x1e00380330082 0x203a005c0a70d4d)) (q (w 0x106006800709f2 0x1c02080751019 0x6446c40078066 0xce003800d11a6) (w 0x29404d85ff0495 0x19441e88e10083 0x27c12785dd02f2 0x4f4283849a809b))) (q (q (w 0x2d4c21140558cce 0x6d42da84d500fa 0x127c13f406185b6 0x18402a804b0116) (w 0xcc441981b50152 0x16d4333802d11ea 0x135447088a10ae6 0x9c3498053107a)) (q (w 0x16d4016836a804f 0x9c00a800b11c2 0x2e0198007009a 0x169c6c28a950475) (w 0x204400c8816802b 0xda003c0070016 0x1fc2bd8e750252 0x19c45780b100c6)))) (q (q (q (w 0x28444c81090bba 0x2bba005c5c10cc2 0x4c1a28109024e 0x14c01d82f111ba) (w 0x28444c800b11b6 0x2e00685c10cc2 0x29bc1a281d900f5 0x1d2449287210d32)) (q (w 0xef40f440138e8a 0x1c844928aa50eae 0x49c58540278e3a 0x2c0ff80630212) (w 0x1c33080a11132 0x236400c88d30b82 0xff4482400b801a 0x9341ca823903ee))) (q (q (w 0xec178801f11ba 0x234c2e080530166 0x77c41689810032 0x7e006801911a6) (w 0x231400f80391131 0x3446c85c10016 0x2ba005c0070212 0xf4001820b0902)) (q (w 0x20f447982770166 0x30c53e40038016 0x2ff41aa80b900be 0x6545778bc90432) (w 0xc1c0d4401f872a 0x1dbc6d8847f0f9e 0x31436d88f10bb2 0xfb41f883ef18c2)))))) (q (q (w 0x163403784270852 0x7dc10285890b1e 0x1c473800d0046 0x8c180801e801b) (w 0xc005883d11ce 0xc01787df000e 0x1b3a00fc0b304ee 0x2ef45cc85f3001a)) (w 0x24644a387630b42 0xe5400f87510eaa 0x20f400380030cf6 0x38016)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140203236532264),(1,968343745785765928),(2,9408956494008879464489),(3,24),(4,16644751487),(5,224),(7,1013431975707943069),(8,1720506457818898494),(9,94002542327304650108510233),(10,4990062092083231716632053020885033),(11,2072790),(12,2040039),(13,70124486678127783514218528),(14,1071984268623224872),(16,122106119944513271951073318),(17,67),(19,735374166768753725344653459502),(20,70126183868681498664402984),(21,1613965),(24,15237479035874883125289),(26,16711688377),(31,1945613318374981638),(32,129757875986618),(34,12953559213),(35,9076897086833690337467),(36,136904768258088),(40,309521885969904372300069937172),(41,245),(43,1261030437330010117),(44,571992889555730457),(45,1417381),(46,1261030437330010129),(50,2072763),(59,127554959941780),(60,17114792060),(62,1351813),(65,101167016345733),(66,12953296936),(67,1121502422705258644),(68,16980385985),(70,16980385949),(72,160531986292740),(73,135805256794276),(75,1098981675520729235),(80,136905708339393),(82,1892525),(85,12953559197),(86,1098981124422738068),(89,1351720),(93,8707732500884695056524),(94,12953526312),(96,1148541614668775464),(137,3025410157021814226952),(156,1116978479695929377),(158,9798992004),(192,35736275591188),(212,1261043631469543441),(225,117656200593472),(229,12953460776),(239,47833118122009),(241,1108012517094187048),(259,876646),(264,8782597832933994645617940105527321),(280,140204375875623),(282,8560118009300698333224),(284,8560118009300832780328),(293,12483674284),(294,12483698728),(315,1908776),(317,869299194304897169),(327,11879456808),(341,11216408561937858002960),(342,1116998273120534569),(350,1117016417613045964),(353,123708817023016),(359,9150287705673214173209),(360,572013783364026409),(365,15503909071),(369,47831507509273),(393,136349642924065),(397,2398355973651537510408),(403,140202431144111),(434,119860593524838),(442,1148539965200146604),(487,1148541614735728785),(523,138004548583588),(528,1531282152656896006),(646,1071984268623224977),(696,38387896273771601955659817),(747,134155922415812),(778,1117016417478754461),(779,163285999861785),(871,170432825442329),(896,3514649),(897,3547417),(906,3252517),(912,3481897),(916,423386198091046937),(955,134156258173092),(958,9076897086833086128283),(1015,16913186940),(1054,16711950551),(1115,1860034479557951510),(1164,3383607),(1213,3416405),(1216,56630687637529),(1281,1860038328989499417),(1283,1396185707835703334),(1297,1823994134646661126),(1324,3514711),(1326,572025876515127325),(1333,7564052382712339865754),(1335,1333122117302255641),(1343,1261089810957910024),(1380,1396172513494769689),(1385,2287567419519688425480),(1399,572025876515356704),(1406,1040471),(1413,292754868647698440),(1417,10920940892388331929625),(1452,869295894897680544),(1462,126458199326803),(1468,999917878962077875),(1482,3468379712770348843016),(1502,170428463259667),(1508,34087008149524),(1526,1261030437799796756),(1551,257511175503540295367743766536),(1558,1540287703248683030),(1564,571978045544669192),(1566,126457864577158),(1602,136349912072213),(1655,11474370266987869519910),(1712,136905774579814),(1727,1540300897388216345),(1730,9076870068535266394247),(1746,1261055728781959193),(1806,3911115115426409390098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2579618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x36419813914b9 0x93412583270181 0x2cc0298077015a 0x2dc5e4401f84ee) (w 0x424189801f0726 0x4e40c0401f907a 0xc47a801f190a 0x2c41e80070212)) (q (w 0x177c02383648007 0x199c0f187770496 0x23842b980a505b6 0xc00fc0b300a6) (w 0x1082001c00b107a 0x25ec01880f107f6 0x16cc37d86f915a6 0x321409c8bed00c6))) (q (q (w 0x7fc47388f3011a 0xb61ca8109107a 0x23cc2ee80650081 0xb641e802d11c2) (w 0x20f4016807911e9 0x844511803e805b 0x2b4c150802101e2 0x860318395183e)) (q (w 0x14401383b91625 0x281c085862d05a6 0x9e33d83950622 0x1c00181ff00b1) (w 0x1f9c0088d84805f 0x1f404b8211027a 0x2bbc00d834506aa 0xc4c2b9839500a6)))) (q (q (q (w 0xbc47085b50cce 0x20f415688e7001a 0xc01681090766 0x2c2a006c0070016) (w 0x8c403181090626 0x20f4001800d11ea 0x1fba001c0070016 0x2cc024400d802e)) (q (w 0xc004801184ee 0x4c0138020802f 0x16cc2b885f50be6 0x7fc33d80231192) (w 0x4e0038981000e 0x17040098afd118d 0x3400b80090032 0xf3c06040098006))) (q (q (w 0x1c0c0d487f7051e 0x23844198c2d0f0e 0x3cc249800103be 0x600888cd11ea) (w 0x233447a89810009 0xe4c076831a800b 0x64463806303fe 0x2ef470e84a4801b)) (q (w 0x14944bd8919116e 0xe4c39486fb0df2 0x26041038b6d1b4a 0x1400c800d01e6) (w 0x1c00180090002 0xa5411c40018016 0x2f40e5801d0052 0x2de401280828007))))) (q (q (q (q (w 0x123461e80710ac6 0xaf4001804316b2 0x160c11c82350052 0x7c05e81cb0586) (w 0x42405982771142 0x2c41e8001000e 0xec439a82aa8007 0x95413d80ad0e2a)) (q (w 0x2ac53f81d90122 0x1fdc537822d00ae 0x64c39087011066 0x30e43a4874b0316) (w 0x1abc02980ed0d9e 0x22842d981ff00c6 0x2c41e80070002 0x12f43be40098006))) (q (q (w 0x175c007856d14d6 0x92c0238365090e 0x6ec30a80150bfe 0x2942b980530156) (w 0x238433382db0b6a 0xb3c419400d907a 0xc0848009001a 0x20f400088a1000e)) (q (w 0x33bc56440098016 0x1b1436083890be2 0x15fc20b85b30ade 0x11405d88e10056) (w 0xdd402d80a50bc2 0x23d433282310a6a 0x20f400188a10012 0x4005800700a6)))) (q (q (q (w 0x124c16880108007 0x44a004c8a1112e 0x3214249804f0316 0x233407f82351066) (w 0x4405e81cb010a 0x3608480b304ee 0x29ba007c9811199 0x28404981d90c2e)) (q (w 0x7fc00785c1006a 0x40018009001a 0x644504009800e 0x1234286400f9136) (w 0x17435e87f70be2 0x280c52c86f90fca 0x3cc1d2852b1afe 0x233447084930b6a))) (q (q (w 0x4e04487ef0cf6 0x2ac5ca80b7010d 0xb8c079882f0a56 0x284463864100c6) (w 0x3400980190b82 0x40018009001e 0x42004c0070016 0x460e188a11302)) (q (w 0x1c00889810019 0xc00080090386 0x17046b080a08023 0x44007800d000a) (w 0x1c00080030012 0x16 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h27 h28 h36 h42 h44 h46 h58 h59 h60 h64 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2579618 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u36 Z1775 36),(R u120 Z2840 120)⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨(R u27 Z532 27),Z1340,Z2371,Z3437⟩,⟨(R u15 Z747 15),Z1547,(R u114 Z2593 114),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1002,(R u36 Z1834 36),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z404,(R Z4076 u60 60),Z404,Z404⟩,Z1193,(R u121 Z2109 121),Z3204⟩,⟨Z599,Z1437,(R u15 Z2392 15),Z3512⟩,⟨Z790,(R u27 (R u15 Z1570 15) 27),Z2636,Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3987,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1041,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R u42 Z472 42),Z4101,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1225,Z2201,(R Z3258 u128 128)⟩,⟨(R u15 Z619 15),(R u85 Z1493 85),(R Z2434 u79 79),Z3570⟩,⟨Z822,(R (R Z1631 u28 28) u64 64),(R u120 (R u114 Z2684 114) 120),Z3835⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4013,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨⟨(R Z510 u106 106),(R Z4151 u60 60),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1293,Z2276,Z3333⟩,⟨(R Z697 u46 46),Z1527,Z2476,Z3653⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1677 1) 37),(R u120 (R u114 Z2792 114) 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,Z1809,Z2850⟩,⟨⟨Z291,Z4043,Z291,Z291⟩,(R u21 Z1145 21),Z2052,(R u121 Z3138 121)⟩,⟨Z565,(R u27 Z1358 27),(R Z2378 u106 106),Z3456⟩,⟨Z777,Z1553,Z2601,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1012,(R (R u36 Z1843 36) u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z415 1),Z4084,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1205 u56 56),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3208 u128 128)⟩,⟨Z604,(R Z1441 u91 91),(R u15 Z2400 15),Z3519⟩,⟨Z794,Z1588,Z2643,Z3791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R u42 Z477 42),Z4127,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1229,Z2218,(R Z3262 u128 128)⟩,⟨Z650,Z1504,(R (R Z2457 u44 44) u46 46),Z3577⟩,⟨(R u21 (R u1 Z836 1) 21),Z1637,(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z3094⟩,⟨⟨Z516,(R Z4157 u60 60),Z516,Z516⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3341⟩,⟨Z718,Z1533,(R Z2485 u128 128),Z3665⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1703 65) 101),(R u114 Z2796 114),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3933,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z983 u91 91),(R Z1814 u100 100),(R u120 Z2889 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4049,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1166 85),Z2064,Z3155⟩,⟨(R Z586 u28 28),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2383,Z3467⟩,⟨(R u15 Z781 15),(R u27 Z1558 27),(R Z2615 u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R u101 Z1890 101),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z2188,Z3227⟩,⟨Z611,(R u21 Z1455 21),Z2411,Z3545⟩,⟨Z814,(R (R Z1605 u79 79) u91 91),Z2647,Z3816⟩⟩,⟨⟨⟨Z149,Z4000,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u121 Z2973 121)⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,(R u57 Z1245 57),Z2222,Z3319⟩,⟨(R (R Z666 u69 69) u79 79),Z1512,Z2462,Z3614⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4024,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R Z3101 u128 128)⟩,⟨⟨(R u27 Z520 27),Z4161,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1322,(R u101 Z2320 101),Z3403⟩,⟨Z723,Z1539,(R Z2511 u50 50),Z3707⟩,⟨(R u114 Z928 114),(R u42 (R u36 Z1727 36) 42),Z2806,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u36 Z1824 36),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z380,Z4070,Z380,Z380⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨(R (R Z590 u28 28) u44 44),Z1433,Z2388,Z3505⟩,⟨(R u15 Z785 15),Z1562,(R Z2620 u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3981,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u101 Z1895 101),(R u121 Z2934 121)⟩,⟨⟨(R u42 Z463 42),(R Z4097 u60 60),(R u42 Z463 42),(R u42 Z463 42)⟩,(R u120 Z1221 120),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨Z615,(R u85 Z1482 85),Z2420,Z3564⟩,⟨Z818,Z1620,(R u114 Z2677 114),Z3824⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4007,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1079 21),(R u101 Z1941 101),(R u121 Z2979 121)⟩,⟨⟨Z497,(R Z4138 u60 60),Z497,Z497⟩,(R u121 Z1271 121),Z2268,Z3325⟩,⟨Z671,Z1517,Z2468,Z3618⟩,⟨Z883,(R Z1658 u128 128),Z2753,Z3879⟩⟩,⟨⟨⟨Z258,(R Z4031 u60 60),Z258,Z258⟩,Z1129,(R u36 Z2016 36),Z3105⟩,⟨(R u27 Z528 27),Z1336,Z2359,Z3432⟩,⟨(R u15 Z734 15),Z1543,(R u114 Z2589 114),Z3713⟩,⟨(R u27 Z941 27),(R u36 Z1770 36),(R Z2830 u56 56),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),Z1782,(R u120 Z2841 120)⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,(R u21 Z1140 21),Z2046,(R u57 Z3118 57)⟩,⟨Z542,(R u27 Z1352 27),Z2375,Z3439⟩,⟨(R u15 Z748 15),Z1548,Z2594,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3944,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1005,(R (R u36 Z1839 36) u44 44),(R u57 Z2923 57)⟩,⟨⟨Z405,Z4077,Z405,Z405⟩,Z1194,(R Z2112 u106 106),(R Z3205 u128 128)⟩,⟨Z600,Z1438,Z2394,Z3514⟩,⟨Z791,(R u27 Z1571 27),Z2639,Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4102,Z473,Z473⟩,(R u120 Z1226 120),Z2205,(R Z3259 u128 128)⟩,⟨(R u15 Z621 15),Z1496,Z2435,Z3572⟩,⟨Z823,(R (R Z1632 u28 28) u64 64),(R u120 (R u114 Z2686 114) 120),Z3840⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4014,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1086 21),(R u37 Z1972 37),(R u121 Z3036 121)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1294,(R u37 Z2287 37),Z3335⟩,⟨Z698,Z1529,Z2479,Z3654⟩,⟨Z920,(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1810,Z2851⟩,⟨⟨(R Z298 u69 69),Z4044,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R u121 Z3143 121)⟩,⟨Z566,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2380 u106 106),Z3458⟩,⟨(R u15 Z778 15),(R u27 Z1554 27),Z2604,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),(R (R u36 Z1844 36) u44 44),(R u57 Z2927 57)⟩,⟨⟨Z429,Z4085,Z429,Z429⟩,(R Z1206 u56 56),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3209⟩,⟨Z605,(R Z1444 u91 91),(R u15 Z2401 15),Z3521⟩,⟨Z795,(R (R Z1600 u79 79) u91 91),Z2644,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨(R u42 Z478 42),Z4128,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1235,Z2219,Z3263⟩,⟨Z651,Z1506,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3578⟩,⟨(R u21 (R u1 Z842 1) 21),Z1638,(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨Z178,Z4019,Z178,Z178⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z3098⟩,⟨⟨(R u15 Z517 15),Z4158,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1313 u58 58),(R u101 Z2310 101),Z3352⟩,⟨Z719,Z1536,(R Z2486 u128 128),Z3668⟩,⟨(R u114 Z925 114),(R u101 (R u65 Z1704 65) 101),(R u114 Z2797 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z986 u91 91),(R u36 Z1819 36),(R u120 Z2892 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4065,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1167 85),(R u57 (R u42 Z2067 42) 57),Z3158⟩,⟨(R Z587 u44 44),(R (R u27 Z1367 27) u59 59),Z2385,Z3488⟩,⟨(R u15 Z782 15),(R u27 (R u15 Z1559 15) 27),(R Z2616 u59 59),Z3759⟩⟩,⟨⟨⟨Z87,(R Z3958 u60 60),Z87,Z87⟩,Z1020,(R u101 Z1891 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1217 120),(R (R Z2191 u44 44) u59 59),Z3231⟩,⟨Z612,(R u21 Z1456 21),Z2413,Z3546⟩,⟨Z815,Z1606,(R u36 Z2657 36),Z3817⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4003,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1076,(R u101 Z1937 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,(R u57 (R u27 Z1248 27) 57),Z2255,Z3320⟩,⟨(R (R Z668 u69 69) u79 79),Z1513,Z2463,Z3615⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4025,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z3102⟩,⟨⟨(R u27 Z522 27),(R Z4165 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1325,(R u101 Z2322 101),Z3410⟩,⟨(R u15 Z725 15),Z1540,(R u121 (R u114 Z2516 114) 121),Z3708⟩,⟨(R u114 Z929 114),(R u114 Z1757 114),Z2823,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,(R u36 Z1825 36),(R u120 Z2908 120)⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,Z1180,(R u57 Z2080 57),(R (R Z3183 u46 46) u58 58)⟩,⟨(R (R Z591 u28 28) u44 44),Z1434,(R u15 Z2389 15),Z3508⟩,⟨(R u15 Z786 15),(R u15 Z1563 15),Z2626,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R u42 Z466 42),(R Z4098 u60 60),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1222,(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨Z616,(R u85 Z1484 85),Z2425,Z3566⟩,⟨Z819,(R Z1627 u28 28),(R u120 Z2678 120),Z3825⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4008,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1080 21),Z1958,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,(R u121 Z1280 121),(R (R Z2270 u100 100) u106 106),Z3327⟩,⟨Z677,Z1518,Z2470,Z3619⟩,⟨Z894,Z1659,(R (R Z2776 u50 50) u56 56),Z3880⟩⟩,⟨⟨⟨Z261,Z4032,Z261,Z261⟩,(R u21 Z1130 21),(R u36 Z2022 36),(R u57 Z3106 57)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1337,Z2365,Z3433⟩,⟨(R u15 Z736 15),Z1544,(R u114 Z2590 114),Z3715⟩,⟨Z943,(R u36 Z1771 36),(R u120 Z2837 120),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),Z1785,(R u120 Z2842 120)⟩,⟨⟨Z287,Z4040,Z287,Z287⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u121 Z3132 121)⟩,⟨Z547,(R u27 Z1353 27),(R Z2376 u106 106),Z3445⟩,⟨(R u15 Z749 15),Z1550,Z2598,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),(R (R u36 Z1840 36) u44 44),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R Z3206 u128 128)⟩,⟨Z601,Z1439,(R u15 Z2395 15),Z3515⟩,⟨Z792,(R u27 (R u15 Z1572 15) 27),Z2641,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R u42 Z474 42),Z4124,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u120 Z1227 120),Z2214,(R Z3260 u128 128)⟩,⟨(R u15 Z622 15),Z1500,Z2444,Z3574⟩,⟨(R Z828 u79 79),Z1633,(R u114 Z2688 114),Z3841⟩⟩,⟨⟨⟨Z162,Z4015,Z162,Z162⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z513 15),Z4153,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1310 u28 28) u58 58),(R Z2299 u46 46),Z3337⟩,⟨Z701,Z1530,(R Z2482 u128 128),Z3656⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z1811,Z2852⟩,⟨⟨Z300,(R Z4047 u60 60),Z300,Z300⟩,(R u85 Z1157 85),(R u120 Z2057 120),(R u121 Z3144 121)⟩,⟨Z567,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2381 u106 106),Z3463⟩,⟨(R u15 Z779 15),(R u15 Z1556 15),Z2607,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z437 65),Z4086,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R Z3210 u128 128)⟩,⟨Z607,(R Z1445 u91 91),(R u15 Z2402 15),Z3524⟩,⟨Z796,(R (R Z1602 u79 79) u91 91),Z2645,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R u42 Z479 42),(R Z4130 u60 60),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u57 (R u27 Z1239 27) 57),Z2220,Z3317⟩,⟨Z654,Z1507,(R (R Z2460 u44 44) u64 64),Z3579⟩,⟨(R u21 (R u1 Z847 1) 21),Z1644,(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨Z181,Z4020,Z181,Z181⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R Z3099 u128 128)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4159,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3375⟩,⟨Z720,Z1537,(R Z2487 u128 128),Z3670⟩,⟨Z926,Z1712,(R u114 Z2798 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z988 u91 91),(R u36 Z1821 36),(R u120 Z2897 120)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R u85 Z1168 85),(R u57 (R u42 Z2070 42) 57),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨(R (R Z588 u28 28) u44 44),Z1431,(R u15 Z2386 15),Z3491⟩,⟨(R u15 Z783 15),(R u27 Z1560 27),(R Z2618 u59 59),Z3760⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z1026,(R u101 Z1892 101),(R u121 Z2932 121)⟩,⟨⟨Z455,Z4092,Z455,Z455⟩,(R u120 Z1218 120),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨Z613,(R u85 Z1475 85),Z2414,Z3547⟩,⟨Z816,Z1608,(R u120 (R u114 Z2674 114) 120),Z3820⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4004,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z2976 121)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u57 (R u27 Z1251 27) 57),Z2256,Z3321⟩,⟨(R Z669 u69 69),Z1515,Z2465,Z3616⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4027,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1112 85),Z2009,(R Z3103 u128 128)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R Z4166 u60 60),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1328,Z2325,Z3412⟩,⟨(R u15 Z727 15),Z1541,(R u114 Z2580 114),Z3710⟩,⟨Z930,(R (R Z1760 u100 100) u106 106),Z2824,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,Z993,(R u36 Z1830 36),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,Z1182,(R u121 Z2102 121),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z593,Z1435,Z2390,Z3509⟩,⟨(R u15 Z787 15),(R u27 (R u15 Z1565 15) 27),Z2627,Z3769⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨(R u42 Z469 42),Z4099,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u120 Z1223 120),Z2197,(R Z3237 u59 59)⟩,⟨Z617,(R u85 Z1487 85),(R Z2430 u79 79),Z3568⟩,⟨Z820,(R (R Z1628 u28 28) u64 64),(R u120 Z2680 120),Z3830⟩⟩,⟨⟨⟨Z158,(R Z4011 u60 60),Z158,Z158⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z3026 121)⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,(R Z1282 u91 91),(R (R Z2271 u100 100) u106 106),Z3328⟩,⟨(R Z694 u46 46),Z1519,Z2472,Z3620⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R u120 (R u114 Z2790 114) 120),Z3881⟩⟩,⟨⟨⟨Z262,Z4033,Z262,Z262⟩,(R u21 Z1131 21),(R u36 Z2029 36),(R u57 Z3111 57)⟩,⟨(R u15 Z530 15),Z1338,Z2369,Z3434⟩,⟨(R u15 Z743 15),Z1545,(R u114 Z2591 114),Z3716⟩,⟨(R u27 Z944 27),(R u36 Z1773 36),(R u120 Z2838 120),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,Z1808,Z2849⟩,⟨⟨Z288,Z4041,Z288,Z288⟩,(R u21 Z1144 21),(R u120 Z2051 120),(R u121 Z3137 121)⟩,⟨(R (R Z559 u79 79) u91 91),(R u27 Z1355 27),(R Z2377 u106 106),Z3454⟩,⟨(R u15 Z750 15),Z1551,Z2600,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u28 28),(R (R u36 Z1842 36) u44 44),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z411 1),Z4083,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1204 u56 56),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3207 u128 128)⟩,⟨Z602,Z1440,Z2399,Z3517⟩,⟨Z793,Z1583,Z2642,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u37 Z1912 37),(R u121 Z2941 121)⟩,⟨⟨(R u42 Z475 42),Z4126,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u120 Z1228 120),Z2217,(R Z3261 u128 128)⟩,⟨(R Z643 u5 5),Z1501,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3575⟩,⟨Z830,Z1635,(R u120 Z2691 120),Z3854⟩⟩,⟨⟨⟨Z172,Z4016,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨⟨(R u27 Z515 27),(R Z4156 u60 60),(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),Z3339⟩,⟨Z707,Z1532,(R Z2484 u128 128),Z3663⟩,⟨Z923,(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R Z1813 u100 100),Z2858⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R u85 Z1159 85),(R Z2059 u100 100),(R u121 Z3150 121)⟩,⟨Z576,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2382,Z3465⟩,⟨(R u15 Z780 15),Z1557,Z2613,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4089,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1215 120),Z2170,Z3211⟩,⟨Z610,(R u21 Z1449 21),Z2409,Z3525⟩,⟨Z797,(R (R Z1604 u79 79) u91 91),Z2646,Z3813⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,(R u85 Z1068 85),(R u101 Z1935 101),(R u121 Z2945 121)⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,(R u57 Z1242 57),Z2221,Z3318⟩,⟨(R (R Z665 u69 69) u79 79),Z1511,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3598⟩,⟨(R u21 (R u1 Z849 1) 21),Z1646,(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨Z184,Z4021,Z184,Z184⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R Z3100 u128 128)⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1316,(R u101 Z2317 101),Z3395⟩,⟨Z721,Z1538,Z2488,Z3696⟩,⟨(R u114 Z927 114),(R u42 (R u36 Z1723 36) 42),Z2799,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3937 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u36 Z1822 36),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z378,Z4069,Z378,Z378⟩,(R u85 Z1169 85),(R u57 (R u42 Z2074 42) 57),(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R Z589 u28 28) u44 44),Z1432,Z2387,Z3495⟩,⟨(R u15 Z784 15),(R u15 Z1561 15),(R Z2619 u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u101 Z1894 101),(R u121 Z2933 121)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1219,(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨Z614,(R u85 Z1481 85),Z2416,Z3563⟩,⟨Z817,Z1609,(R u114 Z2675 114),Z3821⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z496,Z4136,Z496,Z496⟩,(R u121 Z1268 121),Z2259,Z3322⟩,⟨(R (R Z670 u69 69) u79 79),Z1516,Z2466,Z3617⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),(R u101 (R u85 Z2746 85) 101),Z3878⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,Z1128,Z2011,(R Z3104 u128 128)⟩,⟨⟨(R u15 Z525 15),Z4167,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1335,Z2358,Z3415⟩,⟨(R u15 Z730 15),Z1542,(R u114 Z2588 114),Z3712⟩,⟨Z936,Z1765,(R Z2829 u56 56),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3942,(R u1 Z44 1),(R u1 Z44 1)⟩,Z996,(R u36 Z1831 36),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,Z1187,(R u121 Z2106 121),Z3194⟩,⟨Z597,Z1436,(R u15 Z2391 15),Z3510⟩,⟨Z789,(R u27 Z1566 27),Z2630,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1040,Z1905,(R u121 Z2937 121)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,(R u120 Z1224 120),Z2198,Z3251⟩,⟨Z618,(R u85 Z1490 85),(R Z2432 u79 79),Z3569⟩,⟨Z821,(R (R Z1629 u28 28) u64 64),Z2682,Z3833⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4012 u60 60),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨⟨(R Z507 u106 106),Z4148,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1288,(R (R Z2273 u100 100) u106 106),Z3331⟩,⟨(R Z696 u46 46),Z1524,Z2474,Z3652⟩,⟨(R Z906 u50 50),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2791 114) 120),Z3882⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1132 21),(R Z2035 u56 56),(R u57 Z3112 57)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1339,Z2370,Z3436⟩,⟨(R u15 Z744 15),Z1546,(R u114 Z2592 114),Z3718⟩,⟨(R u27 Z945 27),(R u36 Z1774 36),(R u120 Z2839 120),Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
