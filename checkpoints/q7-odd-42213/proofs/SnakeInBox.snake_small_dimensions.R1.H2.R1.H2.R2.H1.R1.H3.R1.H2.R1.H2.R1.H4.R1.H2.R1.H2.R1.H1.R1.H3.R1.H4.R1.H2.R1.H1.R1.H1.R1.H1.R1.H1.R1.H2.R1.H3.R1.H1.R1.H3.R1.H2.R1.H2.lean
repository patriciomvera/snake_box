import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549069316126) (lf 57349) (lf 57349)) (lf 12684992677) (lf 7449731087) (lf 1657386792662171728)) (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 12617996332616565440534) (lf 141303956119745)) (node (node (lf 963857191810515078) (lf 16644964464) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115557138605) (lf 1826911) (lf 3375413)) (node (lf 29140078338053) (lf 125908377247941) (lf 15504007367) (lf 3359079))) (node (node (node (lf 4630585349) (lf 15033720928) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 1597547) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416508055) (lf 16711885015) (lf 3514795)) (node (lf 119859250970779) (lf 12953575583) (lf 123710025195735) (lf 3522881)) (node (lf 56628003282983) (lf 14564253893) (lf 2039977) (lf 3482023))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 5839167571) (lf 2072701)) (node (node (lf 3556941843) (lf 123159664394326) (lf 3556941843) (lf 3556941843)) (lf 136902151184565) (lf 16846151899) (lf 3522841)) (node (lf 10551960982613777399822) (lf 106115691389105) (lf 193520556818512) (lf 3178833)) (node (lf 26940786647049) (lf 1695939) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 1531274456545656852) (lf 1153060609606779068)) (node (node (lf 116560313360530) (lf 15301697636) (lf 116560313360530) (lf 116560313360530)) (lf 4094124085) (lf 68725718556749) (lf 3375401)) (node (lf 123158188531870) (lf 581699) (lf 55531981545509) (lf 3277149)) (node (lf 1925295) (lf 14832771277) (lf 62129856897103) (lf 10603487262)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 16040714439) (lf 1657386792527724592)) (node (node (lf 43432789811215) (lf 16644571200) (lf 43432789811215) (lf 43432789811215)) (lf 1387141674136125476) (lf 118211661586583) (lf 1157561459784024256)) (node (lf 18790662164) (lf 864795044787683500) (lf 53332690001999) (lf 3506485)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 1974503) (lf 3506535))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 132506252353743) (lf 137454121795762)) (node (node (lf 1204243) (lf 2031811) (lf 1204243) (lf 1204243)) (lf 104465954128038) (lf 16711950553) (lf 3293453)) (node (lf 4093812749) (lf 864796144299262110) (lf 123710025097375) (lf 3293509)) (node (lf 10847144907794593103878) (lf 1630345) (lf 876643) (lf 3391859))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 62126769446953) (lf 5839151123) (lf 1711436586065559612)) (node (node (lf 434197) (lf 15772336214) (lf 434197) (lf 434197)) (lf 8254890043) (lf 53332555817045) (lf 3440925)) (node (lf 122608365609119) (lf 106115557105825) (lf 141302345490593) (lf 3391829)) (node (lf 1333091880732491784) (lf 1925339) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 2751537157) (lf 126455917625396) (lf 2751537157) (lf 2751537157)) (lf 132504104607889) (lf 121510330671253) (lf 210014909087806)) (node (node (lf 5838659603) (lf 138553766936676) (lf 5838659603) (lf 5838659603)) (lf 4362575925) (lf 105181121531399715726983244) (lf 3506473)) (node (lf 417827) (lf 1630403) (lf 1603336999258325028) (lf 3440993)) (node (lf 1417261) (lf 15906611405) (lf 7449927759) (lf 105563719991326)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 1712209) (lf 1007699)) (node (node (lf 113810124972175) (lf 14362001475) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136010772) (lf 972895731106496662) (lf 3227907)) (node (lf 1269787) (lf 4362592303) (lf 53332689936415) (lf 3309887)) (node (lf 99517145063557) (lf 12027736546106338197510) (lf 16712081637) (lf 3309933))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 132506252353741) (lf 1024123)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 104465551376534) (lf 8255152219) (lf 3522835)) (node (lf 1279072873453092876) (lf 1441187619047702576) (lf 1008928926708908190) (lf 3293511)) (node (lf 11745419399) (lf 647245) (lf 1925347) (lf 3187075))) (node (node (node (lf 10134560903) (lf 11275165736) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 14698602707) (lf 141304224768221)) (node (node (lf 5704687637) (lf 125359358771296) (lf 5704687637) (lf 5704687637)) (lf 12685107379) (lf 6241869909) (lf 3522847)) (node (lf 8191210140627843104918) (lf 141300197695649) (lf 9445746397716005191840) (lf 3539285)) (node (lf 876603) (lf 6241787981) (lf 132507057627309) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 16644472884) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 990909030104334484) (lf 141304224751857)) (node (node (lf 10256777031044682629126) (lf 16644882534) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8389140541) (lf 123709890928845) (lf 3244331)) (node (lf 1466531) (lf 55531042086981) (lf 130307497435301) (lf 3539297)) (node (lf 4094009381) (lf 1695823) (lf 131407143362735) (lf 117658348077086)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 53331750395921) (lf 679987)) (node (node (lf 44533509398541) (lf 15301640259) (lf 44533509398541) (lf 44533509398541)) (lf 846777897163571348) (lf 14564384981) (lf 3326211)) (node (lf 10404369013426501148690) (lf 11732417495893935505438) (lf 6376087583) (lf 3408193)) (node (lf 8412490009117514285188) (lf 14430036103) (lf 1876137) (lf 3375473))) (node (node (node (lf 13221798021) (lf 2031779) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 16174948497) (lf 1007675)) (node (node (lf 10403111059) (lf 15772319828) (lf 10403111059) (lf 10403111059)) (lf 12953526441) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 1302559) (lf 175926223011888) (lf 1585320401457348688) (lf 3244363)) (node (lf 1384489) (lf 1695949) (lf 62129722662989) (lf 3416479))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 1531274456545771588) (lf 141304224522429)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 6510321749) (lf 3326245)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 6913040483) (lf 3473751)) (node (lf 1532077) (lf 7315497029) (lf 8855504637150434525356) (lf 123154966773776))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 1540282755446358086) (lf 141304224686273)) (node (node (lf 10671546503) (lf 2031723) (lf 10671546503) (lf 10671546503)) (lf 8389107757) (lf 1008927827197329612) (lf 3522863)) (node (lf 55528357437477) (lf 14295867589) (lf 1612349146651181126) (lf 3424613)) (node (lf 90673421238059478307602444) (lf 6375989319) (lf 1974385) (lf 10604077086))))) (node (node (node (node (node (lf 155653) (lf 11274616867) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 112709673787525) (lf 12885778496) (lf 112709673787525) (lf 112709673787525)) (lf 33538661834789) (lf 122610110882003) (lf 141303419248833)) (node (node (lf 1543675913) (lf 138554572243056) (lf 1543675913) (lf 1543675913)) (lf 139101174472885) (lf 53332690034775) (lf 3391797)) (node (lf 55528894341157) (lf 125907840311429) (lf 1071983720075411622) (lf 3408231))) (node (node (node (lf 2483134469) (lf 15301640227) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 16107044931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819259543) (lf 15101272277) (lf 3547567)) (node (lf 119859250946194) (lf 106115691307167) (lf 123710025195679) (lf 3547567)) (node (lf 56627600613383) (lf 1630405) (lf 1117024664420122792) (lf 3506545))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 6107603027) (lf 68727732019293)) (node (node (lf 5704425491) (lf 125358687682646) (lf 5704425491) (lf 5704425491)) (lf 136901614280873) (lf 14967070875) (lf 3277083)) (node (lf 10551960982613777367054) (lf 106115691323553) (lf 193520556802128) (lf 3211601)) (node (lf 1333091880732508196) (lf 1794255) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 1140924423) (lf 117659824472116) (lf 1140924423) (lf 1140924423)) (lf 132504104607917) (lf 119311307530389) (lf 1153060608667254972)) (node (node (lf 116560313360516) (lf 15772450916) (lf 116560313360516) (lf 116560313360516)) (lf 68723570860085) (lf 6241820749) (lf 3408169)) (node (lf 1335331) (lf 680003) (lf 59930162274341) (lf 3318163)) (node (lf 1532067) (lf 15906513101) (lf 62129856897071) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 12885426211) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 13893165199) (lf 16175194289)) (node (node (lf 87420906365063) (lf 138551351017536) (lf 87420906365063) (lf 87420906365063)) (lf 1387141674136125460) (lf 122609976533143) (lf 3162371)) (node (lf 153933104447496) (lf 1135012671898730668) (lf 6510338135) (lf 3522869)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 16175128745) (lf 3539303))) (node (node (node (lf 9463472261) (lf 876579) (lf 9463472261) (lf 9463472261)) (lf 12819226767) (lf 123709085573265) (lf 17249018041)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 104465954128022) (lf 1794139) (lf 3326221)) (node (lf 6241296397) (lf 1581121) (lf 122610245099679) (lf 3342661)) (node (lf 11745435815) (lf 1777861) (lf 1007723) (lf 3424627))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 14430150867) (lf 14020088513050138345532)) (node (node (lf 696341) (lf 131955757547606) (lf 696341) (lf 696341)) (lf 4228341787) (lf 68725987057755) (lf 3490077)) (node (lf 122606218076311) (lf 141300197728433) (lf 123709890961569) (lf 3424597)) (node (lf 11342766245) (lf 1053962173398220994) (lf 139104396091621) (lf 3473791))) (node (node (node (lf 2751602697) (lf 12080472116) (lf 2751602697) (lf 2751602697)) (lf 7084346957107568115856) (lf 990910679573217476) (lf 210014908956734)) (node (node (lf 2080563207) (lf 15435915366) (lf 2080563207) (lf 2080563207)) (lf 68723839311925) (lf 123709890978005) (lf 3522857)) (node (lf 811043) (lf 1728707) (lf 1603340847750348836) (lf 3473761)) (node (lf 3288703013) (lf 14832738445) (lf 7449927727) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 62128917192783) (lf 1007667)) (node (node (lf 927828394321764486) (lf 14362894422) (lf 927828394321764486) (lf 927828394321764486)) (lf 103916265447573) (lf 999917878962077846) (lf 3252619)) (node (lf 2080595987) (lf 4362592287) (lf 6510338079) (lf 3326271)) (node (lf 125906229469349) (lf 14430101703) (lf 1974501) (lf 3342701))) (node (node (node (lf 11074117765) (lf 16107044899) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 123709085556881) (lf 8389615707)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 12953526453) (lf 6376087635) (lf 3211543)) (node (lf 1279072875734843412) (lf 175926223028284) (lf 1008928926440472734) (lf 3342663)) (node (lf 15503581351) (lf 745549) (lf 2056427) (lf 3219847))) (node (node (node (lf 11208302727) (lf 15771959336) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 14430134419) (lf 141304224768189)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 12685107355) (lf 8389369947) (lf 3178789)) (node (lf 8191210140627843072142) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3359063)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 139104127590605) (lf 98965710602256))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 3557187603) (lf 990910679573102740) (lf 141304224751841)) (node (node (lf 10671546515) (lf 138553901154406) (lf 10671546515) (lf 10671546515)) (lf 4094074925) (lf 139103322218709) (lf 3309867)) (node (lf 1859747) (lf 55531042021381) (lf 1062975421309026468) (lf 3228003)) (node (lf 3020201997) (lf 5436465223) (lf 1080995317913796814) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 62127843418129) (lf 1666398938913718322)) (node (node (lf 10035389090457605750792) (lf 15302418532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 828761849185206420) (lf 136903762043093) (lf 3350935)) (node (lf 102815008776339) (lf 12953575611) (lf 6376054863) (lf 3440961)) (node (lf 8412526037914533249156) (lf 15503777927) (lf 2040049) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 16912449571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 132506252353681) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711688377) (lf 14967087323) (lf 3424537)) (node (lf 52231030431771) (lf 106115691421873) (lf 1585320401457348688) (lf 3260747)) (node (lf 26940786663461) (lf 1679555) (lf 62129722662957) (lf 3441021))) (node (node (node (lf 13355901063) (lf 105565196386356) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 1531274456545771540) (lf 139104127525053)) (node (node (lf 117110136283269) (lf 16644833376) (lf 117110136283269) (lf 117110136283269)) (lf 35738222026805) (lf 68725987057741) (lf 3211559)) (node (lf 123708011454609) (lf 9445602264933327044768) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 1925293) (lf 5167947789) (lf 9298240007368015970476) (lf 125353990062096))) (node (node (node (lf 1140957189) (lf 117660629778496) (lf 1140957189) (lf 1140957189)) (lf 12148170899) (lf 1540282755446358038) (lf 141304224555201)) (node (node (lf 118208171532423) (lf 2031851) (lf 118208171532423) (lf 118208171532423)) (lf 106115557187765) (lf 1135030266232520916) (lf 3309873)) (node (lf 29139809902597) (lf 13758931077) (lf 1612349146651181094) (lf 3457381)) (node (lf 11879686309) (lf 7449731143) (lf 62129856946225) (lf 15771877406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 112161729912964) (lf 15772155968) (lf 112161729912964) (lf 112161729912964)) (lf 33538661720085) (lf 122609976631495) (lf 1157563659344281792)) (node (node (lf 153933104447496) (lf 16913465468) (lf 153933104447496) (lf 153933104447496)) (lf 139101174472877) (lf 6510338139) (lf 3424565)) (node (lf 55528894275589) (lf 125908377182341) (lf 1892581) (lf 3424615))) (node (node (node (lf 4630618117) (lf 15302156388) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 15101206735) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 16107724912) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12013854871) (lf 136904298930389) (lf 3383707)) (node (lf 6241345557) (lf 12819325087) (lf 123710025162959) (lf 3178821)) (node (lf 10846892702916925472774) (lf 1712327) (lf 893035) (lf 3539313))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 3556941843) (lf 126458199326806) (lf 3556941843) (lf 3556941843)) (lf 1116998273120764072) (lf 9224371956933029675162) (lf 3326235)) (node (lf 88521357615255) (lf 141300197744801) (lf 123710025212121) (lf 3293521)) (node (lf 1333088032240467976) (lf 1925327) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 2751537159) (lf 123157382692916) (lf 2751537159) (lf 2751537159)) (lf 132503030833297) (lf 121510330785941) (lf 7449862207)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 8389107771) (lf 8389369941) (lf 3424553)) (node (lf 303139) (lf 811075) (lf 1603340847750594628) (lf 3375457)) (node (lf 1925307) (lf 14832738501) (lf 7584211023) (lf 92369580261406)))) (node (node (node (node (lf 1597573) (lf 12886237248) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 14966972559) (lf 9445818464107209818288)) (node (node (lf 96216999387271) (lf 14227767363) (lf 96216999387271) (lf 96216999387271)) (lf 1387137825643986964) (lf 999917878962176198) (lf 3187075)) (node (lf 18790662152) (lf 1564735) (lf 53332690001951) (lf 3211583)) (node (lf 99517413531813) (lf 56630687883271) (lf 2040039) (lf 3178861))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 15101206733) (lf 140754200232120)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 101167016493206) (lf 6376104027) (lf 3457297)) (node (lf 6241624085) (lf 35738356260913) (lf 122609976598687) (lf 3211591)) (node (lf 11342766215) (lf 14564335753) (lf 1941739) (lf 3252619))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 14698586323) (lf 14020088513050138345532)) (node (node (lf 3556941829) (lf 16644751446) (lf 3556941829) (lf 3556941829)) (lf 8254873627) (lf 6510321755) (lf 3522845)) (node (lf 7010483411371519295630) (lf 141300197728417) (lf 9445746397716005191888) (lf 3473749)) (node (lf 6789194545579406164104) (lf 1679437) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 8855234388183685070992) (lf 990910679573217428) (lf 210014103650366)) (node (node (lf 5838725143) (lf 15772467302) (lf 5838725143) (lf 5838725143)) (lf 4362575917) (lf 139103322218715) (lf 3162411)) (node (lf 1351843) (lf 1859779) (lf 15906676933) (lf 3490145)) (node (lf 4094042157) (lf 15906480269) (lf 110620845065368920025317422) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 53331750412305) (lf 811091)) (node (node (lf 927837191354310790) (lf 15033172035) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716973625493) (lf 999917328870719638) (lf 3260675)) (node (lf 3959676955) (lf 4228341791) (lf 6376087639) (lf 3350935)) (node (lf 125906229502117) (lf 13893165191) (lf 2040037) (lf 3285391))) (node (node (node (lf 11074183301) (lf 16107462768) (lf 11074183301) (lf 11074183301)) (lf 35737416622121) (lf 16175079633) (lf 8389615675)) (node (node (lf 12013707411) (lf 126458065109076) (lf 12013707411) (lf 12013707411)) (lf 12416622761) (lf 6376087579) (lf 3277079)) (node (lf 1279072875734843404) (lf 1441187619047702576) (lf 1843297) (lf 3162443)) (node (lf 15503515783) (lf 745551) (lf 1941613) (lf 3375485))) (node (node (node (lf 10134610055) (lf 131952670539816) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 14698569875) (lf 139105067180253)) (node (node (lf 5704425477) (lf 15033262176) (lf 5704425477) (lf 5704425477)) (lf 16845873339) (lf 53332555767885) (lf 3227941)) (node (lf 106113677910161) (lf 9445602264933595545776) (lf 9445746397715736690848) (lf 3408215)) (node (lf 1433773) (lf 5436448781) (lf 139104127590573) (lf 116557896908816))) (node (node (node (lf 11342585993) (lf 12885450816) (lf 11342585993) (lf 11342585993)) (lf 11289668610479358230546) (lf 1761367) (lf 141304224751809)) (node (node (lf 118208171532435) (lf 16107044971) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 139103322218701) (lf 3326251)) (node (lf 1351717) (lf 11953868503918561476612) (lf 1892455) (lf 3375461)) (node (lf 7315365933) (lf 6376005711) (lf 1080995317913600174) (lf 125354929586206)))) (node (node (node (node (lf 872488965) (lf 14362632278) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 62128917192721) (lf 2056419)) (node (node (lf 10035389090457605734408) (lf 15435874371) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 846776247694688404) (lf 15101272279) (lf 3416479)) (node (lf 102265185853586) (lf 106115691405471) (lf 6376054815) (lf 3473729)) (node (lf 1368103) (lf 127008023044231) (lf 16712081577) (lf 3441009))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 8855446076609906966672) (lf 16980598971)) (node (node (lf 1220629) (lf 16644735060) (lf 1220629) (lf 1220629)) (lf 16711622825) (lf 16846135515) (lf 3473689)) (node (lf 10551960965571011592206) (lf 106115691421857) (lf 193520556818524) (lf 3293515)) (node (lf 22542605918217) (lf 1794253) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 106114751766697) (lf 1531270608053633044) (lf 1153060609606910172)) (node (node (lf 98966046916740) (lf 138553498501216) (lf 98966046916740) (lf 98966046916740)) (lf 4362575931) (lf 6510321741) (lf 3227943)) (node (lf 105563922088080) (lf 9445602263833815416992) (lf 8634112179769926238370) (lf 3539287)) (node (lf 1433763) (lf 7315628109) (lf 1957999) (lf 16644177936))) (node (node (node (lf 3020038157) (lf 123158187999296) (lf 3020038157) (lf 3020038157)) (lf 1532083) (lf 1540278906820018198) (lf 141303956250849)) (node (node (lf 14429708439) (lf 16912449643) (lf 14429708439) (lf 14429708439)) (lf 139101174472891) (lf 1135030266232520908) (lf 3227955)) (node (lf 55528894308389) (lf 15369674949) (lf 1612345298024710182) (lf 3506533)) (node (lf 12685025453) (lf 5302181903) (lf 62129856716849) (lf 131951999451166))))) (node (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 25840603766799) (lf 131954281152576) (lf 25840603766799) (lf 25840603766799)) (lf 11363464594523139899412) (lf 122609976631447) (lf 1157563658807279808)) (node (lf 153933104447496) (lf 139100905971885) (lf 53332690034719) (lf 3473717)) (node (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 15504023721) (lf 3457383))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 11745419407) (lf 14027448465) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 2031683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819161239) (lf 16711885013) (lf 3244301)) (node (lf 6241624091) (lf 12819226783) (lf 123710025162911) (lf 3227973)) (node (lf 10847144904496058220550) (lf 1777863) (lf 909419) (lf 3359091))) (node (node (node (lf 1543626759) (lf 116559507521576) (lf 1543626759) (lf 1543626759)) (lf 35737416572945) (lf 6107619411) (lf 1711436586065690684)) (node (node (lf 172037) (lf 14362173526) (lf 172037) (lf 172037)) (lf 4228358203) (lf 1810525) (lf 3391773)) (node (lf 122606352326807) (lf 106115557171377) (lf 123710025212065) (lf 3375445)) (node (lf 1333091880732508168) (lf 1794243) (lf 110016824881924623630434348) (lf 3408255))) (node (node (node (lf 1140924421) (lf 125356405981236) (lf 1140924421) (lf 1140924421)) (lf 132504104607913) (lf 121510599237781) (lf 210014909087838)) (node (node (lf 2080563219) (lf 16644866148) (lf 2080563219) (lf 2080563219)) (lf 35738221977645) (lf 8389369933) (lf 3457321)) (node (lf 319523) (lf 1614019) (lf 1603340847750594596) (lf 3408225)) (node (lf 1053944579064430754) (lf 15906480325) (lf 7584210991) (lf 98966650126366)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 96217938927759) (lf 14228676692) (lf 96217938927759) (lf 96217938927759)) (lf 11363464594523139899412) (lf 999917878962176150) (lf 3195139)) (node (lf 18790645768) (lf 4362592315) (lf 6510338127) (lf 3277119)) (node (lf 95119098552453) (lf 12027664488512300269574) (lf 1892521) (lf 3244397))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 14027432081) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 117661971955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104465954029718) (lf 6241869907) (lf 3522833)) (node (lf 6241624077) (lf 1441187619047702576) (lf 1008928926708973726) (lf 3227975)) (node (lf 15503532199) (lf 972891882010476680) (lf 1958123) (lf 3449251))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 91882494582086001678942224) (lf 14295916691) (lf 1711436585126035516)) (node (node (lf 5704425477) (lf 138552827412566) (lf 5704425477) (lf 5704425477)) (lf 12819341499) (lf 68725718605909) (lf 3359007)) (node (lf 8191075032088930599054) (lf 106115288670369) (lf 8302034753247350751392) (lf 3490133)) (node (lf 385069) (lf 5436448837) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 11342520455) (lf 131953475846196) (lf 11342520455) (lf 11342520455)) (lf 1466419) (lf 972894631594852500) (lf 1720442135247568958)) (node (node (lf 5838659591) (lf 131956831289446) (lf 5838659591) (lf 5838659591)) (lf 68723839311917) (lf 139103053766869) (lf 3195179)) (node (lf 1368227) (lf 1613893) (lf 15906676901) (lf 3514795)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 132507191861423) (lf 116558836432926)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 62128917192781) (lf 811059)) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (lf 846777897163571364) (lf 123709622509781) (lf 3293443)) (node (lf 6107160603) (lf 4228243487) (lf 52232909938719) (lf 3375425)) (node (lf 125906229436549) (lf 15503909063) (lf 16711983273) (lf 3342703))) (node (node (node (lf 13221666949) (lf 2031651) (lf 13221666949) (lf 13221666949)) (lf 26941189333009) (lf 15101206673) (lf 1007707)) (node (node (lf 14161191059) (lf 14227955796) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 8255135771) (lf 3375385)) (node (lf 1279072875734794252) (lf 175926223028272) (lf 53332690051153) (lf 3195211)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 68727060930661) (lf 3391869))) (node (node (node (lf 11208351879) (lf 16644374568) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 1744981) (lf 139105067049149)) (node (node (lf 5704687637) (lf 15772418144) (lf 5704687637) (lf 5704687637)) (lf 9224227824150620029082) (lf 68725987057749) (lf 3309861)) (node (lf 123705863954577) (lf 9445602264933595545760) (lf 9445746396616225063072) (lf 3424599)) (node (lf 1417379) (lf 6241755205) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482931) (lf 52232641372183) (lf 141304224686305)) (node (node (lf 14429642899) (lf 16108052592) (lf 14429642899) (lf 14429642899)) (lf 8389107765) (lf 139103053717709) (lf 3391789)) (node (lf 29140078370853) (lf 11953940561512599404548) (lf 61029808365639) (lf 3391845)) (node (lf 7315234829) (lf 7449747535) (lf 1076488969238724782) (lf 126454441230366)))) (node (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 91277957943850287122137102) (lf 12396716473473078771788) (lf 2056403)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846777897163456660) (lf 136904298930391) (lf 3449251)) (node (lf 119857371898002) (lf 12953575599) (lf 6375989279) (lf 3506497)) (node (lf 25841275035655) (lf 8486466157489704943750) (lf 1974441) (lf 3457393))) (node (node (node (lf 1006706695) (lf 98967321215016) (lf 1006706695) (lf 1006706695)) (lf 35737416605737) (lf 1728595) (lf 1135045110511911098)) (node (node (lf 172051) (lf 138552693194836) (lf 172051) (lf 172051)) (lf 106115288703145) (lf 14832853147) (lf 3490073)) (node (lf 10551960982613777399830) (lf 141300197744829) (lf 1585320401457348688) (lf 3342667)) (node (lf 26940786663433) (lf 1925325) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 12544200348022960848916) (lf 1153060609606910140)) (node (node (lf 116558232961156) (lf 126459138850916) (lf 116558232961156) (lf 116558232961156)) (lf 68723839311931) (lf 8389402717) (lf 3309863)) (node (lf 123156108132496) (lf 565315) (lf 1876069) (lf 3391835)) (node (lf 1532079) (lf 7315496973) (lf 7584211047) (lf 138548129792016))) (node (node (node (lf 5167521805) (lf 125357211287616) (lf 5167521805) (lf 5167521805)) (lf 1466515) (lf 1540282755446259734) (lf 141303956250817)) (node (node (lf 14429642887) (lf 16913358972) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 1135030266232471756) (lf 3277107)) (node (lf 55528088969221) (lf 14295801989) (lf 1612349146650951718) (lf 3539301)) (node (lf 15906250925) (lf 7449862223) (lf 62129722499121) (lf 16644292638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e1c5850908f1 0x242635d87af0ed1 0x34426b81090a7a 0x243613b82aa9217) (w 0x11ea487c6310cd5 0x184433549118882 0x24563dc87769227 0x1d4c23f49178f36)) (q (w 0x246608686b70d4a 0x1d4a48dc0d10515 0x1ee43db491d8f8a 0x1914490c767123f) (w 0x170426d89238a7a 0x249e2ef8668924b 0x11ec494c91d0d6d 0x24b630c847a9257))) (q (q (w 0x24be32e861f08d9 0x1f0a498c44108b5 0x24d63da89338f8a 0x18c428e86490cd6) (w 0x14941c98492926f 0x24ee06581049273 0x24f606d837f08dd 0x247c3cd493f8c3e)) (q (w 0x250e30086451283 0xba44a2c0c90515 0x48a4a4c619128f 0x19b2091c27f04fa) (w 0x19b24a5c6a50f86 0x19cc43e494d8f8e 0x1a04445494f8cea 0x79a4a8c94f11ba)))) (q (q (q (w 0x15e2191c31d0646 0x129c43049538ab2 0x129c43c495590e2 0x1ee436349579112) (w 0xcbc4a587168d8f 0x1d4c3e2874692b3 0x1ffc0ac888892b7 0x1ebc364495d91b6)) (q (w 0xa1e14381370e0a 0x1d924afc7b90e31 0x15044b0c7c30f8a 0x1a943d3861a92c7) (w 0x1a943e1866a8f4f 0x1ebc38249658e2e 0x25a63b2854092cf 0x25ae3c387a10eb1))) (q (q (w 0x1d9c4b6c7b90e91 0x252e4a5876492df 0x1c7c4b8c76f0ed9 0x25d64af870292e7) (w 0x25c429f4977865e 0x12dc166811892f3 0x1a74381828c859b 0x25ee1cb8490896f)) (q (w 0x1d2a4bec6310ccd 0x117c364897f8f5e 0x1c241464981826e 0x123a4c1c74f0d42) (w 0x184433349858a4e 0x26261bc846a930f 0xce24c5c6310cd1 0x1f1438b498d8e32))))) (q (q (q (q (w 0x264638b8336931f 0x19a44c9c7c30d4a 0x265e3e287b4932b 0xcbc38d89670521) (w 0x266e285853e9333 0x11ca12ec25d03cd 0x184c333499d86f2 0x26863e28798933f)) (q (w 0x172c33149a38f02 0x1b2e35086ca934b 0x1cf24d3c7b90f35 0x74c1db86f30ec6) (w 0x26ae0d682ac9353 0x26b606c827b0531 0x19824d7c3990031 0x1a6c37a49b18606))) (q (q (w 0x185c2b446f583a6 0x26d631e81e69367 0x15024dbc50b0a81 0x19b24dcc6a10eda) (w 0x7ec0f349bb8bbe 0x26fe3dc8702937b 0x22a641c88a90031 0x1c224e0c5cd0cc5)) (q (w 0x27163a789c38ede 0x1d324e3c98308b9 0x11744e4c77b0f42 0xe6424849cb8ad2) (w 0x273e0d582ae939b 0x19b24c7c98f0f85 0x25d419c49d19326 0x16dc2ef894293a7)))) (q (q (q (w 0x1dbc3a749d58c62 0x26be1b489ae93af 0x19824ecc6270921 0x16d433145498a92) (w 0x27763e2878093b7 0x18dc33549df8eea 0x278e31382ac93c3 0x13124f2c6130cd5)) (q (w 0x13d42a649e78c76 0x27ae30c845c93d3 0x1f0a379c6f303a5 0x27b630389a19342) (w 0xa324f7c9a10cd1 0x1f0c381866b0c26 0x1c5c38c86a50d3a 0x1e042bc47c3866e))) (q (q (w 0x27c62ac85df0d4a 0x624f9c993124d 0x4da3f6c7e30fda 0x5c415649f589be) (w 0x259c3dd49f782de 0xbdc324828b13f3 0x1eea4fdc0c909be 0x27e432449fd8f5e)) (q (w 0xa42500c29113ff 0x280e0be824913a6 0x18a2502c4df0c91 0x25d41454a07897a) (w 0x18c43dd86489413 0x18c43244a0b8d3e 0x77c260863e941b 0x19443144a0f83c2)))))) (q (q (q (q (q (w 0x257e4af87b69423 0x1ee43714a138666 0x1c6a50bc703142b 0x11b250cc6e50f5e) (w 0x11e2328c6290ca2 0x18641454a1b8a16 0x1d5e3d78756943b 0xcda50fc4790f92)) (q (w 0x1eb43484a218626 0x289600286f11447 0x1b92513c30703cd 0xbfc51346e58f5e) (w 0x145118738944f 0x1edc3244a23876e 0x24843244a298d3a 0x1ce2515c5431243))) (q (q (w 0x183c2b34a2d8f5a 0x28c613b829a945f 0x15a2519c4d90a85 0x25843354a3582fa) (w 0x1a6634d8698946f 0x159234dc27b0175 0x1ddc51cc4590c2a 0x79a3bbc69d0e92)) (q (w 0xa6c14c83250402 0x1d6a51dc277121a 0x142c29e4a3d8ede 0x29060be81c2947f) (w 0x14f2521c27d03cd 0x1d4c3528a458eca 0x19123a9c4790d4b 0x35c22d4a478c62)))) (q (q (q (w 0xcca525c4d91493 0x14f2526c53d12e6 0x284c3244a4f92de 0xa2c4ba833294a3) (w 0x2486490853c92eb 0xce4529c95f0c8d 0x191a52bc2eb14ab 0x137c29e4a598b7e)) (q (w 0x1b0252ec76514b7 0x16dc52b46c18d46 0x3940864a5f8492 0x298e20e854094c3) (w 0x116a532c97f0f75 0x1d3c533c6490c22 0x1c2434f86a10f76 0x1a4400247058e0a))) (q (q (w 0xbdc32446918d26 0x1a7c3a5845a8d27 0x192414587bb0c32 0x1ae4087469f8e0a) (w 0x285650a87488e9f 0x29a6112822106a9 0x712535c61908b5 0x8841ac4a6d833a)) (q (w 0x1ac0864a6f844a 0x142c28987f094e3 0x344175869e94e7 0x29de072810894eb) (w 0x5bc0d98a430555 0x29e613b82969487 0x19a2375c6a30dd5 0x8cc2fd8353061a))))) (q (q (q (q (w 0x1a8e351870a94f7 0x43a512ca2503a5 0xadc5184a7d8196 0x184c382828a94ff) (w 0x29d417580d11503 0x1bc637881d294eb 0x2a0e3228a6508b5 0x79a39cc739076d)) (q (w 0x257c3274a8585f6 0x2a263088648950f 0x1dac3cfc7a10f3d 0x2a362a186091517) (w 0x1ae2547c061021d 0xa62548c7030f72 0x80414c4a93806a 0x2a5e068828c952b))) (q (q (w 0x243254cc2b714f1 0xba45014a9b856e 0x2a7e1b7845c953b 0x1ae2550c4d90a79) (w 0x1a2c0024aa392da 0x1d2422d468b8d1a 0x116a346c6b90d3a 0x24743804aa589b2)) (q (w 0x1b9e3d086e6954f 0x1a8c54b4aa98d7a 0x116c55181089557 0x5940b48a96955b) (w 0x1aee3d786ba955f 0x2ace0848ab18e36 0x2ad60878a910519 0x1c7c350876d147d)))) (q (q (q (w 0x137c32246a18672 0x2ade066810e8edb 0xa2c55cc6130c91 0x1a7438187b71577) (w 0x1afc4e1828a8d3b 0x270e28588488e07 0x2af6227827f0c51 0x16d4325c6310c95)) (q (w 0x1efc3848aba957f 0x2b0e3e286e09583 0x2b1626f82f71241 0x2b262898ac78c62) (w 0x123a565c5b70c89 0x131c3224acd8896 0x16fc17a8646959f 0x2b4e123833895a3))) (q (q (w 0xc2a542c3011509 0x77c1854ad58402 0x26843014ad783aa 0x149c2a74ad98cce) (w 0x2b761b7847295b7 0xce256fc6eb0385 0x112c2374ab39566 0x2b8e178833895c3)) (q (w 0x2b9628e83130cd5 0x2b9e17b84e50d3d 0xa34574c6170acd 0x1ebc385877915d7) (w 0x1c2e3e087bb0e46 0x24c4532ca650c91 0x2bb617b80d709ca 0x43a113c2270129))))))) (q (q (q (q (q (q (w 0x27bc3014aef9552 0x54008810093df 0x2bce30a857895e3 0x13944984af588fa) (w 0x2c406f4af78196 0x2bee24f862c95f3 0x197c31081fb052d 0x24a40834afd83fe)) (q (w 0x2996532845a95ff 0x2c0e3188b0189ca 0x199a582c08f0149 0x139422d4b078bbe) (w 0x2c2e21b80a09613 0x2c3608a81171351 0x1f224f6c9ed0ccd 0x12943164b0f8f5e))) (q (q (w 0x7540ec83289623 0x2400381009627 0x80413b8298962b 0x2c54578819b0332) (w 0x8063408afa8337 0x2a624fec9fd0ef1 0x1232549c2771526 0x124258bc4510a42)) (q (w 0x2c6e07b8b1988a6 0x191258ec0f71151 0x32c5814b1f8c1e 0x24444ad845a9643) (w 0xc0c47f8a8492b7 0x15fc3b787889647 0x1b04083475b8eb6 0x1a363468106964b)))) (q (q (q (w 0x15ec32389970f01 0x11f24cbc5590b6e 0xa5a593c57f12d6 0x7660ec82790332) (w 0xab2594c7b90f05 0x22a2595c05b00ba 0xa6453c80b1006a 0x17ac4d44b2d84ee)) (q (w 0x1ebc3ce4b2f8bd2 0x6da3cec7850c06 0x189c4f182ab044a 0x1e763ce857a9663) (w 0x177c4cb4b338b6e 0x177c59949978c62 0x245c3014b338ab2 0x2cde2ef8578966b))) (q (q (w 0x11e259cc5df0c05 0x15e23adc5df0eb6 0x10b42ab4b3b8c1e 0x1de259fc4f5167b) (w 0x27f42b347798f5e 0x19362e181790c9a 0x15925a0c59b11ed 0x2c3c3c249c99392)) (q (w 0x27b631889ec961f 0xd5c1ae82630645 0x1e1e3d087869687 0x1552594cb290e91) (w 0xbe43264b458a4e 0x10a429285548c9b 0x1e065618780968f 0x191a561c59b1175))))) (q (q (q (q (w 0xe242c14b498b6e 0x67407282ac9697 0x1dee3d0877a969b 0xa6c14c82cf15a9) (w 0xd74130832295ab 0x98c0f34b4f86ae 0xd5c1ae831b063e 0x2d4e0d982a896a3)) (q (w 0x123a5aac31b03cd 0x125c5664b578a96 0x22ec2ef88b4959b 0x26f611189bc96b3) (w 0x26f25adc0bd1611 0xd7414c829f04f2 0x1a6634c800496bb 0xab25afc2591509))) (q (q (w 0xc7c5424b61836a 0xca25b1c35d06b6 0xc4c49b4b65859e 0x2d9e0cb829a926f) (w 0xab2114c2290551 0x2da613b890d044a 0x79a4acc5df12b1 0x15ea5b5c63d16d2)) (q (w 0x2da45b24b6d8ab2 0x269c3a44b65921a 0x2a5414d47498c06 0x25661248958952b) (w 0x2dbe0ce830d055d 0x1ede3db89a70c05 0x24de17884e5126d 0xcd4390c7230e41)))) (q (q (q (w 0xaa25b8c7cf134f 0x8841574b73861a 0x2da451d8b648443 0x282a5bac2770532) (w 0x2d6c3a582f109ca 0x282e10286628e97 0x662207c091081d 0x2d6e14d846f06fa)) (q (w 0x240a5bbc6810c59 0x27a5bcc7df0496 0xd6a04fc05300ae 0x37a5bdc1590646) (w 0x2dfe0078b7d800e 0x19b25c0c0590551 0x1ebc3c24b83961e 0x2e16279846c8f0b))) (q (q (w 0x2e1e18282fd03cd 0xd6a5c4c0d71611 0x256a110c31f0442 0x18c4576495b8882) (w 0x1b4639186d095db 0xeba5c5c63115c9 0xbc44794b8d8712 0xedc5168726971f)) (q (w 0xc4c4c94a2d86ee 0x2d7c5a84b919716 0x98c1ae4b5f96c6 0x18742b94b638602) (w 0x16b432f461d8cba 0xd5c14c8b5d0c42 0x26d43304b5d8606 0x2e5628e890e9727)))))) (q (q (q (q (q (w 0x2e5e01982030331 0x2e5a113c057044d 0x16cc31f4b9782da 0x17de2d785f68c7f) (w 0xe7a2f9c5af0be5 0xdb42ae439f86d2 0xe1e1b383868abb 0x6da49cc49d1271)) (q (w 0x16bc2fa41b782de 0x17662d685d88b5f 0x6622edc5ad0bb5 0x5b44de419982da) (w 0x17262d285c88beb 0x17122e3c5a50b8d 0x59c0d345c58b4a 0x6960b381a4834f))) (q (q (w 0x9d20d4c1670351 0xd7c1bb427582d2 0xe3e1b0838e86ef 0x61a1c8c3610721) (w 0xd7c1ba418782ca 0x17b62d385ec86eb 0x6222adc5a90ab5 0x5940c5418982ca)) (q (w 0x26f615b8a928317 0x2bf2549c2c116ed 0x35c5734afd860e 0x7660f181d895cf) (w 0x2cba5a7c155169d 0x2da451d4b2f8b4e 0x1a5e34b80049477 0x12347c68f0009)))) (q (q (q (w 0x1ac405740058d2a 0x1a5637681d2815f 0x7e20e9c6ef03a5 0x1be410f41f98dee) (w 0x1ac637e8274843f 0xeda13ac6ff04e9 0x1cdc1db46ed8e6a 0x1bde39d83b68ddf)) (q (w 0xeda37cc73d076d 0x1d7c25c43b78e7e 0x156e3b9855a8973 0x186a37ec7a90c35) (w 0x1f14367461b8f56 0x7e63dc81f88d9f 0x1bf225cc7b90971 0x1e8435646fd8f72))) (q (q (w 0x186e3d7861a8d5b 0x1b3235fc76f0d7d 0x1c8c35746cd8e46 0x2be39180ae8d5f) (w 0x1a5210fc723043d 0x1ec437646958f62 0x1a3e3d9868e8ddb 0x1bba0e9c7b303a5)) (q (w 0x1eb436a46ef8f66 0x1b763d686dc8dab 0x1cba37fc7ad0e4d 0x1eb435847238f5a) (w 0x156e3d6855a8d63 0x1bda002c7950009 0x1d8c35446f78f2a 0x1c9e3b187288d53))))) (q (q (q (q (w 0x1d12394c7630e61 0x1d8c34b472f8ec6 0x1be63b186f88d2f 0x1b62389c7150e25) (w 0x1c5436246d98e2a 0x1aae38a86aa8d8b 0x621e0c3c10031 0xd9c00c436b86d6)) (q (w 0x1c56408801886cf 0x62398c8a10031 0xdb400c436986d2 0xeee1dd801886db) (w 0x621e3c3c70031 0x226c00c4735908a 0x1cee44780188e6f 0x6239ec8770031))) (q (q (w 0x229400c473f915a 0x1d7e44980188e8b 0x623b1c89f0031 0x217c00c476f912e) (w 0x5e00b83ca8033 0xf2a3b9c8150795 0x4c1e5400d801a 0xf2e41887728027)) (q (w 0x1c522aec1730ab9 0x20bc398471582c6 0xdb60b9836c8e63 0x1cd22adc16b0ab5) (w 0x209439b4735900a 0x1cee40c873a8e6f 0x1cfa39ec80d0e79 0x20d43a2473f907a)))) (q (q (q (w 0x1d7e40e875e8e8b 0x1dba3b1c8290ec5 0x202400c476f9042 0x1dce52182ae8033) (w 0xa223cac17d15d5 0xdaa3d0c17d1366 0x11b4239844f06fe 0x9c451247a989e6)) (q (w 0xa2c0bd87ab84e6 0xbc0cc47ad8522 0x1e823d7c29b152a 0x22a23d0c9bf122a) (w 0x23ec0068013002e 0x1c6448a85668f63 0x16dc52f83390c1e 0x1a7438c47b382fa))) (q (q (w 0xba427283390f73 0x2ba414447c581ae 0x1f043dd86a30ef2 0x20460be85b70c8e) (w 0x20562ec82090cc1 0x11b423983e70c3e 0x11ba414c4f3125e 0xf644d4483186de)) (q (w 0x159c2b485a503de 0x21bc2ef8868908b 0x21de0c8829a90bf 0x6b41b5488f84ee) (w 0x205432e489393c6 0x225e214854c902b 0x226e23583e71029 0x1ee1b9807b1301)))))))) (q (q (q (q (q (q (q (w 0x227e383877b0acd 0x5f440882890c1e 0x274c14448a18b6e 0x95c1308b54914b) (w 0xd6a456c35d06ae 0x2e1c12b89b3863e 0xbac3d94a43915a 0x184c45047b38492)) (q (w 0x27c15648119022 0xb6419c409f81fe 0x297e01a82969143 0x79c0ecc1d904f2) (w 0xd741ab8afd0446 0x1c941ba4ae996ba 0x1594376817f15d7 0x135c26d84130ace))) (q (q (w 0x193c304860f0c66 0x245448f879f1692 0x16dc19c87190e3a 0x2c7c2b34b558492) (w 0x288a58fc915123e 0x11825aec4450886 0x1364065810f1546 0x16e420b8a8c9547)) (q (w 0x85c16389a896ef 0xce419b844302f2 0x1c6c22d81c9038e 0x1af435d896d0dce) (w 0x288a5ccc10f0d72 0x74221806507ea 0x43c29e85430156 0x25c4099813708b6)))) (q (q (q (w 0x1c7c363896d0d76 0xce455987190e36 0x92426c80cb16ee 0x224440d830310f6) (w 0x2d725cdc2d9118e 0xf6c1fa8b9d80ca 0x150c0878461003a 0x32c58481370a7a)) (q (w 0x1b04366897f12e2 0x193c3e087bb0f7e 0x2e6c46785b709ae 0xb6446388911036) (w 0x25b44f5828a9737 0x7fc4da49eb937e 0x1a7a0ffc6630cc2 0x126c316469f9502))) (q (q (w 0x6840d18a24936b 0x2a061818ae8944b 0xa6401a82050331 0x198c3308621052e) (w 0x2e7e0ce81c295d3 0x9dc53c82a902ea 0x9e40ec82989743 0x98412b81e683b3)) (q (w 0x278628289e09747 0x2e962098417076d 0x16e43004ba78d32 0x2eae30f84909753) (w 0x14f25d6c0c7021d 0x19942a04baf8a0e 0x92419c4bb18c0e 0x16942d386029767))))) (q (q (q (q (w 0x59c0b281c2976b 0x2ee636087a4976f 0x2eee038806d1151 0x20e447d8ba30fb9) (w 0x2efe3d28602977b 0x2ec63b887a51761 0x1ad607880050d69 0x71c06780c30092)) (q (w 0x2edc360810f021a 0x1a45ce40498dd6 0x1364065810f08b6 0x2f0607f8b2c973b) (w 0x2f0e13b82b30556 0x2f1637c87910b91 0x150426a850f076d 0x14f25e3cba50a86))) (q (q (w 0x14144f08bc992c2 0xc841554bcb8992 0xacc5e7c0fd179b 0x2f4e3ff8bd184ee) (w 0x33c06180eb0d31 0x1b04087810d0092 0x104c20b8b9c97ab 0xab404f8b2c97af)) (q (w 0xd14035819d0fba 0x9dc5d081c90386 0x2e861598a7902ea 0x19407384c9174d) (w 0x42429e854100d2 0x1ba435f8971021e 0x66405e81fb1742 0x29e414c8b97006a)))) (q (q (q (w 0x2f4c13b82b30a26 0x20dc45388bd0372 0x14f25d0c8cd11f2 0x2f662648ba78a0a) (w 0x4225edc1a90385 0x5d405e81c3169a 0x2f7626389da969b 0x2eba5efc5430c12)) (q (w 0x39c0844baf8992 0xacc53c4be18186 0x197c1f485d897c7 0x24cc489845a87d3) (w 0x14f43b3876512da 0xc345f3c4c717cb 0x2bf410283550cc6 0xa5c05e80350332))) (q (q (w 0x9dc15985130532 0x2e8446681b917a6 0x2f843484ba1917a 0x2e945ea806900ca) (w 0x104c3608baf0e72 0x16ec3014bd5882e 0x2fae31e866097d3 0x14f40d984c71725)) (q (w 0x20e42ef866511e2 0x7a42dd8bbf11f6 0x1dc45ec8bc70dea 0x2e4e45388f9106e) (w 0x2a925dfcbd9178d 0x1d9c08480ad12da 0x1bd45df80bd0d2e 0x5d40bc829d0de6)))))) (q (q (q (q (q (w 0x1240e1806900ca 0x6745c986c10dd6 0xc443ff80fd0562 0x20dc1868313061e) (w 0x9dc46688a711f2 0x25c45eb8bde9727 0x1c7c4b686bb0f3e 0xcdc38c871b0e3a)) (q (w 0x17e429a86891726 0x222445388f9106e 0x2dde26a8b769727 0x22f45d08b9311cd) (w 0x2e862668ba69727 0x2d3414c4ba7974a 0x2d3613b82b314f2 0xeba5dfc0fd091d))) (q (q (w 0xf943d84bc7872a 0x2f7e27b898897af 0x12ac247852d0f61 0x1bd43ff8ba501fa) (w 0xb1c17683110626 0x2d344448339066e 0x20dc39086c10dd6 0x11b25f6c8a711f2)) (q (w 0xdb42638bef81b6 0x124428080ff0a7a 0x15741cb8b1b091a 0x22a25f8c44b11f6) (w 0x2fce58d849101fe 0x18ec49f87b10726 0x2fb43b88bf10c52 0x9dc225849917be)))) (q (q (q (w 0x14b429587b097db 0x2fde07e848f17eb 0x1bac5a68a211111 0x15043b887210d82) (w 0x2f7c5fb4bf98a26 0x1ffc5fbc44b0932 0x23345f68bf917f7 0x2fc34b4b939726)) (q (w 0xc4c5e1888897db 0x156459b4bc3861a 0xe241cb88f117f3 0x2e74209854297fb) (w 0x1cf25bbcb7709b2 0x2e760068013002e 0x18a407f893f1151 0x9dc5f88b1b0922))) (q (q (w 0x22f4225849917fa 0x229c47c883716ee 0x25b435d897111ce 0x1c6438d871f13ba) (w 0x233444483390e2e 0x24fe5c982d90606 0xd4a5c9c6390631 0xacc1554bf18566)) (q (w 0x2fc61908bf097ff 0x300626c84170a85 0x432601c3150cd5 0x43a602c06501d6) (w 0x159c41141c18382 0x202603c16502d6 0x4d60998135018e 0x30262258499091d))))) (q (q (q (q (w 0x2f92605c0fd0fd1 0x144c14c80bd09b2 0x2f4c13b82b31786 0x2f0e12488890606) (w 0x12441a284670cc5 0x3fc595809f0556 0x2e5c0cc88a9040a 0xa6453c80d901b6)) (q (w 0x112c18182770566 0x23345e188bd0466 0x924444824b0fba 0x159204fc1b9127e) (w 0x135c2a1493f8b6e 0x30363188b489787 0x18cc16486f51749 0xb2632786450a86))) (q (q (w 0x303e2db84d7163d 0x2c8c0658a7716d1 0x150253bc2b3107a 0x16ac3224b238a26) (w 0x126423642c98592 0x304e2ff85429823 0x3ec4e642c98592 0x305631a8648939b)) (q (w 0x2f4c4444c1785ca 0x4d260cc8cd0492 0x2e9435586f505ca 0x1b3460c8507161a) (w 0x150c3e08413082e 0x23e441b82c90a7a 0x90c11c824b114e 0x1d9c48f8a46826b)))) (q (q (q (w 0x241447385b7026a 0x16dc5234135813e 0x36441885648593 0xe6447888a90ab2) (w 0x141e225893d072e 0x27c48284df0269 0x1d9c5ea8bd2826b 0x32c22d875112da)) (q (w 0x23e43228611106e 0x229c2db88cd151a 0x20c417888889063 0x193e48285b70c9e) (w 0x2f4c4448665066d 0x25c4301853d17aa 0x1ef43df87210f3e 0x20dc546864f0f82))) (q (q (w 0x16dc46688a711f2 0x3ec454464f920a 0x3fc58e40f581ea 0x1de42838bf281f7) (w 0x126449e82c90f76 0x233432788bd0896 0x27c48288e70b6e 0x27c48284df026a)) (q (w 0x84c10a8668813f 0xd8c1af8458826b 0x84c10a866c8a0f 0x199605e810e8c9f) (w 0x1d02418c2770539 0x228c211c4230dda 0xe5c246474191ea 0x2c360f785c6948f))))))) (q (q (q (q (q (q (w 0x9c1ba86990e55 0xacc14c4b1d86be 0x16a42b34bd584ee 0x17041b8877697e7) (w 0x305616f8c148eef 0x85610a821116d9 0x306603480cf021d 0x116c230837116b9)) (q (w 0xffc2bc45078a0e 0x2f5260ec3f91837 0xd40cc4c1f8606 0x308e1e98b0c9843) (w 0x29e2612c5590ac9 0x1a42613c2b30606 0x3042614c739017e 0x18843304c118896))) (q (q (w 0x2c3437a87929857 0x169c3334c2d8b4a 0x18e43354c2f8b56 0xf742b24c31861e) (w 0x15041fb86669867 0x16945f94c358a1e 0x30de187833297e7 0xd9a5ffc27717fd)) (q (w 0x2b422d4c398072 0x144c29e40ad8186 0x5fc03481c89877 0x112c24c897a987b) (w 0x310635f8108987f 0x310e35e86e7038d 0x43c622caa90391 0x31263078c34988f)))) (q (q (q (w 0x30e2625c30d0cd5 0x3f41584c3982da 0x313e2808492989b 0x313a5cec8851739) (w 0x18e43344c518712 0x315600b836898a7 0x171637c87910b89 0x1ce22f6c7970bd9)) (q (w 0xb7c61b47918e46 0x8d411f86f28f2f 0x34009875e986f 0xd5262bc8c9002e) (w 0xd5262cc2b3063e 0x308262dc2b30642 0x307c6138c5b15fa 0x2b8a610c3030566))) (q (q (w 0x26a262ec7710e42 0x1d9c39087770f2e 0x1de451c4c5f8ee2 0xf3c32287bb12fe) (w 0x317c2a184230b82 0x23e441b8c09117a 0x1e5a51cc631114e 0x28e260acc1512be)) (q (w 0x14041238235047e 0x71a62fc5050a1e 0x67c630c3371432 0x1a4417789a90622) (w 0x1f0406180cf141a 0x108c03580491732 0x28e2024cc150e72 0xce419b82ef0622))))) (q (q (q (q (w 0x12420c87770e32 0x31746048543117a 0x140445388f9106e 0x3f462f85050a1e) (w 0x12646685130ffe 0x24820cfc2d91419 0x18c4024877785e2 0x2224473809f09be)) (q (w 0x28e607d848e8093 0x9ec06c8a9516b5 0x3fc2484b5b927a 0xe4c5eb4b998732) (w 0x2c6c236846f0986 0x22a407b80d90176 0x24f413b8a391732 0x1c8419944c38896))) (q (q (w 0x305626c88bc97af 0xc3c18882ed0de5 0xcca62ec3370672 0x18e416e896592ca) (w 0x30c661889a898bf 0x318e35d871b0665 0x144c3ff8bf71829 0xf540984c65920a)) (q (w 0x150c35a84230156 0x1b0436687670212 0x32c283875112da 0x20dc034806500d6) (w 0x29f2633c8a711f2 0x150c53ec7710d82 0x108c1b88aa298d3 0x43a551c8a711f2)))) (q (q (q (w 0x32c62e8c6b9562 0x2a8c12384190df2 0x22f46328c6718d2 0x141428987ff17ee) (w 0x229c47c88370a1e 0x130a551c905119a 0x317660a84c38932 0x42418984450d69)) (q (w 0x1dc43608be508b6 0x32c29e876712da 0x20dc034806518ba 0x22240248aa3114e) (w 0x233426188bd013e 0x29f429e4c5d91ce 0x319607e87fe94fb 0x22f462e84d914f9))) (q (q (w 0x1244738aa30986 0x12644488cd013e 0x124a53ec0cb17c9 0x29b207ac0f517ea) (w 0x39414f82ad02ea 0x1bac087810d017a 0x24843b882d90d82 0x9dc15984df0a7a)) (q (w 0x6745e082ac94db 0x43c35e86e7038a 0x307c61380bd02ea 0x2a8e18182770566) (w 0x15925e0c51317a5 0x17041e7864513fa 0x9a40aa835893fb 0x1245e088cc98bb)))))) (q (q (q (q (q (w 0xc5418b86f29783 0x191433586970b86 0x1b0448f893317c2 0x14f43b887670eca) (w 0x19e4482863109be 0x2f4c45388f9106e 0x6da633c4c3117a 0x2da415684950732)) (q (w 0xfcc29d4c6984ee 0x1aec4ee87690af2 0x174400947698d6e 0x6dc22881e70c1a) (w 0xab4634831b0bee 0x4240728bff16d2 0x9dc1f885e90ed2 0x1da621c82690566))) (q (q (w 0x32c3b48a4f0a0d 0x23c42ac8c6709b2 0x20dc41c81b90b12 0x130c45e88fb11f2) (w 0x1f74032806911ce 0x24123b4c90100d6 0x18c45364aa39546 0x1da63b48a6d9546)) (q (w 0x291e24c844b148d 0x2412551c3890925 0x1da44664c6989be 0x1da65e08049013e) (w 0x2f9416c830d06a9 0x2525f2c6311242 0x28406f840d001e 0x309c62c8b97006a)))) (q (q (q (w 0x2f944828303183e 0x22f415984d90196 0x1f7421c8c6704d2 0x184034806500d6) (w 0x130c5e888e70372 0x1245e0876914da 0x126466809f1202 0x81405e8be70cc5)) (q (w 0x29e44de82990332 0x6da04ac2b704ee 0x76204fc2ad16fe 0x283216ac63f05aa) (w 0x18f432f440d9426 0x1da65e4890e8987 0x7740f183290551 0x144c40041dd82de))) (q (q (w 0x29e44de81988653 0x31ac19b4a13856e 0x2f8460c869094db 0x18c44904b97980a) (w 0xb645e4c5131783 0x2d945898a1297c3 0xbc45284b139536 0x294c1994a5189be)) (q (w 0x143c28286f894a7 0x2f963188a5096cb 0x2f9e28785050e71 0x19a253ec4d914f9) (w 0x1e9c3a34c059266 0x112c24d846c98cf 0x31b64b9853c98d7 0x4325bbc97116ed))))) (q (q (q (q (w 0x6dc1564aa99552 0x31c626b853c98df 0x31ce131825903cd 0x31d60b8816d052d) (w 0x31de08789090a81 0x31561c9839918a9 0xda263cc5310919 0xadc0244c7b81b2)) (q (w 0x31fe225893c98fb 0xbbc2df8a870671 0x32064af8338950f 0x320e1c9852d0919) (w 0x1e24360896d16ed 0x15725bbc78b0f06 0xf0463c455d8b62 0x7745ad83c706d2))) (q (q (w 0x31fc22582771732 0xc4c28989d08b63 0x16c2642c5df18f3 0x128463e81b90a6a) (w 0x2d6c1b445b18092 0x273407e849113ee 0x112c63e81b90b62 0x16c602484a118fe)) (q (w 0xf024e6c0d908dd 0x13043298531137a 0x9dc5cc848d0c52 0x29f2643c4a11636) (w 0x22ec3fe85130626 0x144c18989589913 0x2aca4acc7ef116a 0x322412489590196)))) (q (q (q (w 0x2cc44de80e505b2 0x116a4acc1b906d6 0x322629e896f92de 0x21e428984d90196) (w 0x321c21f89590fd2 0x1a1c2c6855d1636 0x774250859b0a6a 0x6e458980ff04ee)) (q (w 0x18a432989bc92b3 0x256407b848906d2 0x6e40ee8b1301fe 0x1a1c13b858d0aba) (w 0x29fa0eec59b0a6a 0x37c54a448981be 0x3c00384890332 0x3f45b482ad036e))) (q (q (w 0x16340dc827703ba 0x7762d8804918fa 0x3012244ca5f0531 0x27341b445b18c26) (w 0x31fc22583990746 0xdec21783ae8ca7 0x18c44f9442f80e2 0x27ce15b862c92b3)) (q (w 0x77602484a103ba 0x11ac0f184bd0c7d 0x12f622583a30ca6 0x14c431f81e30781) (w 0x12f458d848d0982 0x9dc5e88b990c52 0x180a25ecc7f0896 0x194e2b38b6d0376))))))))) (q (q (q (q (q (q (q (q (w 0x24543c28a5f8f3e 0x199c3e387c90f96 0x14d425e4c058a26 0xc5437844bd8aba) (w 0x2d345cb890f042a 0x1b0437589dd1266 0x1dc43b282d903ea 0x144c29e89211246)) (q (w 0x240c3fe84d70c62 0x23d441988bb11de 0x2d365e888e51146 0x31f61cc80ff0925) (w 0x156431885b71809 0x22d445f87ef0bbe 0x135c16c8920980b 0x1fb439f8c750a26))) (q (q (w 0x135c4904c8786d2 0x322e3fb88f30a26 0x20ec4558b7916ed 0x15644cb857d11fa) (w 0x67411380a51916 0xd3419f834b0552 0x3dc64389bd05b2 0xe241c983a9074a)) (q (w 0x18a4246848f0c5e 0x163431686750cfe 0x31f45e882770582 0xcfc15442278942) (w 0xd2e13b816f18ea 0xd3647986311915 0x2db453b86c10f15 0x6741a685df132e)))) (q (q (q (w 0x26f416c833f0552 0x3014113845306d6 0x2f4413b858d0cea 0x31f4160862d0696) (w 0x258433342278942 0x25862ef834d8a7a 0x144c26b8a778c62 0x22cc3fa88e911be)) (q (w 0x2a140ec863e96ef 0x283e2d98a0f0982 0xdac0298387075d 0xee42028a85137a) (w 0x14c45b482ad078a 0x114c2288487090a 0x2ddc1138a0f0c52 0x9dc5e88b4d0696))) (q (q (w 0x19d433f81b90a6a 0xb042c6855d0c5a 0x18b433a84bd0942 0x12840ee82c10b1a) (w 0xc9c5a941dd8092 0x2a6c3608a60844f 0x2944506830d0f82 0xd2e31882f109be)) (q (w 0x6f44578c0f0f35 0x177c59984a70c06 0x231412485b70c5a 0x166c2c688cb0d0e) (w 0x21ec46782b70a6a 0xd2c0ee80491186 0x1240ee887b119e 0x196461c84728697))))) (q (q (q (q (w 0xa64227819b01f2 0x9dc3288a7f16ea 0x1c6a0cdc2b70c5a 0x67419b8b6d0f0a) (w 0x9dc54d82ad061a 0x129c0cd43c5856e 0x2e6c55988af017a 0x3cc3af89bd05b2)) (q (w 0x1fc41e280e501f2 0x157412485df18f2 0x166c2c688cb118a 0x232440e887b1186) (w 0xd2c0ee81b90092 0xd2e2cd80488337 0x23142ac85df0ca5 0x27743bc879f0b1a))) (q (q (w 0x19143da87bb0f7a 0xd2c46585b70c62 0x1240ee84df1186 0xd5418680948697) (w 0x119c57e8513115e 0x18b45748a130fe2 0x19d41818c21183e 0xb040dc834b119e)) (q (w 0x1260ee80490336 0x1ec204ac0cb1611 0x85419b419b8122 0xd2e60e8540842b) (w 0x15e21e2c04d071d 0xd2c243c3f707e6 0x29401580a28697 0x14462888540897b)))) (q (q (q (w 0x1182328c1ab0551 0x191a329c373019e 0x341b44a0f85d6 0x11bc27884eb0162) (w 0x2482528c05b08d6 0xef427d4a618a1a 0x137c49144fb89fe 0x294015808489ff)) (q (w 0x10942aa4b4d8146 0x2b625cdc52916ef 0x18b2602c5df0c62 0x101c1cf4c0f8ce6) (w 0x16dc31889ee983b 0x15262a3854893df 0x11ca610c6770cb9 0x31cc4d94c8789e6))) (q (q (w 0x2d465a882fd170e 0x1df63be89d708bd 0x322e3b2891d08f5 0x14f2646c4df10b1) (w 0x18444904c8b9916 0x1d9c4b68b8905ee 0x2d42647c4d70a7a 0x19d43164b518cf2)) (q (w 0x324e3558ba49923 0x32563038a8b0a85 0x116c4b68767147d 0x32664e18bc0992f) (w 0x326e49086111915 0x3276345872506ed 0x327e14d8a950331 0x1cd2114c22d0451)))))) (q (q (q (q (q (w 0x2982650c0f301f2 0x1242530cc8b0c22 0x36439a4ca38896 0x2e0454d4ca581b6) (w 0x1640db4b8184ee 0x32a60ce82ae994f 0x199a655ca370a79 0x25ac2bc4cad8bca)) (q (w 0x156449f496b88fe 0x32be225846a927f 0xd4a658c2d9026d 0x4ca1a9c1551746) (w 0xdf423541118222 0x277457a4cb38946 0xc6c2fa4af5923a 0x32d620886068beb))) (q (q (w 0x2a4a2fac5f514f1 0x13cc3314cb7894a 0x32ee093813e9973 0x290a4e4c9c908b9) (w 0x3fc6514a4382b6 0x124c2938b12997b 0x9dc595849f01fe 0x33062ac8566997f)) (q (w 0x140c661c4471915 0xd442a74cc58996 0x331e29284250a9a 0x12ce25684b308b5) (w 0x11b2620cc410e11 0x422664c46b006e 0x142c5504ccb8192 0x33364e2828a9543)))) (q (q (q (w 0x333e21a849d0a99 0xbc4668c4e50819 0xd941af8a3499a7 0xd8c06b845c99ab) (w 0xdf42374cd786be 0x2b7e56f877e99b3 0x124266dc6a30efd 0x123a66ec48f080e)) (q (w 0x129c27c4cdf8936 0x1e9c380828a89f3 0x261624f898499c3 0x338e23683e508dd) (w 0x15e2672c247066d 0x13c42394ce7961e 0x33ae351828c99d3 0x33b6246805b091d))) (q (q (w 0x33b24f8c9f10ee9 0x1802677c44b0936 0x2cda2b2c565122e 0x37248bc36506c2) (w 0x321a678c007001e 0x286a2b6c92f0ada 0x2f7a497c36306c2 0x11ba679c44b0932)) (q (w 0xdf42394cf581ba 0x130e2e584c299ef 0x279a105c20b0bb5 0x19ec4d849e78a42) (w 0x33ee666845c99f3 0x197267ec9bf0515 0xbbc52c4cff8c3e 0x176e10485da94b3))))) (q (q (q (q (w 0x2b9a680c2f11641 0x12843164ae78c62 0x341612486069a07 0x296a683c9630cd9) (w 0x10141d74d0992e2 0x3436286853c9a17 0x123a657c37d195d 0x19dc4d24d0f88a2)) (q (w 0x344e31382aa9a23 0xab268ac4f308d5 0xef42984d17835e 0xd8428684789a33) (w 0xad414c4d1b86c6 0xad40c98a309a3b 0x348648b88a29a3f 0xeba691c2eb0665))) (q (q (w 0x5c39d4d2580e2 0x22e645c8013001a 0xe1a128c25104b9 0x292a12ec03708d2) (w 0xeda1c3c4d9149e 0x248a234c3dd095a 0x103a527c4d70c62 0x18c41a6440f884e)) (q (w 0x36434d4d2789ae 0x11444f3469b889e 0xb3c0f349e789da 0x34a6330865d0412) (w 0xae019802b0399 0x34ae01a802d0399 0x28123d5c7ab0515 0x2622502c63105ee)))) (q (q (q (w 0xfcc1c8498989e2 0x20ec33a880a9a5b 0xcdc50c8bb69a5f 0x24cc5c54a198492) (w 0x34ce4cb88329a63 0x265c69ac59b1065 0x1d945504d3782ce 0x142c69cc911123a)) (q (w 0x34f62d088029a77 0x19aa0eec81b03ba 0x29f230dc61b0f92 0x34fe0728a9b061a) (w 0x350628588171a76 0x199c12486311a5d 0x1e1c37587cb176e 0x200c2ef8b6d0f16))) (q (q (w 0x16342d08833104e 0x3504253862d0b36 0x208c0b381dd0a16 0x137c3bb41dd856e) (w 0x7762ca81dc8eef 0x26f414c80b10e29 0x286650c88329a5f 0x207a6a0c4a9181d)) (q (w 0x77615b8d4103ba 0x1c5a631cc630211 0x20ec17883331a62 0xc3407c87e103ba) (w 0x3fc40d82b71702 0x25b448f8a669a63 0x139417881090d72 0x34c438a80db102e))))))) (q (q (q (q (q (q (w 0x77441d80bd0162 0x19f46994d3181ca 0x16544114d3382ce 0xb640ee883b1a66) (w 0x350e15b82770532 0x350e6a1858d104d 0x350c6a2c4a90c59 0x2d544194d43856e)) (q (w 0x16842cd88231006 0x203e415880f0b2a 0xa6416c8d43103e 0x20ec15b82771a62) (w 0x34dc411482b83ba 0x209c16c81dd1076 0x58c4168a850366 0x2d56415880b0b2a))) (q (q (w 0x34ba698c49f1525 0xadc13b805916aa 0x243c68487cc96ab 0x32dc06f4d098a3a) (w 0x3fc40d8d09103e 0x26f414c80b10e2a 0xc7c1908a850fc2 0x58c5aa82a9061a)) (q (w 0x20ec15b8277105a 0x20ae415880b03ba 0xb641868cd11075 0x2a1440581dd1536) (w 0xadc4158b69105a 0x34cc4114b5582c6 0x203c2ca862d103e 0x1c540da8827094e)))) (q (q (q (w 0x2d5440b80d901b6 0xb64542880b15aa 0x77441d882d02c6 0xadc13b82ad16d2) (w 0x43a38ac82b1536 0x166c50c480f8d7e 0x29b20e5c1cb1006 0x72a50cc06b048e)) (q (w 0x1c5414b82ad061a 0x20ac54d82b704ee 0x1dec3de876c8397 0x20cc40f85b7180e) (w 0x208c318867f0d02 0x202c18d81e7032a 0x2da40b18a9b0396 0x1c5414b882d1056))) (q (q (w 0x77441d82b704ee 0x207c26b881694db 0x191440d8d31136a 0x1dec49987bd172a) (w 0x1f841868c070eea 0x79c0ca86310642 0x2a6c0e5880b0636 0x20b44158b6902c6)) (q (w 0xadc13b8715052e 0x1f8653681dd1076 0x208c3f085b71a69 0x58c18d81e7032a) (w 0x20ec13b829716d2 0x1c544158a9b03ba 0xadc0e5880b105a 0x72e2db856682c7))))) (q (q (q (q (w 0x21da0b1c163106d 0x3fc4d541dd81b6 0x1f8624c8c7e8e2b 0x43a40dc98708f5) (w 0x189c14d481f80d6 0x112c24c8cd89057 0x21de3c2857a905b 0x2c1a4c3cb830af5)) (q (w 0x142c58349ab8a02 0x137c2a149b58c62 0x2d562278b5a94db 0x208e41185b7180d) (w 0x11c25adc0c90519 0x2d6c4034b8386fa 0x5a60b2816902c6 0x201a4edc2d913b5))) (q (q (w 0x2b720b1c163155e 0x1a8c3c54807817a 0x2b762538c90955f 0x202e4058b5b8576) (w 0xcca63fc4050aad 0x128c2ab4cb78626 0x184450d4cd1886a 0x150250dcc3507e6)) (q (w 0xaec6484d098822 0x20cc124880a9a5f 0x1654411480b8b36 0x20cc5db880b1076) (w 0x1c1c3bd86e70b36 0xa420b4cd3d02d2 0x135c34f480b85d2 0x209c2fd857a8d3f)))) (q (q (q (w 0x70c2ca858d180e 0x20cc0b5816502ce 0x1b9c38089dd0b36 0x168440187070ef6) (w 0x5a40b1881682cb 0xc7c157416382ca 0x59e5878b0682cb 0x156a0b1c163106d)) (q (w 0xfb4105416986ca 0x82e1f2825c82d7 0x2e0212ec5ff1845 0x112c66f4365856e) (w 0x200e24c8cae8ab7 0x11a240bc2b5111d 0x128c3d444698b4a 0x208e00a8b548f53))) (q (q (w 0x2d7a413c49d198d 0x16945e248338566 0x20ee1e889fc906f 0x1ea447c67b1485) (w 0x914543407b81aa 0x27f615b8b1281ab 0x38a521cd31197d 0x14ca070c0e10012)) (q (w 0x290a071c52f0786 0x1d43ee43c3856e 0x1bc454407590ae 0x2c458c452f90ae) (w 0x290e0c68c268a67 0x2a1e26484d5076d 0x2fb251ac5591469 0xa32589c163018e)))))) (q (q (q (q (q (w 0x1940e24b19830a 0x58c64e4b558346 0x116c4e2829096bf 0x197432f84c705b2) (w 0x2e062ae8628938b 0x155a5dbc3e70cc5 0x336c2b44bc5886e 0x10d42a94bed851a)) (q (w 0x4244948910980f 0x184c30c8a649253 0x173c183866294cb 0x10d4251854c9847) (w 0x32be02181a4993b 0x288a65fc0e908f5 0x244423c80e90716 0x36c63d4a2382c6))) (q (q (w 0x331e26f87de98f7 0x1542517ca2f1691 0x86c3034c7f98fe 0x18446564cdf8422) (w 0x34ce24b8d14995b 0x2c1a69ac9150f29 0x9dc68e4d3792c6 0x34f617786489a3b)) (q (w 0x16602c805d0925 0x159c1ec85bb1351 0x2c5a6a1c1630ad2 0xdfc6924d47872e) (w 0x18dc28a86669a4b 0x53e0ab814e9a93 0x352e076851d1035 0x26a26a6c7330721)))) (q (q (q (w 0x353e0b185150a36 0x246a4d3c9a70f81 0x188c2384d5184e2 0x15041e8853c9aa7) (w 0x2cbe0b18b2e9aab 0x28923d6c1630f59 0x58c4224a2582c6 0x1a2e0b1868a908b)) (q (w 0x1a3a002c1630009 0x58c5ae468f82c6 0x1a660b1869896bb 0x1a5a348c1630d21) (w 0x58c379469782c6 0x1bd60b186f48de7 0x1a52378c1630de1 0x58c0e9469582c6))) (q (q (w 0x141e0b1850683a7 0x30c235ac1630d69 0x58c4d44c3182c6 0x30de0b18c369353) (w 0x30a25cbc163172d 0x58c58e4c2982c6 0x30b60b18c2c963b 0x26120b1c1630f55)) (q (w 0x27944ba47ab81fa 0x1d826abc3130a26 0x11c34c47618dee 0x494062813f0282) (w 0x35541fb83b701a6 0x1b3c2d3853d0a82 0x11e38f89710e2e 0x27843368333114e))))) (q (q (q (q (w 0x3166ab83130a26 0x31aa069c6970de5 0x14f4448888d098e 0x25b44b88d1b19ae) (w 0x1c6438f8047123a 0x2f406283330e2e 0xc4c33689e11aae 0x3444ba40478a26)) (q (w 0x230c0be8848818b 0x5065eb87ce824b 0x171a023c313008e 0x156451a856707b2) (w 0x177c4c34bd782fa 0x1a5c36b49878ab2 0x1b740d24d1b8312 0x146c3364d578de2))) (q (q (w 0x356e24f8c0e9ab3 0x357628184c91911 0x1dba6afc50b0cd9 0x235c00b800d0026) (w 0x358e34c83b69ac3 0x359622980f7091d 0xa325dbc3e5176d 0xf841d74d6782fa)) (q (w 0xde46718cc9005a 0x35ae310865c9ad3 0xc226b6c0ed1251 0x29e26b7c1d503be) (w 0x140c39c4d71856a 0x35c55d4d738a12 0x2aee48f89bf09ca 0xeba48dc2e91235)))) (q (q (q (w 0xdfc2398d75805a 0x77615a81dc9aef 0x35e62d685b30cbd 0x35ee39c87230721) (w 0x24cc6bec631124d 0x27be2ef89ee9aff 0x19a44878519165d 0x2a8e551857e9b03)) (q (w 0x1e8a6c1c5bf1351 0x6dc15447a392f2 0x36160608b1c92f3 0x329e1548ca70555) (w 0x25e256fcadf0acd 0x13e24bcc36504ee 0xefe1e483bf0952 0x35321e4c06b038d))) (q (q (w 0x16dc30144f98d32 0x361e22486fc9a9b 0x362601b80b306d1 0x3322699c44b1a65) (w 0x123a6c5c4f30896 0x131c51f4d8d93c6 0x7c40fa8566947f 0x364610e89a89b1f)) (q (w 0x29d26c9c0fd055d 0x29946334d9589ca 0x319e1788b0909ca 0x365e13882731449) (w 0x17a53ac4d714e9 0x17e036808b01f2 0x1fea6ccc0ed1231 0x364e18683131b26)))))))) (q (q (q (q (q (q (q (w 0x27aa6cdca250385 0x178c4d44d9d81a2 0x325e0688c969b3f 0x3686520878116d9) (w 0x368e57a86b70211 0xd343b886131555 0x5d41484aab8a7a 0x19741df862c9b4b)) (q (w 0xefe33a85b30b5a 0x214a2d6c2f71021 0x33042bd85a10376 0x1f1c3e489150f0a) (w 0x16dc2ef8b07180a 0x1564318850b1682 0x16cc68188c88b67 0x163447683bf11fe))) (q (q (w 0x33040dd857a8b67 0x297a0ddc9150f0a 0x1eec3de89dd0ef2 0x1db452fc5590f6a) (w 0x16dc31885a110a6 0x23b433f88f70bbe 0x23de1868d7c8edb 0x23fc2c6876d0b65)) (q (w 0x1a046a243bf877e 0x23da1dfc3bf11ae 0x35fc3ba45b39266 0x1654471476d9982) (w 0x249a1dfc3bf11ef 0x1f2c5a48603065a 0x27743c3891f0f32 0x18c42ef85b70f06)))) (q (q (q (w 0x369e2d088529a07 0x2292636cc6d0671 0x9bc436817d05d2 0x27441868ca712f2) (w 0x369c12481b903c2 0x165447183bf110a 0x16344768b410bbe 0x2742452c8c90a16)) (q (w 0x3f46c98d8d0a02 0x21b43fd8da1033a 0x11d4471804918f2 0x23264bc886c8ff7) (w 0x229425085df0ff5 0xefc4428da70492 0x163447685951682 0x16ec2dc89a88ff7))) (q (q (w 0x1fec60788d6914b 0x1ecc18688c892f3 0x23b44bc88ff13de 0x2d0412481b903c2) (w 0x16346d383bf110a 0x1fec46b84a911c6 0x287c58341e18b2a 0x1fee6818bf8877f)) (q (w 0x782464c17d0511 0xb0c18448d78576 0x35e446b81e503b6 0x36120edc1e10c56) (w 0x21b450187a101a2 0x180c02685b9056e 0x15642ef8bf90af6 0x27743cf858d11da))))) (q (q (q (q (w 0xce438b87190e3a 0x7843158d7905b2 0x22140ed88530492 0x76e47b8b4111ae) (w 0x21b20f2c2bd03c1 0x2d040f087b3056e 0x76c47f88d7110a 0x35f20edc1e510a6)) (q (w 0x76c47b41e196e2 0x15640be81ca83b7 0x7960ce8b6c8397 0x199a161c2710511) (w 0x2ada429c50f0bd2 0x28942be486d80d2 0x235e34b8c36910b 0x238e0bf83730ad1))) (q (q (w 0x314a476c51b076d 0x127456d48f7861e 0xfcc656847891ff 0x1c36386831892f3) (w 0x287e08780690d2d 0x2b6e31984ad0c89 0x2e925a0c92d0519 0x2dc629e85410996)) (q (w 0x303e07480ef0d31 0x191a656c0690d21 0x26a46bcc63505c6 0x364e3188b069b0b) (w 0xd6a6d3cba50a81 0x10dc2a94da98572 0x76e0ed88fa9b57 0x23ee188830f0de5)))) (q (q (q (w 0x249a6d4c3211b51 0x5dc3d64dad9676 0x6742bf4daf8522 0x36ce307857a9b63) (w 0x15026dac5df160e 0x8742bd4ba7974e 0x10441d74db7842e 0x36ee34b88fa9b73)) (q (w 0x303c34c838d08f9 0xdc461984589b7b 0x74413a87a69867 0xe2c60d41d18b56) (w 0x1a440e887391446 0x277448e8441000a 0x9d660788ec83a3 0x37a60dc5c30c8d))) (q (q (w 0x36fe60f8c27006a 0x2a1a6e0c06b0391 0x1340e24a87981e 0x370e077806508fa) (w 0x3716181867b15d1 0xd8407780e916bd 0x372631786669b8f 0x2c1a6e5c6350c8d)) (q (w 0x7c40e44dcd8c5e 0x37460108b5e9b9f 0x374e07480ef021e 0x42c1fc80211459) (w 0x840874dd588fa 0x24442598dd49baf 0x110422d845d07ae 0x375650788828967)))))) (q (q (q (q (q (w 0x202a6ecc5a50b56 0x21ac13a4ddb82fa 0x377628a88ec84eb 0x377e17381830521) (w 0xac26f0c4d108b5 0x19ec1ac81ff14de 0x1c4c18c4a6f83b6 0x306e1778c1a8e27)) (q (w 0x35241c885770f4d 0xe4649983b50962 0xed61c581a11351 0x26ea258c1a10631) (w 0x2daa2bbcdb516de 0x312c1554b6b83b6 0x5bc0f34b6f8c5e 0xaac156831b063e))) (q (q (w 0x8dc3784c4b83b6 0x5dc17382909bc7 0x300e31c8c029bcb 0x19ac1fd8637076d) (w 0x9740e44de78cda 0xa440fa85c684bb 0x29ba6f4c17d0f2a 0xc841ab4a6f9856)) (q (w 0x37ae2f3866c9857 0x90e12182390de1 0x37b627084cf0e71 0xb0a6f1c2411bc5) (w 0xf5c5af42c385c6 0x18726f7c45b08ba 0x344433b82d91b4a 0xf6430445cb8b96)))) (q (q (q (w 0x15ea688cba5076e 0xa0c3d34da5944a 0x5c40b782a89be3 0x5dc17982909be7) (w 0x79e0ed81e69beb 0x1dca191c1db0645 0x76c51d477383b6 0x2a160ed8a849477)) (q (w 0x20ca5a1c1db1685 0x76c5a7483383b6 0x2dee0ed8b7a969f 0x289a5c3c1db170d) (w 0x76c5ba4a2783b6 0x360ed800c96eb 0x22b2540c1db1501 0x76c0ff48ad83b6))) (q (q (w 0x2e8e0ed8ba283ff 0x5a009c1db0025 0x76c639401783b6 0x29460ed8a5098e7) (w 0x31525a8c1db16a1 0x76c1a94c5583b6 0x223e0ed888e86a7 0x34a22fac1db0be9)) (q (w 0x76c1284d2983b6 0x9460f88bda83b7 0x625edc6831065 0x3e41574df7801a) (w 0x37ee0d081c29bf3 0x2ba6fec0170e7d 0x2d8c5bd40af8226 0x37da6ffc68304ce))))) (q (q (q (q (w 0x180a6fbc0170026 0xbf40ed4e018f3e 0x3400b87349c07 0xd5c18d81da9c0b) (w 0x76c4d9435d86ba 0x26ce1ae82fd170e 0x11f2703c3e30cb9 0x184c1444e09808a)) (q (w 0x340098dfc8513 0xb6c17386f29bfb 0xa2614486489c17 0x38360b8816d0535) (w 0x21ba707c5590ad1 0x16dc2b54e1181a2 0x5bc57882ac8ad7 0x95412f81e695e3))) (q (q (w 0x626122818884ab 0x35c212fc0ed1995 0xc940f34e138326 0x380c6d44325864e) (w 0x15040308db89b53 0x18cc25c4db9821e 0x38560148dee9c07 0xcc2057c273015d)) (q (w 0x4c7024e17847a 0xa41738d1a9c0b 0x386618d81e69a37 0x181a70dc3731ac5) (w 0x9dc68b4e1d8bc6 0x303c1f983b69a2f 0x33c2a08bd91aaa 0x20f21f9c3610a16)))) (q (q (q (w 0xd7270fc16d184e 0xd7633d81591b52 0x273a6d4c2d703cd 0xc1c710ca27064a) (w 0x386618f8e189c47 0x389607980f90edd 0x30ca713c5e70cd1 0x38a648a896d0ab2)) (q (w 0x38ae29185291bed 0x180a716c1350661 0x15845af4e2f8bce 0x117414683d70052) (w 0x3e407988a88ac3 0x38ce54586069c63 0x25c448883f308f1 0x33021f9c441147a))) (q (q (w 0x25ba71ac175122a 0x25be2208aa109b2 0x3882550c63118cd 0x2a844828299152a) (w 0x38c468b88f10ab2 0x347c473883904ee 0x183c4224817902e 0x2b94601866d0802)) (q (w 0x24543e683350286 0x5d410787210da2 0x1d743aa8a3d05b2 0xa6414d8a2709a2) (w 0x3b4482895b1222 0x1ffc28e8313126e 0x110468f88e7102e 0x205e41c88a704ee))))))) (q (q (q (q (q (q (w 0x2a8631882f11601 0x1aec2bd8caf020d 0x2b9638b871b13ba 0x1e743d28caf1649) (w 0xcd447d85bb0c06 0x1b742ef855915ca 0x2602572c7390df2 0x1fe271837100fe)) (q (w 0x2c0628a851b15c9 0x25ac268838b15c9 0x156403f8b0112b6 0x1f742ef859911ce) (w 0x8cc12a82531202 0x6ac1138d2b11e2 0xb6451382ff041e 0x6e40728e310912))) (q (q (w 0x241441c88a704ee 0x36a2113c4411542 0x2cc1928b6b139e 0x12246b880df031a) (w 0x9dc22b82271c46 0x110455089051072 0x100401f8d628167 0x117433680210226)) (q (w 0x1f34083813f0286 0x28f436086d112da 0x138c268875d0eaa 0xc4c076895b1222) (w 0x205c05987ff0a3a 0x168445380cb0882 0x2ce0588b7c807f 0x275c3df819f1a39)))) (q (q (q (w 0x307c48284e51612 0x240456588e6844f 0x25740cf8dff1c26 0x275c28587bf11b6) (w 0x18c42728b0912b6 0x2c546df8139120a 0x39405880b31152 0x89c41c847508ae)) (q (w 0x273a059c4411112 0x67e1808a851c32 0x67c6b8818d1895 0x9dc41c88890166) (w 0xfe065803f0b42 0x28f43c387cd1b69 0x168443840b38eb2 0x256a01fc03f033f))) (q (q (w 0x94e285822789b2 0x21c212ac59911cd 0xfc15ac2bd056a 0xbfe4a08b48807f) (w 0x2a0a40bc4411a01 0x16dc4a0c4e50196 0x10ac21987b09543 0x2b962868c8a8867)) (q (w 0x1832580c5290f61 0x32c55645ef8bde 0x2c9605287dc9613 0x1ed25bec5df1675) (w 0x1c843d24c679afe 0x4d609a8e2e995f 0x2722680c1eb0c05 0x360a4e4c37107ba))))) (q (q (q (q (w 0x1efc3224d178b7a 0x34ae2728b089a3b 0xe345934d718882 0x360e26c8aac964f) (w 0x36a627684f51bed 0x35ea576caed007d 0x244423e851b008a 0x110435c87550216)) (q (w 0x384e1888e2c9bff 0xa446ef818502c6 0x1c643e387510d46 0x2412710c45d13d6) (w 0x8f47174aed95da 0x24446de88ec9c47 0x2bb2476c4411bfe 0x37c43a34aed8b42))) (q (q (w 0xeda6f8c45d1396 0x275c2594e2d981e 0x1c04384891d0d7e 0x27ac35c810a9c6f) (w 0x38e66b18029003e 0x355a71dc9bf1235 0x25cc19c4e3d8622 0x2cac1b449738a86)) (q (w 0x390606b896e9c7f 0x3e439f4e43807e 0x133c4d44e4581e6 0x10742a14e4789c2) (w 0x392e19382b09c93 0x256a726c2e919f5 0xe2c6b14e4f8a16 0x390446d4d63871a)))) (q (q (q (w 0x37bc014845c9ca3 0x394e4df896d051a 0x236a70dc3711c35 0x222433d8e558a16) (w 0x38ec35c81089caf 0x37c47104e5981a2 0x386c6f8c6170c26 0x16e47114e5b84e6)) (q (w 0x1a6434883b70de2 0xb9c16d86a31632 0x386c22e8cfb0ea2 0x39643cd80e919f7) (w 0x3442208e5b1c76 0x38240854e1b807e 0x382607786b90eaa 0x1be417488fb18c5))) (q (q (w 0x25b46ef845d06e2 0x386c0778e09137e 0x395c06888a70882 0x146c33b8901007e) (w 0x318e57688db0a2a 0xa4413984e31c71 0x229c174891b1612 0x229c2208e3701a2)) (q (w 0x146c01f8e5701a2 0x386e6318aed0a2a 0x2a5a711c0d11c99 0x346e068828b1a36) (w 0x1c244eb8dd71bdd 0x394c35c8e231a36 0x34445381b90882 0x318c576803f1cae)))))) (q (q (q (q (q (w 0x202a6ebce1b01d2 0x25b422e8def0052 0x15e43c587830d46 0x185c2c388f10bbe) (w 0x386c07484771bae 0x395c06888a70882 0x236c33b8901007e 0x375e63188e715da)) (q (w 0x1b6414881891565 0x116c1eb83b705d2 0x382471b896d08ba 0x318c6eb800101de) (w 0x19dc480851b0a2a 0x229c0dc844111b6 0xfc5768e5701a2 0x116c1b98a868003))) (q (q (w 0x18220c4c44108ba 0x142c00046d9847a 0x318e06889288003 0x1e6c67d4dd7807e) (w 0xce267dce5b1c76 0x26fc47d8719048a 0x1a5c174891b12ea 0x344220845d06e6)) (q (w 0x181a70dc0ef01d2 0xa2c4bc8d59065a 0x1a8c48e89330f3e 0x386c3a887470e9a) (w 0x3a40778cfb0bca 0x110401f80d11bae 0x69c11e821e92f3 0x288c37988fb07fa)))) (q (q (q (w 0x1d5c36d8ddf08f2 0x1f2434786970d46 0x37c433383730f9e 0x17944bc861304e2) (w 0x6e42208cfb0762 0x3bc074803f01a2 0x23ec30d41a79bae 0x1a5c22d8ddf0ac2)) (q (w 0x11e210fc45d06e6 0x87c380891d0722 0x116c1b98c0f0e66 0x3a4068844108ba) (w 0x19aa10fc63701de 0x24cc6ef8b191b76 0x87c3a887470d46 0x18dc07780e901a2))) (q (q (w 0xe462f389d0843f 0xff637988fb047a 0x377c0c185bb113d 0x37c41b9869707fa) (w 0x69c10f861704e2 0x11046eb80e901de 0x36d20d3c03f01a2 0x161c47889bb1c7a)) (q (w 0xb6c3a389dd1266 0x346c145845d05ce 0xfc06881b90882 0x19dc48081a711ce) (w 0x2bb446d867b1112 0x3bc07488a70002 0xf5c55b8a2c843f 0xff41c588f087fb))))) (q (q (q (q (w 0x116c1eb85871ba2 0x1afc4eb847908ba 0x11043808709123a 0x158647380d1114e) (w 0x116c6f7802107f9 0x1f1c360896d08ba 0xefc583838b0f9e 0x87c309858711e2)) (q (w 0x318c07480ef0ac2 0x239c01f80d10882 0x222433b8901034e 0x457688db0cf6) (w 0x161c478421f914e 0x12ca1fec637160e 0x25b43ab845d1ba6 0x1f3c3e387c90d82))) (q (q (w 0x239c10f83b307fa 0x19dc4448901034e 0x2bb422088db0cf6 0x401f80d1114e) (w 0x2c64543853c843f 0x1d444b686a30ece 0x1bca0c4c0d10312 0x1a5c16d85630db2)) (q (w 0x2c641458a9708ba 0x1a8c4b6879f1bbe 0x15043b887670ed6 0x34422081890826) (w 0x87a0c4c0ef01d2 0xfc2208001070e 0x13b427a87b08003 0xff618989ba843f)))) (q (q (q (w 0x1ffc259c51d1ad9 0x1bd411d832e8ac3 0x1c7c6ef8d5111f6 0x34435c86bf137e) (w 0x19c607423b85d2 0x1be411d8109021e 0x344220807f076e 0x1fe28a851b05d2)) (q (w 0x2443668111029d 0x116c3d880e50ea2 0x131c27684f51612 0x1fc3ee81571b56) (w 0x34445384410a02 0x23ec197407f85d2 0x377c09b80970223 0x1b0435186cd021e))) (q (q (w 0x1ec3a886970e42 0x1ee17480d108b6 0x69c04bc59f1201 0x44538aed00fe) (w 0x3442b0803f11b6 0x258c333407f807e 0x184c72d85e50826 0x3bc2208d5d0312)) (q (w 0x53e068850b1252 0xdda03fce4300fd 0x385414841898dfe 0x69e4df896d13d6) (w 0x95211dc3390e32 0x16ec04b407f80fe 0x60c14786170ace 0xc5418b81270de6)))))))))) (q (q (q (q (q (w 0xedc0448143027a 0x18c03386990d2e 0x1a8c0578915020e 0x1d743aa86c10da2) (w 0x256c48884e309a2 0xfc06888a70882 0x1474076888f0fba 0x20e415c835d0ffe)) (q (w 0x49e576807f1112 0x1174031806716bd 0x1b04057896d020e 0x2444271875d0eaa) (w 0x3b4068844112b6 0x1f74453803f024e 0xd743ff851d111e 0x1fc44488390572))) (q (q (w 0x131c556406395da 0x18e03188da80cf 0x1d9c29d841d012d 0x1f7452584d912da) (w 0xae44d9844102aa 0x89a04bc50b1072 0x25c3ff80af81da 0x222403180d10a16)) (q (w 0x2bb401f800100fe 0x9347198a628003 0x1e1c2bc403f883a 0x335c594891680c7) (w 0x3bc1c68da2812f 0x18045458540820f 0x4f651e8478824f 0x15da113c98308b5)))) (q (q (q (w 0x2774499847b01ca 0x358c1df432f923a 0x176229dc61304e6 0x152c5744561967e) (w 0x19822b1c3031502 0x28f426387cd1b92 0x7fa30dc91112b6 0x95c130863d07d2)) (q (w 0x207a130c3591746 0x2e921f4ca631212 0x14e40d086390e26 0x36d458389bb1a92) (w 0x25b44ee89330ece 0x142c220845b0e8e 0x358c5fc45398bbe 0x30c3e687891a92))) (q (q (w 0xab236cc50b07e6 0x75406f81b70162 0x284c4de86ff96fe 0xaec1818277183e) (w 0x238c36c8aa48e27 0xcbc3a387751866 0x217c433886f0ab2 0x1c4c434883f10ba)) (q (w 0x390415d859b0b2a 0x110422b850b0b1a 0x185c4e546d98b42 0x25e6254884a92c7) (w 0x38124c1caff1221 0xb641484a8789da 0x2a5c5578b6c9517 0xaac157826f033a))))) (q (q (w 0x39407687f30642 0xd6c17e8ba2954b 0x2bfe1908155115a 0x92c085cc450215) (w 0x1fcc57f87d900d6 0x5f45528c630a3a 0x234c46c88d10bbe 0x12a42cd85951042)) (w 0x19d415d862d01a2 0x3b428e89828fb3 0x25e42c687d8954b 0x1f6633a82bb0c5a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116985623434682453),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(21,6789194545579405975685),(31,4169459609949992132625),(35,436884902009806879),(36,1026920227353051177),(44,999917878961823879),(47,891803996355960967),(49,1914090321685004358),(51,995342252396167188),(58,136348636086288),(61,144296506944116851199413002845827518046214),(63,9150346227176918655041),(74,186925366026322),(75,508963388446498869),(79,569516497928918057327430647957),(86,1531274456545288211),(87,3579091736499086155796),(89,1544796801508032550),(98,3136239260595290284082),(105,262463237744553761983627837444),(106,563012082002829357),(112,14228553877),(113,123160269340830),(122,74961370777932934717628548),(125,136353871487108),(131,495452589698220039),(133,1771072098453525004296),(136,122113314174702019414458412),(145,14631198875),(146,8412679160296561352741),(147,4169459615997507649616),(154,14094969864054763257903),(158,1932095923027591238),(160,210560839303228),(167,2292174759029923264003905579130933),(177,51177427936563469212387987540404125700),(178,869295894897672342),(179,1616859344019447902),(180,218259904036963),(181,138554573168781),(195,10773132750418941878276),(196,1787984032748314628),(197,10773348927599370608644),(204,1026915284316102788),(205,9150566957439561900175),(207,12080980020),(210,1324083581899038726),(211,69288037731723697135210547218877661190),(212,1324114368627269638),(219,1035923583082487942),(221,8539926918379562255679575762018345),(224,1261034836450385940),(229,107599010140683813456879657),(232,4605244096116613686030880140575284350716788740),(233,1769972931565568044),(236,8412562077158187901096),(237,869296994543542434),(238,959366238378991749),(240,37783101291024319976538160),(242,1612380483202375781),(243,102266259734690),(252,126034501461787381667758092),(255,77380587498732848208527522),(256,1121520016703365304),(261,125359158239381),(266,108210667235642776568184879),(271,1139547060267884750),(272,9445602261634188050582),(275,27808430166953311500271636),(276,131403989008559),(285,136127071479151615348380507626423160291334),(289,14610330271413866733609),(296,6004321182253853368238137487466502),(297,436896998315180052),(298,16644382820),(302,901309813685691789857815560200),(303,153937466794015),(304,42540427909027166555538650144137543825),(314,3651068964468805915670577011679236),(323,27807507699143586621849612),(324,114859316620739711664037924),(346,12416524340),(353,1387177408666705956),(356,1711436585461653596),(358,1270082716897075218),(362,76171587928187214358814888),(383,13614260143428863828028),(401,869299742987010207),(402,105014904504479),(404,1134993975838253151),(407,124828379785992976454049874),(421,13209454080476299665487),(422,549499634189058140),(425,477902286077402023408285507729),(430,76472859994754359093379231),(434,136901949825159),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,1459212463857246212),(443,1459221259950268420),(451,436900846606368821),(455,1468220762757849094),(456,4169387534761620537391),(463,1035945575865442438),(474,144296839210555928168030771995941166981159),(475,15053020595190753755202),(477,923326993851793540),(479,36876406926329292692013126),(480,932334193106534532),(481,75264044999736403487424647),(482,1468220762757849127),(483,986377388634980484),(484,1333091880732508177),(485,119860593524899),(500,4169401061502011736081),(505,129661205300313452152791061),(510,14093821435703147896863),(518,563000535318773820),(519,8781650092015765151889),(529,277330608654923736974124138512),(535,972890232742617221),(537,1117016417277452433),(564,15053034108739421585474),(579,1612345298024800335),(580,846777897163571333),(600,787360997186823931637027627038),(601,47834460315668),(603,1878030185027371028),(604,126035018123768025208995866),(606,7674638256168252850309),(609,9445872508951535780027),(636,30830486412040401280090116),(637,138553499295956),(639,563017030879158366),(643,6896281739058667973788143892611076),(648,1585320400517718047),(663,1116972981131706408),(665,972895730300788883),(668,1260136400556332752674887130236176338436472852),(669,1260136400556271900494315907447956051419619332),(676,9335178524913900683425),(685,1121518367436087446),(686,15436906723),(688,5192923328738999991462708691435680),(689,42540427879315699803782036713870000290),(690,34156213174253781957345348),(693,13134644792563807584292),(694,633901773121827542679561085076),(699,115465624470698664615796830),(726,563012082606710825),(727,131957436039342),(728,227056533618739),(729,1860091657854001255),(738,2271899778577775274351287710793772),(739,13429788193594314162220),(740,13429788191944442740780),(741,6247608628430823146992894694826004),(748,1080994217999302828),(749,1135039063399170237),(758,15053047628335000698926),(759,77380144848943670346776751),(761,131957436235982),(762,7121303503347157213361),(763,131407076245678),(781,5192923313018278259919582031691796),(782,77380587570812985120686244),(799,138555311210682),(805,1711436585126035516),(806,37783433323428591448727593),(807,210013029539887),(808,855785096216961193),(809,1531279404817883141),(818,18791702536),(837,1751936540138848260),(838,3394583760612337287176),(839,1769950938648330244),(840,1787965337157812228),(841,1711436586065559605),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,959366236768223379),(846,15385147558008749203476),(847,4612122914324513988628),(848,3579082729298489475120),(849,3547445),(850,188572754493532),(852,3318029),(853,3350797),(854,3481873),(855,3547409),(856,1787960941393371154),(858,25994340227052891329839108),(861,3449113),(863,3514649),(864,3547417),(866,3350811),(867,3416349),(869,3514653),(870,3547421),(871,3383583),(872,3547423),(874,3252517),(876,76473745438427011365920853),(878,3252519),(882,3449129),(883,3481897),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(891,14794766178158820032578),(892,14942340130748496445506),(894,1878068121400131634),(895,569516497928918056777674825860),(897,1265544484197122068),(898,11400650838089163833364),(901,14056905428455328612372),(902,14462535618802949144606),(905,626472923997202640947702571176),(906,968375086901174407),(912,3547457),(913,3252551),(915,3318085),(916,3318087),(919,3318097),(920,80273342496875),(922,756685010740740136),(923,1026900988382969956),(924,14610298737421724516418),(925,954843394345042004),(926,864771401797632064),(927,1134987379439861884),(928,72539681652918763341316112),(930,1080944183911415920),(932,1535789602723168304),(933,671105069659865153),(935,27917451272),(937,3579091739247999860806),(939,3449175),(941,34155954856778657585217574),(943,963850593599782998),(944,12876304794493026664514),(945,1035908187637710950),(948,563003286044246078),(950,37783101313563211451580452),(951,1008886589873487968),(953,1040435979876663446),(955,563017030140936257),(956,3449189),(957,3481957),(958,13171389646529085603860),(960,2941225),(962,3449191),(963,3481959),(968,12064648055249806393410),(970,107605761626495690282967060),(971,175930249584699),(974,34156213174254881468710950),(975,3481969),(976,15385039458423552778281),(977,1661881595122647120),(979,1860053722890649650),(980,9335065928322052685958),(981,1121520016703504543),(982,51177427936563469212387987541813526534),(983,68915560935102388437680265),(984,136354073264332),(985,4612194980714980483113),(987,1715933587817988144),(988,11843372695856515293204),(993,28412155116925685023932436),(994,562996687028002864),(1004,626472922631873299736764784693),(1008,118211795656837),(1014,711649014467035166),(1021,4612194981816908169281),(1025,125908847091925),(1027,990910679572062229),(1029,1387144422915080212),(1031,28789866504),(1032,4612194980714644938793),(1034,77380587633869427754893516),(1035,68725315903553),(1037,14094852763866106617878),(1039,153934379515921),(1041,7969952807730374049939),(1043,8302025743298712838329),(1044,633901773527669425848832401556),(1045,950360688592978068),(1046,125908511531156),(1048,103366241058964),(1049,9445818439364506828960),(1051,307042076661112988414421516332),(1053,4612235513113841639501),(1058,59152694578462176571797440854736879652),(1065,1720442134777831503),(1071,1080990366486618164),(1078,153935184994309),(1083,1896075923175522342),(1090,487301963791058876397327476192998517260292),(1095,9335065917328412917905),(1097,63777626147688221615734916),(1099,77380144799411771899838671),(1101,42540427933789595742189732397735125202),(1103,1391671665264181284),(1104,175934544551984),(1106,2292182188181463838263381710028846),(1108,136349240836228),(1110,77378373745326614956474513),(1116,981901280825409620),(1124,11363649245956354228265),(1131,2150098845719447346883892655210500),(1137,13134536697925339521029),(1142,4639020525186414033699170577012752231126155268),(1147,210014103412795),(1149,1819512527936544812),(1151,8302025743298779676831),(1155,12618036870511105556559),(1156,2892057),(1157,4612122919273994035222),(1158,104465954152598),(1159,210015110283326),(1160,1540282755446382614),(1161,210013029818430),(1162,3416421),(1163,196820165517379),(1164,423386198426435592),(1165,1387155418836803634),(1166,3383639),(1167,3416445),(1168,4612235510914550038588),(1169,4612235516962065334364),(1170,4612235513113774637133),(1171,1720442135448969278),(1172,423386199433068564),(1173,1265563178176757782),(1174,1540282755446104086),(1175,188022998622275),(1176,1531274456680013844),(1177,3383679),(1178,3137917),(1179,562997787881906207),(1180,123709488226454),(1181,153937332322312),(1182,972894631594729605),(1183,13134644792563942072388),(1184,563017030879060050),(1185,37783433377478385121067088),(1186,169328817643570),(1187,169329153187890),(1188,169330361245749),(1189,194071185047614),(1190,228705801322558),(1191,1157564209166024768),(1192,1157562001754161216),(1193,1612349146651205702),(1194,119309091897396),(1195,119309897203776),(1196,4612194981814492184624),(1197,3468402264857574031380),(1198,1116981224716894238),(1199,3121473),(1200,4501514517374382620764),(1201,30528513261094473547677716),(1202,549490835948290108),(1203,3449141),(1204,226505905651792),(1205,33249260510085932839911446),(1206,3416405),(1207,53332153114644),(1208,3514721),(1209,3579082725450198777904),(1210,2398355985748044693524),(1211,1391648023146627120),(1213,1040450275608510614),(1214,210015110414430),(1215,3449173),(1216,27808430166961558508437516),(1217,3468379745755697676296),(1218,9187491976835109216406),(1219,4169428086951623770150),(1220,1013428677710069965),(1221,210015110414398),(1222,228702781145136),(1223,3137857),(1224,226503757905968),(1225,210560839303216),(1226,549499632041312304),(1227,4612194981816908087334),(1228,19647332235247981995261972),(1229,1585320401323090000),(1230,990910679573176468),(1231,210014103650355),(1232,3137905),(1233,3023207),(1234,9445872508951536042172),(1235,1715907196317302832),(1236,262470492037476332793191841836),(1237,1720497661390233703),(1238,959370087072440467),(1239,968383332164452484),(1240,9445872513898734166197),(1241,77380587377133458709299360),(1242,14093875484396838723671),(1243,193520556761168),(1244,235851754487888),(1245,1720437186975481918),(1246,136901815607429),(1247,3416373),(1248,9445872508950931939516),(1249,963862685744357416),(1250,5192923331761277002917761473871892),(1251,25692699239112873404039188),(1252,30528992925989333826641940),(1253,30528992889958886600376340),(1254,7969952822025031950483),(1255,855785096015585430),(1256,495447640419844144),(1257,169878909059120),(1258,4612194981816908349520),(1259,3514709),(1260,972895730301034646),(1261,1153060607592603709),(1262,3383655),(1263,2941285),(1264,210013231210558),(1265,116010826121366),(1266,210013029646387),(1267,1139534415481462938),(1268,77380587521269540660576461),(1269,15384967400829514850324),(1270,4612194985664729186352),(1271,4612194981816908103728),(1272,1607847196291276870),(1273,140754200232117),(1274,10478313637150787272716),(1275,12349366422),(1276,3121461),(1277,563017030140600370),(1278,75264044851098923214028950),(1279,1391681012522254396),(1280,37783433282875301464145940),(1281,34155880939183128199897108),(1282,208915598680117),(1283,1017935026519163058),(1284,1445688469291941908),(1285,9445872497403912102053),(1286,208915598639164),(1287,14020088513050138124341),(1288,9482765988852080984242),(1289,9187505472788638302376),(1290,2793769),(1291,2531625),(1292,292768063391170577),(1293,115465403821309382422569039),(1294,1387154318989631508),(1295,122414069709922598025052166),(1296,175926222913567),(1297,3813571725788028250200155760373684982306095108),(1298,2150190453584585897409895756611588),(1299,1139514621721690274),(1300,1878069772278267964),(1301,4612235510914415722556),(1302,262473514794756239832709087236),(1303,940942028867029695485570416676),(1304,101167217803412),(1305,193520556744784),(1306,13134545706772720951337),(1307,194071990353982),(1308,9150584978438899777668),(1309,6789217059728782442644),(1310,3514711),(1311,193528878342231),(1312,10920927384338698674214),(1313,1139516820744937641),(1314,226505905651804),(1315,127008492937429),(1316,1531274456545771573),(1317,1531277205324841013),(1318,3579091739246523301948),(1319,563009333559541845),(1320,4564077015301645584507787325751447),(1321,4612235516959917588540),(1322,4612235516959917572144),(1323,4612235516959917514800),(1324,14020088513050473668653),(1325,193522435891294),(1326,226507784724574),(1327,115154353777909426801123369),(1328,309514329740872988338164064278),(1329,1585329197751713809),(1330,4612100396326377119764),(1331,114860497212360430753120276),(1332,9445602263833815408807),(1333,1531274456545517588),(1334,193522435891280),(1335,42540427871886547525338012638814404758),(1336,153934379532305),(1337,117658348167263),(1338,563003285440045109),(1339,4612194981816639930460),(1340,103366442524836),(1341,7748358370276404903083675552161841),(1342,53332622876734),(1343,136901345706132),(1344,5192923325110599020957758645354656),(1345,37783433354950489835978772),(1346,869298644079460514),(1347,76472860120867245636517928),(1348,1711436584052219964),(1349,1387212592636002324),(1350,4169450602750603296816),(1351,18791604244),(1352,2531609),(1353,1121520016770474165),(1354,828761849185280148),(1355,1387155418031472676),(1356,136901815607460),(1357,136901949825174),(1358,4169419059958408093716),(1359,1531332180906229780),(1360,4612235519711112765522),(1361,886432171481282684980134993958),(1362,391859898905952264),(1363,2810165),(1364,19931512840),(1365,33249039131141550169825316),(1366,414377900465373204),(1367,2941237),(1368,2629913),(1369,292766964349321236),(1370,238718270457413640),(1371,153935184723973),(1372,1711436584052031539),(1373,1878069769794977845),(1374,137454121820307),(1375,1711498158918041660),(1376,15790975927630359339028),(1377,136903425654868),(1378,563017030140936245),(1379,68725987065909),(1380,68725986730015),(1381,14020088513050473963612),(1382,1013431976379195542),(1383,1711489362825265260),(1384,14020088513050473570349),(1385,1441187618913329169),(1386,76169411045734638519992468),(1387,138551351550127),(1388,4501514521223411515440),(1389,1711436585126060123),(1390,1139547609218162872),(1391,32644723813277031559643172),(1392,972895731307806868),(1393,175930249584688),(1394,3579082729299630088214),(1395,8389304373),(1396,633901773084911518939671339176),(1397,1747442840008957956),(1398,1135000021944164437),(1399,19931496456),(1400,963871487273754782),(1401,1612349146651058246),(1402,15237506057473788264470),(1403,186925366042709),(1404,116558367203460),(1405,1153058408905760952),(1406,9445872477612233072813),(1407,77380587377133458239512721),(1408,9150598493086273863839),(1409,562996688168910868),(1410,62870636662092569238446216),(1411,1720442135448969310),(1412,50583239802902),(1413,8301827546427839053960),(1414,13429788193594314162225),(1415,3137895),(1416,1153058408905744568),(1417,222655533981702),(1418,117658348609669),(1419,1013430327178879174),(1421,118761685827731),(1422,3099395315889445421062),(1423,15385147566807594008612),(1424,68725181661244),(1425,193520556703775),(1426,74961075454363176883257360),(1427,33249260460539736580341767),(1429,109413756452999),(1430,9150431838457100951686),(1431,33551491928950896100589612),(1432,69521019982594984262156422),(1433,4612194981816907989030),(1434,1607847196761096240),(1435,1612350795918622790),(1436,1657386792527913008),(1437,1612356293946564678),(1438,9445746396616225038496),(1439,9445872500154570481824),(1440,846844077627690162641904517140),(1441,633898145016036472503902929055),(1442,77379554463065167451390111),(1443,77380144799408473029337248),(1444,14020088513050473963580),(1445,1071983720075149383),(1446,62871669684270893737582734),(1447,77378373745326614956466321),(1448,9335137974922450845856),(1449,1040435979876712623),(1450,1333122117302255623),(1451,68010268703105347361185942),(1452,1080990368634101844),(1453,139104932765889),(1454,262468981064678267941168398340),(1456,1040432680938946695),(1457,77380144655275690485457056),(1458,14942340134597927993410),(1459,8449437547608159715461),(1460,101167217893526),(1461,76473819184912146277613718),(1462,1612349146651205670),(1463,14094442976987583791198),(1464,1010265462141191375150966882370),(1465,101167016493119),(1466,7084378486152579170452),(1467,9445746397715736682656),(1468,9298239956233342033961),(1469,633893309312739995191319216287),(1470,1612356294147891270),(1471,14228299911),(1472,1126026365982359730),(1473,1031445275242807444),(1474,9335065929974743187604),(1475,1139516821281816738),(1476,1531292598487629877),(1477,1720443782971269151),(1478,972891881875767367),(1479,1135033556780195901),(1480,562997786539589663),(1481,11732683208822041722910),(1482,1720443782971244575),(1483,14647975849154721423391),(1484,118761685926023),(1485,9445746394416597434527),(1486,981897982156210240),(1487,1333157302144147492),(1488,23623114843),(1489,869296994543485073),(1490,123314603042287727034376258),(1491,123323420617485105863835714),(1492,13577312605488041033805),(1493,1130522268155822230),(1494,18790547461),(1495,1585320401255964703),(1496,15938495839774628634672),(1497,1441214007528095785),(1498,202317723689008),(1499,1153060606586691772),(1500,3023129),(1501,136349240926345),(1502,1116998822943662096),(1503,999917878962176159),(1504,563003286044246076),(1505,1585335794821406800),(1506,9445746396616224669841),(1507,7969930302377627287687),(1508,563003285909766175),(1509,53332421550142),(1510,869295895098941590),(1511,968380035106226335),(1512,118210453479583),(1513,1117010918041362462),(1514,106115490029716),(1515,7383678546518012167724833513504809),(1516,193520556793941),(1517,8892344059559182352544),(1518,1153060605445120093),(1519,1139529467276443853),(1520,851249055560073247),(1521,106115490029732),(1522,68725986828350),(1523,14610298741271156064322),(1524,13577312605488040771629),(1525,1153060607593251003),(1526,30528992813381748808515604),(1527,8117540287063797440645),(1528,7121289988699447361695),(1529,195720251220004),(1530,1117015317564457119),(1531,1139547059596730527),(1532,1612350795918647366),(1533,1139547059596730398),(1534,13208985767694482415717),(1535,106115624247446),(1536,1585329197751640141),(1537,210013029621791),(1538,4612194984565821653040),(1539,9445818456959444811936),(1540,122060220833942),(1541,968379483134885918),(1542,1711436585461653564),(1543,1842020080779714564),(1544,120960709206164),(1545,12987016794579311231025),(1546,136353669718109),(1547,208915598639163),(1548,153937332477957),(1549,14020088513049668362285),(1550,1035950524204638342),(1551,139101174407316),(1552,9335178533710866424028),(1553,9445872508950931742893),(1554,1603340847884836932),(1555,139101174407332),(1556,262470492037476332790708486148),(1557,9445602263833815285919),(1558,307042983687456031321362907180),(1559,25636462686),(1560,63472786966907651102848931733105393708),(1561,107606942186589563183054925),(1562,1720568579890094159),(1563,14905446628855839596585),(1564,108312969494662),(1565,193520556802079),(1566,1333121018260430853),(1567,127008023158934),(1568,20736819220),(1569,1265537886321950728),(1571,216195324518236168),(1572,1720568578346590287),(1573,869295895099048086),(1574,968378385436033183),(1575,972895730300797023),(1576,972895727079120967),(1577,210014103388219),(1578,8043748802220791185540),(1579,981902380337037398),(1580,9445602263833614090415),(1581,9445602263833614090399),(1582,77380144655278989489987729),(1583,51681409089595),(1584,2398355979150169522184),(1586,136353871487006),(1587,1715940185089040446),(1588,138555108892765),(1589,1121517267924459668),(1590,3579091739246523285552),(1591,69520023831396705119682694),(1592,1585335794821480533),(1593,1085473625552068770),(1594,103366442524835),(1595,436900846270316552),(1596,495449289687171103),(1597,7859209291242790887558),(1598,122060287959175),(1599,9445746396616225054880),(1600,209461327659056),(1601,972895731106570399),(1602,4169428084750654242847),(1603,9335065929974743072916),(1604,3579091739247865643028),(1605,3579091739247999860758),(1606,1134999471584419880),(1607,563003286044188725),(1608,1139547609419489464),(1609,81304430810679363213336642),(1610,4169459609949858037808),(1611,3579082729299831832629),(1612,64683730018394713165889576),(1613,37782510954696409709248534),(1614,9445818456959444811989),(1615,68915560935102388437680260),(1616,756692158707171368),(1617,972895731307823254),(1618,7859128219301800099880),(1619,8486358059002610696360),(1620,104465953898535),(1621,549492487162134590),(1622,14647012054641986838534),(1623,3023169),(1624,1279126204196225036),(1625,1031448024491663570),(1626,1657439569421647920),(1627,175926223011871),(1628,9445872506202488479932),(1629,86441664509200697687007254),(1630,972895731307823239),(1631,1540282755446358035),(1632,1603340847884836900),(1633,3579091739248268337174),(1634,563003285842878486),(1635,1134986277444886544),(1636,990910679573217413),(1637,18790916118),(1638,1535760461839351828),(1639,9445818456959444811991),(1640,9445818456959310536864),(1641,68725181521982),(1642,1603336997177827369),(1644,1031443076219551892),(1645,2924853),(1646,972895731106570390),(1647,1657386790648406055),(1648,36875853429412795251048468),(1649,972894631594926228),(1650,1441187619047546897),(1651,1724939137335443526),(1652,8302007727800557535380),(1653,1950087779065298964),(1654,999917878962176135),(1655,1121518367436087431),(1656,12080816263),(1657,139102651064525),(1658,65289853518029061671239812),(1659,1031445275444158612),(1660,9335178524913699397813),(1661,10323037390634055758059607120224242288054914662406),(1662,1878034033519509524),(1663,1153060608667254995),(1664,13577312605488510509093),(1665,13245325257006199382081),(1666,13577312605486631624745),(1667,495449291633590334),(1668,193528073035870),(1669,8228220748206714683528),(1670,1585320401323089951),(1671,999919528296767638),(1672,67798091991571342324599619614803509296),(1673,116011228922006),(1674,9335065929974743187652),(1675,2535581007852476998544656895000622),(1676,1008928925903593630),(1678,1927609368179474524),(1679,125906229469332),(1680,196828688343107),(1681,1441220604597878837),(1682,7969952820925654245509),(1683,563010433071169621),(1684,77380587633858430155210914),(1685,68725181661206),(1686,1468229559052197894),(1687,139104932790465),(1688,1121520016703365301),(1689,1139534415213011140),(1690,126041880375618785197236244),(1691,4501514517374382620752),(1692,436900846740611094),(1693,53332153114646),(1694,14020088513049064382509),(1695,9187293753572533641239),(1696,139104932864184),(1697,484580867991042345405566264820243863289892),(1698,140754200305848),(1699,1040455223679320279),(1700,210014103625815),(1701,1720563081526566943),(1702,13577366650333441073200),(1703,262472003526792244406432153644),(1704,1387155418501308469),(1705,1022438075987951764),(1706,193520556818509),(1707,32038674249289998237229062),(1709,1139547610023649464),(1710,3579078225700204462100),(1711,1720435537305329726),(1712,1008926177124515936),(1713,2150190460839210870385628521054212),(1714,122060287959187),(1715,11363649242107862130708),(1716,7969952822025636069509),(1717,1153060608667254963),(1718,423386199433142292),(1719,105565801316527),(1720,68725315903510),(1721,119687567288493311217205314),(1722,7969930297429825069189),(1723,8117540287063663362181),(1724,1711436585125765173),(1725,262474119257666047147430658054),(1726,1720443784716410942),(1727,1860055373164896318),(1728,63473172402018691619650015179443634207),(1729,436895898602225684),(1730,517249969098023311461261407400700556984364),(1731,15385134050510213890067),(1732,7342691439533838475398),(1733,9335065929974877429893),(1734,8191327264456402321558),(1735,1603336999258267693),(1736,2251609936497372893390938420232236),(1737,1720443784716410974),(1738,68725181521973),(1739,2150190453584401461496005454520324),(1740,423386198426509320),(1741,402911936794586905668454704529741002719236),(1742,1878047778421571637),(1743,18777597050402363529304283675741339692),(1744,33249260523574189116170278),(1746,487302628465916385529092530473523625476100),(1747,1010265461698437987236542365762),(1748,9335065932723052249140),(1749,9445746397716004733073),(1750,115465624150921100168577086),(1751,6247244621162532862840330308976646),(1752,1612380483202375750),(1753,1612356293946564646),(1754,14094924823110016024614),(1755,1612345298024652847),(1756,871594420434165997898608394260),(1757,262463238002884740209226858500),(1758,1012738319093439253098075930628),(1759,1139527266910773394),(1760,1333091880732491793),(1761,103374078441400680801665031),(1762,626466576952146184164456439976),(1763,30226355566147163803279364),(1765,1711436585125773371),(1766,1720513053948960862),(1767,10920747237604623458312),(1770,114855036976131106944147509),(1772,1711473419906539573),(1773,11363649248705133223956),(1774,15053020597940136804418),(1775,11363649248705133256724),(1776,1531273906789957652),(1777,14610298719827592028177),(1778,11363487112520941248532),(1779,1010274528383776625181474701374),(1780,60487095108641117244522027164792856596),(1781,1720437186371239983),(1782,119688268305299409180672066),(1783,6896266878942124250284575321800708),(1785,12752191651),(1786,1387137825308483604),(1787,981897982156111924),(1788,855785095411523719),(1789,10920936388789107236900),(1790,1135026966690889852),(1791,69122005968800584523338127358726160404),(1792,1914091971422289968),(1793,126035128804232467466305562),(1794,981897982156013608),(1795,9445872513898734297293),(1796,1873545279245025287),(1797,14905446628856040955950),(1798,101167217795220),(1799,1603338098971279396),(1800,1080962874132307989),(1801,14094753691269427855407),(1803,11806425149670295044143),(1804,106115691282594),(1806,13577312601638340788271),(1807,106115020120188),(1808,1360489753617170144185781189860499247757164550),(1810,1008893737839919200),(1811,1720442135448633391),(1812,15385048483766427336781),(1813,8302039248048468779060),(1814,262470492369526738817313333252),(1815,1657386792527462447),(1816,136350113390724),(1817,1589832798251384880),(1818,1878091761571389541),(1819,765078984502325472203953586196),(1823,7342632901535245418628),(1824,53332153114677),(1826,1134994527406293116),(1827,2535563671855448907461402672087084),(1828,1585329197751697425),(1829,801736952080752790),(1831,3579082729299831341076),(1832,1117015858729361461),(1834,136354475008087),(1835,9482766000938252165184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e2c685950e25 0x2be4625497990ca 0x19d415d8d4495f3 0x1b643ec89791633) (w 0x1e5236cc5a108ae 0x1d443a686a30ef6 0x1d443518dae8fb3 0x16d43ca497981de)) (q (w 0x1d5433186a3122a 0x256c23d84c70eba 0x1946d74b298882 0x2d7e06889831c6e) (w 0xb643ae86a30521 0x31160be8b291222 0x10b440a863b1739 0x1404033854d084a))) (q (q (w 0x1104068855f188a 0x2db41388a2498c7 0x1f644ee87a70b76 0x12c266bc5590e8e) (w 0x1e9c5b6866f04e2 0x12c62ac89dd1266 0x19be14889db0f29 0x131c25887010eea)) (q (w 0x272c1b98cd708b6 0x12c62ef817d0ab2 0x18dc54b8aa71445 0x1c441b884b10c26) (w 0x15644e583730d2e 0x3774068844102fa 0x3bc07480ed181e 0x221c1b8837318c6)))) (q (q (q (w 0x22042ac859b1396 0x11040be858d0952 0x168406888751082 0x1b64720887d129e) (w 0x12c42ca887e8963 0x12a44f944b18db2 0x216c065825310fa 0x2202129c6d90962)) (q (w 0x12a42c6887d0a72 0x29e41028663098e 0x2da419280bd144e 0xadc54d8a3b0c5a) (w 0x94c07280ed0fd2 0x203443a85a11082 0x12c442d859b110e 0x104c61442538db2))) (q (q (w 0x15046008bd900ca 0x1d7436080cf021a 0x142c488891d0eca 0x94c69d894e8a73) (w 0x1b64258885b1a7e 0x94e129894f0a16 0x390443585a10e25 0x12c6129888308ae)) (q (w 0x220c2588b1911a9 0x5642a8425384a6 0x1b6605e8c1e8963 0x1c4e4ee89331b69) (w 0x311a3d3c00110ad 0x9a43ee87e980d6 0x162447842698466 0x1e524a7c253101b))))) (q (q (q (q (w 0x25b448a845b17ba 0x16e43ec4795937e 0x14542638d7b08b6 0x2ca423e85530a36) (w 0x67415880e50296 0x18f413e82d71482 0x1fa43ee8bbd086e 0x12cc3ff8e4111b6)) (q (w 0x23e41198341069e 0x1b8c0be8901114e 0x3443ca8e090eaa 0x1474594414b8882) (w 0x25721a0c0d101da 0x1ffc19083591c82 0x94c4a7814b0682 0xd062c288e68297))) (q (q (w 0x52e12988f10296 0x1d444a7c6c1103d 0x25740aa8a4b0fba 0x34422084b30ffe) (w 0x1ffc0358aa493b7 0xd5c45683210fba 0x52c068883913b6 0x23e4000414b84a6)) (q (w 0x22b642b82530003 0x2920a5c2530296 0x10dc27684f50336 0x18403587dd1b56) (w 0x2a9615988708337 0x1ec2553c2530296 0x1ffa5eec63b084a 0x394076890d0642)))) (q (q (q (w 0x110457484c7155a 0x1ffa486c58504a6 0x2bf44ad8c5b01da 0x309c5748199098e) (w 0x2a9c065890c9853 0x94c0a5887111e2 0x3864154490d8372 0x9dc0d78a43154f)) (q (w 0x215c1298839057e 0x23c40a58871121a 0xef4091414b84a6 0x16241178815029a) (w 0x189423c83890b06 0xedc158851b0c42 0xdcc6ff8c0f01ca 0x117426384d109c6))) (q (q (w 0x26fc48e89d708b6 0x5f414887010e12 0x229c47c844111ce 0x23c40d984b30ffe) (w 0x2e1c16c88f10b0a 0x12cc3ff832310e2 0x20e418283030196 0x52c181887113b6)) (q (w 0x442b412384a6 0x48e12981230003 0x395c220838710e1 0xacc129814b91b6) (w 0x52a0a6c1230cf6 0x2fc20a5c2530cf6 0x8be3ee8155177a 0x122414c811b01bd)))))) (q (q (q (q (q (w 0x18f418e827905ae 0x2bc1f487ff045e 0x8be36c80af88ae 0x240472b814d0296) (w 0x94c33d88db0cf2 0x94c000414d8246 0xc7672088708003 0x236c000814d0606)) (q (w 0x612981230cf6 0x9a4261817d11cd 0x21c4068883918e6 0x38645de83588247) (w 0x198c33085d50c7a 0x256c473806b098e 0x34441c8b291306 0x207c3ee414d90e2))) (q (q (w 0x1b040a9809104d3 0x116c3d887510a52 0x29bc26384ed09ea 0x39407687ff0642) (w 0x110418e88db029a 0x21c44ed80d11072 0x15d42d1414d84a6 0x1104033431d8372)) (q (w 0x154c2e98bdc80cf 0xc7403386630cc2 0x9a2033c87101a2 0x1ec43a880910d82) (w 0x131c27684f508b6 0x19c072815314de 0x1ffc19083590246 0x1404285851d11b6)))) (q (q (q (w 0x20e422089db029a 0x19e129887101a2 0x2bc1ab8d6d12b9 0x164c0ca89011c32) (w 0x309c0dc88391852 0x9dc24482530196 0x257461540af8566 0x2bc285851d0ffe)) (q (w 0x19e03382530566 0x3862057c2b906b9 0x19c3d341239486 0x52c033c25311f2) (w 0xacc117414b8002 0x395c47c814b0f4e 0x19ec46d86791202 0x19e129800100ce))) (q (q (w 0x11046c189791495 0x5366228b5e8297 0x24744eb8de11445 0xdcc1b887010e12) (w 0x15640be89cb0522 0x30646f7422f8882 0x1ae46d7870913ae 0x3bc074822f034e)) (q (w 0x2e1c1078441029a 0x229c16c88711072 0x53618180cb11f2 0x195c32d817d1389) (w 0x11042c98c0711ce 0x3382117c30310e2 0x23b46a182730c72 0x1c1c4df891d0ef6))))) (q (q (q (q (w 0xa441b983710e02 0x11042ac817d1396 0x36bc0d18b2684d3 0x177c22082691c6e) (w 0x1c240cd880e84d3 0x3bc1108daf068e 0x8bc480826901ca 0x534280851b0a2a)) (q (w 0x236c4ed84b30ffe 0x20e45c3820f0296 0xb6418180cb10e2 0x403388f9114e) (w 0x612988ad04a6 0x19ec72b838711b5 0x19c18188710002 0x37ca000c2530882))) (q (q (w 0x136464440678642 0x53654882908297 0x2222110c4c318e5 0x202a000c2530002) (w 0x8be22d87510d46 0x79a129c0e51611 0x96c58242698b9e 0xd7633b8e5086b3)) (q (w 0x1dec6de87931bd1 0x1d443a682730d46 0xdc41b9845b044e 0x11040be85591396) (w 0x1dec660422781a2 0xa444e287070b6a 0x7a418444c382fa 0x9cc6de879317ae)))) (q (q (q (w 0xdcc670891d0ef6 0x18f4380870706be 0x130c14889cb0c5e 0x1904220817d0ab2) (w 0x34400082d90656 0x195e4c789e48987 0x1a5c5128c3715bd 0x379454b82db04e6)) (q (w 0x33043bf86a30522 0x89c26386630b6a 0x15644e583730c82 0x1b8c0be87551b86) (w 0x89e22080010f2a 0x35c45388f90bf2 0x70c1928ca88db3 0x1e4c5eb8b0d03d2))) (q (q (w 0x4240be80e5181e 0x190425982c50ffe 0x20e445385f90656 0x272c1b883730002) (w 0x5f466085590882 0x1b9c3bd86bf10e2 0x5f414887070e12 0x23c41ae86d905b2)) (q (w 0x166c43888e70b12 0x164c2cd887101ae 0x1b6659f8a8686bb 0xd743a6c59b10ad) (w 0x9cc138888486bb 0x1e9e64b88d08f2b 0x1e0652087810af9 0x180a3d3c4410f4d))))))) (q (q (q (q (q (q (w 0x18bc56c480b8f36 0x221633186610b6a 0x2362117c441045d 0x8bc26c82e91406) (w 0x1e9a117c00102fa 0xd7411788d109b2 0x23bc2618226845f 0x454e88f51146)) (q (w 0x1c6407481a6844f 0x110419c8ab3020e 0x237c12485df05d2 0x1634113889911ca) (w 0x33020d3c00106ba 0x35c0d34227966a 0x210c428814e834f 0x53e42a8001109a))) (q (q (w 0xfc44998d4919f5 0x2ab4702874701d2 0x131c27a84ed08b6 0x212c42188510882) (w 0x6743ce44c38002 0xb443e882b1049a 0xc242a68157028e 0x8241f18b3f1a52)) (q (w 0x197440a8d6f0b6a 0x1564402832b0cc2 0x1532104c855109a 0x1ea168c4250a52) (w 0x14043e8853b09a2 0x10b459f854d02ae 0xdcc1b882d11c0a 0x18ec6708e2104e6)))) (q (q (q (w 0x1f9426182090c5e 0x214422084b3020e 0xba42ac84a91086 0x215442685df0002) (w 0x53c425858d109e 0x1ee1ae81a701ae 0xdcc61e8a1508b9 0x1ec339822e829f)) (q (w 0x390442541a781ae 0x1ee03d8673034e 0xce41af89eb0e31 0x1ae440f41a78476) (w 0x3bc07481a68413 0x23ea0d3c4411566 0x177c700422f8df2 0xcdc60c8dba8477))) (q (q (w 0xc2636087210492 0x130e07780651305 0x1d6a29dc2e90001 0x1ea3adc1a3071a) (w 0x1bd46d3407b8b2a 0x436032810c8f4f 0x23ea0a5c4410295 0xcdc19c86971b9e)) (q (w 0x1c7c37480ef0206 0xfcc06180cf0a72 0x40e28580010492 0x116c3a882ed0611) (w 0x186c44280e9098e 0x2174435844105b2 0x38021f9c0010492 0xce447d871d0b76))))) (q (q (q (q (w 0x2cfc715453993a2 0x3a434b461b8aa2 0x53c1f98ab30a72 0x2174435859510ce) (w 0x21a4000875b0492 0xfce220883f0b1a 0x11dc184878b0af1 0x16d4717447781d2)) (q (w 0x1af43318d4f0f3e 0x2ab408484c71392 0xb6417682dd08ee 0x408382490882) (w 0x38a413a44778ab2 0x11dc55983390e32 0x11042ca8867029e 0x4124885d10d6))) (q (q (w 0x145441f858d10d2 0x36a430d427587e6 0x32c13a43f39736 0xd74437858d10be) (w 0x25bc432427580f6 0x217443581030ce6 0x9d4339886510de 0x1ee1ae807b107e)) (q (w 0x40e32e83e31029 0x2ed213ac1b31c95 0x382a23bcc2f1342 0x17846cf4539847a) (w 0x240454e88568c37 0x1ec000887106ba 0x22b617489988eb7 0x14ee03d853b10e1)))) (q (q (q (w 0x44808249034d 0x1d6c1ae887110ae 0x25d20d3c53b00f6 0x35c0d3435d8cae) (w 0xa2a0d3c07b10e2 0x1c6449989bf13ca 0x351a29dc3310e2e 0x9dc0ee4657893a)) (q (w 0x1d6e24b8d8a83bb 0x30b21b1c36316b9 0xcec2fa48ed83de 0x13e61b084f88677) (w 0x26ca2fac17115e1 0x383451d490d8572 0x25e61af8a2c92b7 0x345a4c1c3611af5))) (q (q (w 0x169445249a18b4a 0x26ce1b08d62914b 0x2dd230dc5a70c35 0x111c6ae49c59c1a) (w 0x276e3108b6e9393 0x379a2b1c67b0ac5 0xd841da4a1586c2 0x28b61af8d10876b)) (q (w 0xcea51dc6731621 0xbdc55d433b8566 0x2a1e06584b294df 0x285254bc0ed15c9) (w 0x2ed45164a15985e 0x288e2208a22945b 0x37c19280b10555 0x29e44de8299032a)))))) (q (q (q (q (q (w 0x2da255dc277056e 0xb645138ab301ca 0x7540078c6e95b3 0xa6450980df1c4a) (w 0x2b6413b82b7137a 0x208446c87f30492 0x2b7e15b859b1a82 0x26f414c86ff1425)) (q (w 0x2b7a37fc277056e 0x4259896f08ae 0x92456c8aba95bf 0x164441088d90fe6) (w 0x12cc56f8d41056e 0x25bc15b800108ae 0x212a55dc07b0b1a 0x2aec15b8d4112de))) (q (q (w 0x1bac5cf407b80f6 0x198c31e82689577 0x168403d42698cc2 0x2b6628e83fc80f7) (w 0x197256fc9b30af9 0x148c58043e587ca 0x403f81a695cb 0x236a0d3c07b11f2)) (q (w 0x742578c07b12de 0x1d443a386c11832 0x66c305840e9603 0x13d427685450f62) (w 0x1f740ab83a70cee 0x2b942aa419b80d6 0x17a4031440f967e 0x288c4d983b70eb2)))) (q (q (q (w 0x2c0422e83730d32 0x32c2031c4e309a2 0x17341f7866300f2 0x1f740ab8dab15ca) (w 0x1b34087806b0336 0x19dc22d87510d82 0x156403183ab086a 0x23e4220858911e2)) (q (w 0x215c2618281114e 0x12cc3ff892901d2 0x18e03d81a715e2 0x25b47148de103a1) (w 0x43c0a786b90d6e 0x1f742ac806b048e 0x103c2c4815711e2 0x24a43ff80e900c6))) (q (q (w 0x110442b84b30986 0x69c1408001114e 0x1ec57884350cee 0x1f408840638b3e) (w 0x1ab438f809d025e 0x91c08786bd0d7e 0x1d0c3ee841f00d6 0x154c37786f902ae)) (q (w 0x229c47c84c709c6 0x155203cc8570a6a 0x1f740ab8c070336 0x1d44360810f00d6) (w 0x110442b807908b6 0x140421a86770bf2 0x14743ff85150a36 0x1ec578800100c6))))) (q (q (q (q (w 0x164c47340638b3e 0x18e03d806300f3 0xc2419c81cf04a1 0x44612487210dd6) (w 0x16ec0f885df044d 0x1c8418481110672 0x177c27c41118492 0x285447d8be90bca)) (q (w 0x1f3c22e847906e2 0x4443a8875d0f4a 0x3a460786970dbe 0x1104124814f1252) (w 0x240445388f90986 0x1ec000885700c6 0x4443a8845c8337 0x1a5c1db86df06e2))) (q (q (w 0x53c07480ef181e 0xcda088c4410492 0xbb438f86f911f6 0x2ab455986bf09c6) (w 0x92422081110212 0x215c0cd851b0a2a 0x240400088a711f2 0x23e403f807b00c6)) (q (w 0x37ba03fc07b0002 0xce460c81f50e92 0x92439086c10612 0x8462341118bbe) (w 0x1d4422e8def0052 0x23c4088c2490222 0x110449480e90b0a 0x240447388a711f2)))) (q (q (q (w 0x215c261800100c6 0x53e03d807f04aa 0x41c22080e90221 0x7d411741078bbe) (w 0x3414301833707a6 0x1af435f879f0e3e 0x177c08381091566 0x41e28a851b0492)) (q (w 0x41c088c58511e1 0x23e412a8857029e 0x18c4808001114e 0x603d807f11ce) (w 0xeba031c17b0519 0xd74199407b8416 0x6065800080ff 0x1ccc6968d730ea5))) (q (q (w 0x249a083c6910d32 0x175c006414f9b66 0x91411e86f48337 0x289c5f581e6834f) (w 0x7c628d84f883a3 0x2ad2117c17d19d5 0x2454337425182fa 0x42212ac17d137e)) (q (w 0x2e944dc43099256 0x3a4620828c86bb 0x274c6f243ab84e6 0x1a5c18888fb1c16) (w 0x19428583ab0f86 0xe44379440f80d2 0x3a4184439191f6 0xb6c29d43098892)))))))) (q (q (q (q (q (q (q (w 0x5dc34b88fb0722 0x9240328069081e 0x58a207c50b0612 0x107e6ef8291030a) (w 0x34d2259c8fb00fd 0x151640584c3937e 0x215a2a9c6131c4d 0x163443845e98b1a)) (q (w 0x239c54e89008c17 0x162430585e90b1a 0x10e02181a88bd3 0x1e9a0d4c63b1029) (w 0x24cc3b88de51a92 0x1ae435b86c1137e 0x2744087830f0622 0x103e124850b081e))) (q (q (w 0x17a2305c44d0f61 0x13dc70245e98b0a 0x38cc2a0466f89de 0x24cc4cf828c8dbf) (w 0x1cce3b887650d46 0x17e0da839b00bd 0x43c3608771136d 0x1d2615d8a3a8737)) (q (w 0x1d4e430885b10ca 0x24023acc6a90de5 0x2a2c13047a58b12 0x1dc43ee86a302aa) (w 0x20e463b854100d6 0x2a3a3d3c8e702fa 0x23c38480a50d7e 0xb645c383470522)))) (q (q (q (w 0x1f7457f815504c2 0xc843d38411083a 0x239c0be85f91072 0x26fc48e8b4084c3) (w 0x3b408486b90d6e 0x239c0be82610ffe 0x215c43885850a16 0x10c52042618f4a)) (q (w 0x130c2fd85e70db6 0x1d9c399868f0dd6 0x150403280690ee2 0x41a021c17d18ee) (w 0x1a645d28447099a 0x105c184806500d2 0x1ae42ff84c2820f 0x10c083810f188e))) (q (q (w 0x229c47c88e702fa 0x21c42ba85850612 0x19e448088571cae 0x16342f4888904c2) (w 0x41e01a84728087 0x128c3ee895d1789 0x43c084806b01da 0x22f427988db10ae)) (q (w 0x222446d867b0002 0xd1e12a88e684c3 0x21c413086b90b0a 0x445e84f310ae) (w 0x10c44488db0cf6 0x1502021c5e90b1a 0xfec6c845e99436 0xccc29c833687f7))))) (q (q (q (q (w 0x7c423e453991f6 0x14a4048815283e3 0x332406e846c88fb 0x14a631d844d157a) (w 0x17ee27784f70f61 0x1ec236dc22303cd 0x1cce30f863b17be 0x1fa3d2c2d9196d)) (q (w 0x163c02147a78626 0x1f0e12288fa8087 0x1884313889b1ad5 0x226e705841e9017) (w 0x24a616e82ed0de5 0x1f0e19987c30671 0x24ae17082f30de5 0x15a2033c0670be9))) (q (q (w 0x187c61045f58042 0x382a4dbc5cd17be 0x73e29c87c3039e 0x9c414545398d2e) (w 0x160c31282a89373 0x244c1c485dd061a 0x24cc23d847f1036 0x2d2c23c49d3923a)) (q (w 0x285633689130bba 0x32cc239844f01b9 0x286e1be84a309e6 0xb9c14881eb0671) (w 0x17c62f885829447 0xd9a545c4a319ed 0xe041e58013002e 0x1abc3b84385870a)))) (q (q (q (w 0x32402146af813a 0x436077810c8087 0xe42021c04310e1 0x1f0c12482ed05ba) (w 0xccc1878c36951f 0x16340214a9d8672 0x13bc27b8df68087 0x2ad61398696955b)) (q (w 0x1f42578c4dd1351 0x71a580c249049a 0x201c1484b058496 0x1bd42f648078f42) (w 0x1dce70c87728bdb 0x285e0e48a170521 0x2c724bbc9771191 0x11aa586c29104e6))) (q (q (w 0xa2a588c4ef089a 0x1adc4df891d125a 0x32458ecccb0d72 0xaa2594c0ed164f) (w 0x95435c4b358c4e 0x1e3e3c785c6967f 0x2d0613382bf06a9 0x2d2e15f818d052d)) (q (w 0x173e2e781fd0c19 0x4c1b580dd08e1 0xe141e58017001a 0x2a446b344718ba6) (w 0x24b2548c0c91996 0x3b435b8a91123a 0x534087425f84be 0x2a4630f846a829b)))))) (q (q (q (q (q (w 0xa42594c51d1651 0x31cc2f74b5d99b6 0x4125afc2fd170e 0x12240cc4b6f80d6) (w 0xc0c13b8c270566 0x23604680a096eb 0xa5a050cb8704d1 0x5b40b88303057e)) (q (w 0xafe1598dc484d3 0x128c5cfc4250a99 0x2f1605880dc977b 0x182e6598bbd0c15) (w 0xc0c5a585d91971 0x2d2e27988150c42 0x2ef6251842d0a99 0xd1e1a382bf10e1))) (q (q (w 0x15b25ebc2bb0c59 0x34522b6c4a509e6 0x13cc1c2847119fe 0xf2e1e5836a97bb) (w 0x36625f4cc2303a1 0xa040214beb8a3a 0x30a60638108980f 0xcda615c4dd0a85)) (q (w 0x16d46604c2d846a 0x2c4c1848a1e9883 0x30b61888c2c943f 0x81e05182071699) (w 0x28de29e830d146d 0x1be25a6c25b03cd 0x2e8437c4c459a92 0x2c1a547cd55151e)))) (q (q (q (w 0xcba5c9c9bb1726 0xaa2197cb070c22 0x2a443304c63836a 0x31be63a88089523) (w 0x1e82615c4171855 0x2c360be88c9161a 0x2eb263ac069181d 0x24742f44bad80d2)) (q (w 0x8fc19c45e99266 0x12c4c14c9785da 0x15ca025c47908f6 0x177c6a449838c46) (w 0x33406086989953 0xa0e1418cc09963 0x17d2197c933065d 0x2d022facab7030a))) (q (q (w 0x2ade18181230cf2 0x11ea5a0c193184d 0x13cc4db4ccb94e6 0x16d459c49b78946) (w 0x336e07c82b099af 0x189c5c3833d0ca1 0xdc6648a910ca3 0xe3423f4ceb921a)) (q (w 0x112465f4cf781de 0x3bc1c68af48893 0x32fe122860295eb 0x74267dc24b1b81) (w 0x336a505ca271416 0x9244504cdb836a 0x78c0ef8be89143 0x19c433c888883bf))))) (q (q (q (q (w 0x1941c689188ce3 0x1d94547491981de 0x2e9a547c32f0e2e 0x1e844c64cff8d32) (w 0x17665db85d88f43 0x1224c6c2eb14a5 0x1ef45074d118b2a 0x16940be8bf30ef6)) (q (w 0x36c5b34d178b56 0x3400b873096cf 0x125c2464d1b8026 0x37544354d298896) (w 0x344e689848e9a5b 0x92469ac5a110a1 0x19b269fc8f5176a 0xabc6c6830d0a02))) (q (q (w 0x22dc21f8b089a87 0x394694848d098e 0x127449c83930a9a 0x2c2646384290cee) (w 0x21ac12480c90a89 0x27cc42888e11106 0x19cc2d085951632 0x169c2d2849d11f2)) (q (w 0x15164638b0911ea 0x220a584c57911d5 0x153443586811a2e 0x191416c84c7137a) (w 0x23d44288a5f0c8e 0x166c2d088eb11c2 0x10942c685950e62 0x169c2d585a518fa)))) (q (q (q (w 0x23f447c849f1aca 0x1cc22a2c8c70a8a 0x34a46778a5106fe 0x127c417844b159a) (w 0x169c1cb8b0894a3 0x1ed44ee83890b52 0x16ac2d286451613 0x26f4175886a9a53)) (q (w 0x13946944d4585b2 0xc4c5294d2991fa 0x23f42d585a51a8a 0x351e3408bd69a8b) (w 0x3f43fc8d451106 0x34a624f8d290926 0xadc15d8b091a59 0x3fc02c84931b1a))) (q (q (w 0x16ac2d28d290e62 0x22dc47e849f1aca 0x23e424f8d6514a2 0x346a02cc545118e) (w 0x346a528c4ed09ea 0x2c2630f84511c0e 0x153458483a50919 0x294447c849f0ce6)) (q (w 0x166463854500b2 0x23d412a859111c1 0x32433682490f8e 0x2144435831313a2) (w 0x2f5c15e82b71106 0x23e433985a71ab6 0x345c470454594a2 0xe1443588511106))))))) (q (q (q (q (q (q (w 0x11ac4f985a117ae 0x29bc3e34a518896 0x2c26549886b185e 0x220a4c6c3131319) (w 0x27cc435898d1612 0x16ac2d28a51116e 0x32da4c6c54511fa 0x19b43e7872105e2)) (q (w 0x169c34088830626 0x29bc3e3897c94a3 0x263443584f1116e 0x346c2d38a5113e6) (w 0x151647c854511fa 0x1fe42a2849f11f1 0x140429385250a42 0xaaa02cc8c700b2))) (q (q (w 0xc343fc854581fa 0x16ac61786690a26 0x92463c498d8b4e 0x23e46888d3494a3) (w 0xaec5e64b0991aa 0x344650e845a979b 0x22da673cce7185d 0x131c26b86271992)) (q (w 0x247c3e58645131a 0x16ac2d287830f0e 0x169c64888fd12a6 0x2fe44d18d3e931b) (w 0x2634441859b11ea 0xe24250859511c2 0x2fca4c6c39711d6 0x169c0be895313be)))) (q (q (q (w 0x277c2ca88e093bf 0xe244c682bd10a2 0x339a470c39711d6 0x23843988d650a02) (w 0xe241cb839911d6 0x16a625085a90b4e 0x22dc48f8acf1991 0x1404617890b0f8e)) (q (w 0x1244246873101ca 0x2c6c2d585a51732 0x2a0a470c4a10b52 0x112c45b80d109ae) (w 0x16ac2d288e1087e 0x124c07e87f88b57 0x36e2470c5010a26 0x112c45b80d1153e))) (q (q (w 0x25b43e786c1087e 0x242e3e689710f8e 0x35d24c6c0d10211 0x2c44006846f080a) (w 0x263445b8cf306fe 0x1244246873101ca 0x1f3c360890b1732 0x2c6c2d588fd185e)) (q (w 0x23e425085a911c2 0x16446a8b0910d6 0x142c56345a9918e 0x11e17480468b57) (w 0x31ca398c3df0101 0x2d8c5a18b7b05f6 0x35c6668b8885f7 0x2e4169811c91c3))))) (q (q (q (q (w 0x40a05cc661028a 0x13b431d84351966 0x279c05c8d0e823b 0x2e627685510c76) (w 0x47645e844d0239 0x47400080b91199 0x181205cc4ed0a9a 0x1654081411d995e)) (q (w 0x2e431d84ed086a 0x57205cc4ed0a9a 0x1c8465b4103886e 0xb4e3ac8080828b) (w 0x18a23acc1571b55 0xac20b9c17102e6 0x127405c490b80ba 0x19824efc67b0a42))) (q (q (w 0x443149e78ca2 0x9bc3814a9f90c2 0x6cc07282a9020a 0x157429441b38ee6) (w 0x2c6446647039966 0x1c0a4efc9df0ee7 0x10c45e84a3089a 0x13b44d889df0002)) (q (w 0x1c0e58c867b0c76 0x44d8cb191179 0x2074000881893bf 0x24341598a80959f) (w 0x1d4e3a988709503 0x128c66883050ac1 0x19ec27986610cba 0x38641ab45619362)))) (q (q (q (w 0x309c1598303032a 0x11c42518c7e86af 0xd5c4ef84f30cba 0xd5e33d87030ac2) (w 0x2c642518c7f0e65 0x19ec1ab89b109e6 0x20643a4883886af 0x32e42b88a9088e3)) (q (w 0x13cc33d8c270606 0x10942038d768ac3 0x13cc33d860b1436 0x19ec2b08bdd0772) (w 0x21da2b0c7490e06 0x177c15687c9033a 0x2c45ef881513b6 0x20a467580dd089e))) (q (q (w 0xae42cf880b1202 0x239c2ac84f30cf6 0x2cfc13045718e92 0x23c4064857110ae) (w 0x13cc33d80430ea6 0x1474251856111ce 0xd5c29a832b12ba 0xd52130c74908e2)) (q (w 0x48c31e835783b6 0x33e415982bf0606 0x13cc251856104c2 0x48e4d884710cf6) (w 0x9b4130ca690551 0x65470c83550442 0x309c13b83030cf6 0x190470f82b3111e)))))) (q (q (q (q (q (w 0x22bc6b28dbe84db 0x37142b184f30a8e 0x387c159826d1502 0xafe091867b0c82) (w 0x7540db8c3f1179 0x2bec07b8c4b055a 0x11c613f800f0cf6 0x232c0ce81650141)) (q (w 0x41467d81c501ca 0x32412a86b90dc6 0x49427980a180d6 0x22bc42487d71186) (w 0x48c33d847110c6 0x12320b2c88f057e 0x2bec45e44718726 0x1586091867b115e))) (q (q (w 0x125c3ad80dd1709 0x49405045638896 0x218c42487d71186 0x5942b084f30ac6) (w 0xafc091867b111e 0x20742b188188143 0x2c6c1b34165802a 0x1d6c6798b9918aa)) (q (w 0x1c0c22584971a66 0x15522b0c2bb119a 0x158445e4571893a 0xafc0b280a10576) (w 0x14945cf40a18246 0x182e15d8afa8ac3 0x1d6c51c852517b9 0x1d4e466844b092e)))) (q (q (q (w 0x26c433d87030e92 0x28609182bf0142 0x1c0c33d8b410ea5 0xafe3a480a10246) (w 0x1d2609187491199 0xc0c55b8bb71695 0x1d4e33d86411c3e 0x149419e8bb7002d)) (q (w 0x9fc07b8d650556 0x1d4c0b2890d0ac6 0xafc3a484971a66 0xae409187030cf6) (w 0x1cc1e041658142 0xae46ad88bc857f 0x36fc07b8c4a892f 0x22ba3a4c2771486))) (q (q (w 0x48c0508165092e 0x48e15c87488143 0xaac05d831b0241 0x59613f845301ee) (w 0x151c1b4819b0cc5 0x127449c848f0922 0x66e33d890d0e06 0x279c27a89390019)) (q (w 0xcf40cd861f1126 0x243438a82ab1896 0xae433d80af02ca 0x273c5c3419b8e06) (w 0x198218dc2b9067a 0x189c18d854916ae 0x19ec486819b0c42 0x9f415183568337))))) (q (q (q (q (w 0xb5c0ed42a38572 0x16042ae42d786aa 0x1a3218dc48d0c52 0x734030831b087e) (w 0xd0c15385d5040a 0x131c2a582d71c32 0xae432f85490cc2 0x1c0c057811f121a)) (q (w 0x47e33d82a301ca 0xda40c7802b0419 0x151c2a58655091a 0xafc3d8402b8c3e) (w 0x198c2eb8205039a 0xd5470c82a70056 0x1c0c08f863d03b6 0x32c48682b91ab6))) (q (q (w 0xae40b280ff0cf6 0xae0cd8703015e 0x3420584090461 0x151c2a5848d06d2) (w 0xf8c006411f89ea 0x63e246854d0806 0x8c42e6858f0be5 0x63c2928093001a)) (q (w 0xf041dd87b08127 0x127408f8d5b0126 0x6ac154811f1ad6 0xcf41a48b870ca2) (w 0x5940cd80ff0056 0x2434447812301c2 0x115c381867b015e 0x356c41c82b90142)))) (q (q (q (w 0x43b9402b8572 0xae01580938142 0xd1a057c89f1acd 0x386433d86630baa) (w 0x21c208fc31f170e 0x8144738c270986 0x11c2091c5b50baa 0x187c0b2c525093a)) (q (w 0x47c10f81230cbe 0x182c065810f0d72 0x24c01580a10cf6 0x1ac18f8b871c32) (w 0x48e33d860a823f 0x25b422d843f02c9 0x131c10f810f0d72 0x1ec20c7c0d100d6))) (q (q (w 0x198c0cdc5d3104e 0x239c4df828b05b2 0x76e33d80d104aa 0x33ec0ba819b0c39) (w 0x11741b785cb1202 0x26fc37381db0c32 0x34412a88e712da 0x43a0cdc18f0cf6)) (q (w 0x1ac381819b0d7a 0x48c159887101a2 0x3443a780a10126 0x1ac05082b310e2) (w 0x66e04981230fba 0xd54310826103fd 0x2c1448041db8cc2 0x36bc47885cb0346))))))))) (q (q (q (q (q (q (q (q (w 0x239c4f581b306de 0x402c867b04aa 0x24c09188a70142 0x1b9c35c89bf023e) (w 0x83c035810f0d7a 0x164181887080b3 0x76c16c8305170e 0x48c050867b0196)) (q (w 0xd5202cc11f0126 0xc0c1368b7515fa 0x66c02c818f10e2 0x47c01580a10cf6) (w 0x16604981230fba 0x56c33d849d0aad 0x20e402c87030866 0x15c2050c0930246))) (q (q (w 0x10cc050821f0a4a 0x1c0c33d805902b6 0x215c04981231072 0xae04981230056) (w 0x16624e852516ed 0x24e62b80011171 0x1972050c5210171 0x1794336411f9756)) (q (w 0x3dc1b341238a1e 0x104283418f81fe 0x66e3298109021e 0x1f220d9c6890cc5) (w 0x177c60287c70376 0x6ee2db85591b26 0x26a208dc11b0615 0x841b141db89ce)))) (q (q (q (w 0x43c230845b0082 0xdac24641ff8212 0x1e4c2e4420586d2 0x105c5d4420d8dea) (w 0x18d431989a084c3 0xa8e175833084db 0x40215fc24903c1 0x19fc5eb42d78162)) (q (w 0xcf647d89d08637 0xd0e51d8d5b159d 0x26a21a3c2e91b39 0x27e4502435787f2) (w 0x100e2788b3c87c7 0x1026404830318dd 0x1f8a205cd7f0e2d 0x5bc0b88313189a))) (q (q (w 0x27c4612416f861a 0x291c24687630712 0x2c00a863f0982 0x16dc22581e30022) (w 0x1e441c74171907a 0x10ce4178813071f 0xf162bd83c50af1 0x22a222ec72b06e9)) (q (w 0x11c600880150016 0x20f42ca85b70e6d 0x11c4008800b002a 0x141e1248c46892f) (w 0x34bc15d84a100cd 0x11ac1b781708a8f 0x1cec263844b02e6 0x18c42898a4f1246))))) (q (q (q (q (w 0x3f425087370fda 0x19c41e8595092e 0x5415d854713ee 0x19e23880110016) (w 0x11c412485a11009 0x5ce2c6847082e3 0x15ec20b804d0865 0x183c6af86070af2)) (q (w 0x278409189270bbe 0x24cc4ee81730ec6 0xcdc38e879f0e2e 0x2c00a873d02e2) (w 0x103a0b8c0670022 0x5bc2ef881d0192 0xadc15e80190e6a 0x1d8c0b8830d1be6))) (q (q (w 0x54033873d02e6 0x20bc40980110016 0x16cc6f9406788e2 0x168439a81cb0eea) (w 0x16343b18343107a 0x5403388210576 0x20220b8c0110016 0x208425481711526)) (q (w 0x2c00a873700ce 0x31ba0b8c5950022 0xadc0f181d70616 0x180a0b9c28102e2) (w 0x16dc2ef863105fe 0x24cc1868c5283c7 0x1ed415e8df31aae 0x2d241088245009a)))) (q (q (q (w 0x18c44cb81e312a6 0x1d8c4178d030bbe 0x1ecc40282eb0b1a 0x2c00a81710e7a) (w 0x20f40b980190022 0x5ce008800b002a 0x5ce0b985951049 0x5400580dd1051)) (q (w 0x5cc33985950bf2 0xbfe0338821094a 0x13cc65c85d91521 0xc2c14982fe8617) (w 0x17e425285951052 0x5cc339834303ae 0x22b20ebc0671042 0x1cf4124817d02de))) (q (q (w 0x43af81710196 0x640b981d71032 0x4400580150e6e 0x5bc15e880482df) (w 0x5cc03388210686 0x1d7c24f89f30b2a 0x19cc0eb88190002 0x44005801502e6)) (q (w 0x1542033c0671042 0x93419c416f89d6 0x2c03388a882e3 0x1232033c011002a) (w 0x160c3b14173893e 0x816250820483af 0xf041e385350a62 0x177c0eb42ff80ce)))))) (q (q (q (q (q (w 0x1cd412489d10bba 0xdb46ad85a10542 0x127c24887ed0626 0xda41b581730a02) (w 0x16343b1417380ce 0x1cd20ebc24912b2 0x5cc39f81d70b42 0x1fb418982ff1ac2)) (q (w 0x19c1dd83c1078e 0x3f4250849082e7 0xdac1b4817303af 0x1a5a0b9c8a900ce) (w 0x32b2061c0c3019e 0x9cc138824300ca 0x5f46b38a41038a 0x90e24d846e838b))) (q (q (w 0xbfe39c87230789 0xda410281d70a61 0x2e7415d820106d6 0xf1c1dd83c102e6) (w 0xeec1e087b100ce 0x22a20b9c067078e 0x16b439b41d78b2a 0x12943d841d783ae)) (q (w 0x75c39f80931a2a 0xf040b9836b06ce 0x75e03383c70776 0x1cdc22d85b70fb1) (w 0x34439f859509ae 0x80639d80930882 0x35840b98c57094e 0xf1c1dd83c103ae)))) (q (q (q (w 0x80462b420580ce 0xf040eb8d6102e6 0x33d403383c70776 0xa041b58367040a) (w 0x3720ebc8a900ce 0x16843d842018502 0xf041e381d70e6a 0x22a20ebc0670776)) (q (w 0x140c71642058b42 0xb54314430b8826 0x1ec42ca82b704ee 0xf041e3836b06da) (w 0x75c00c80670776 0x11aa102c641040a 0x28444f942d5894e 0x1ec425382d504ee))) (q (q (w 0xdb4102873f0126 0xf1c0b9836b06ce 0x6403383bb0782 0x1484676401983ae) (w 0x5ce060868e8127 0x75e2ac8db70429 0x192c102c95f1765 0x2994147421585e2)) (q (w 0x2ae446442d58e0a 0xa221a1c9bf123e 0x2382144c9bf123e 0x15b4414436785ee) (w 0x2aa40e4436d894a 0xf0626d85428777 0xa8a083c039020d 0x112c12143c78492))))) (q (q (q (q (w 0xe401a8242881f 0x342c24940358896 0x10ce2ac8bec8487 0x11c606482f70521) (w 0x10ca24bc44f1399 0x1484687443382fa 0x10a433e854c8a63 0xe1629583848a8f)) (q (w 0x152622780d908d9 0x7b60f681eb0521 0x152e6168b650de5 0x10f22b6c50b1781) (w 0xe4c006443d880a 0x92436f457198aa 0xe061c08ce88b03 0xbc42d9c3130819))) (q (q (w 0x172e2f28e468b93 0x29442eac5a1107d 0x16342cd886f10be 0x17662ca88668baf) (w 0x21cc2f9c4a11a5d 0x18742eb885a8c3b 0x175e4398457153e 0x124c49383891675)) (q (w 0x1c5c28089dd1266 0x2c1a310c33713a2 0x1bbc5f386358c6e 0x176231fc72d0e46) (w 0x18fc1e286518ab2 0x1e7c68284170826 0x1c5c38e89dd1266 0x21bc000886b10ba)))) (q (q (q (w 0xac2329c8730b36 0x15e40ce838913b2 0x152c31a46558af6 0x105c20981f51352) (w 0x27743cc8d050c06 0x21ac42e86510caa 0x1884188830f061a 0x21bc12483390942)) (q (w 0x152e4398a9f0b36 0x156420b81f50419 0x1e7c32a8d050c06 0x152c3e487cb0f0a) (w 0xc3c18886530672 0x21a442f8621061a 0x21bc12484a110d6 0x175c3f3859b01fa))) (q (q (w 0x16344398457153e 0x30041a582fe83eb 0x7d60fa85d485ff 0x12840fa8d2f10b5) (w 0x7d64398457153e 0x314c30181a11149 0x2774499879f16da 0x1c5c38e85190a3e)) (q (w 0x924189833713a2 0x36a41d2854c8a97 0x149c07e89390926 0x187442d854b0fce) (w 0x21a442f85a1107e 0x19cc2ca858d10ce 0x166c43781f510ca 0x217422b8a9f0942))))))) (q (q (q (q (q (q (w 0x1c0db41f590e6 0x51c06e8d6f0562 0x2ef42278a910292 0x14a46fb898906f2) (w 0xfcc1b682d11016 0x2184439867309e6 0x3762ae81f512aa 0x6745d987130e2d)) (q (w 0x202c44282b105b2 0x51e12489d1061a 0x24a43608af5143d 0x14f463687710eca) (w 0x2ab429688630293 0x27441888147098e 0x924435885d0a02 0x131c0a443f390de))) (q (q (w 0x142c4e881470622 0x21741f9855b10c6 0x2554430887310d6 0x51e437824903ea) (w 0xe242088d250fa5 0x142c4b58581007e 0x3e407988630032 0x124201fc0e501fa)) (q (w 0x33cc604852b0ae2 0x18ac0a341498896 0x156406e8865007e 0x7d44aa886110ce) (w 0x20fc437885b10be 0x52206ec59510d2 0x10c431814781fa 0x166c4aa880901ba)))) (q (q (q (w 0x10e43981f510c2 0x21a442f854b0bb1 0x21bc02187e70b1a 0x216c41f885d0b36) (w 0x255469740438576 0x311206ec1f510e6 0x181c3e588fb0826 0x1e643c385b90b76)) (q (w 0x1c4c4c38b6d0f3a 0x5262ac85df0a16 0xc4c157803f0fcd 0x26ea01fc5df061a) (w 0x5240ce803f1326 0x9242ca88670ab2 0x20fc4aa886b10ba 0x37442d858d10d2))) (q (q (w 0x10c51d88650a16 0xfe0fa886110e6 0x20240a38c790fcd 0xfc431883f0492) (w 0x216c2cd886f10be 0x28ec2c6886501ba 0x255443088730086 0x311a01fc5a103ea)) (q (w 0x852021c17f019e 0x5262db80dd89ca 0x92431882f114a9 0xfce340860a83eb) (w 0x2b2c26384b10fcd 0x12a452f85010a3a 0x1a0443385b70376 0x166c437885f0c62))))) (q (q (q (q (w 0xfc43483f310c6 0x12c62d08595107e 0x3222294c0fd1599 0x20fa2c0c4d70882) (w 0x1684434886f0376 0x219c01f858d0b36 0x32c2c045d58b2a 0xf2612583c88b03)) (q (w 0x344a2ebc2bb10e1 0x144c3f3832101fa 0x3f45e6460b8a02 0x17562ea88708c3b) (w 0x1752310c36f081d 0x17622eac5d70c16 0x142c01f88690376 0x175443188710b1a))) (q (q (w 0x175e2cd886e8bab 0xf122eac8710baa 0x277449985d98c7e 0x17540cf883e8c17) (w 0x142c2c08954833f 0x21c42508863007e 0x1634258419f833e 0x67e438819f10ca)) (q (w 0x88612c8b870441 0x123c258c4c10c51 0x123205ac0b1016a 0x36b2260c49b0896) (w 0x16062ef89dd1266 0x25e2110c6790441 0x116422d83cf004e 0x55404782068bab)))) (q (q (q (w 0x24a43e1420784ae 0x189c15284948c53 0x18d60ba8dfa854b 0x12141d783e707c9) (w 0xbfe5ec82fe87cb 0x34621f3c37f075d 0xfc438463f8772 0x33c1b184588ca3)) (q (w 0xd8e1ce8490819f 0xe7613f80f70559 0xda222cc9a30c01 0x1304677855b0162) (w 0x11ac6c484c486d3 0x33241b48c6a898b 0x292a329c44b0936 0x1a8c06b8663943a))) (q (q (w 0x19ee3b3896d0ee2 0x30fa116c22d0b5d 0x2fe22d7c37f031e 0x1be233fc3fd161e) (w 0x192428d88fb07ba 0x35244be86690c8e 0x1c0435189330f82 0x3340b9468d8c62)) (q (w 0x17a628585e882e7 0x7f616781fd0db5 0x189c1c48db11899 0xb3e07e848f0926) (w 0x1a3e07380eb0d21 0x20d222ac455140d 0x1d1236dc0670b26 0x19c41a47038032)))))) (q (q (q (q (q (w 0x65c1c1857280cf 0x2a140ca8be28707 0x14744e841959c32 0x8b415847058626) (w 0x4424422d8b06 0x11041b34583908e 0xd9e45d89031196 0x1c5645e80011199)) (q (w 0x1cae27584f11c09 0x1a4239bc24715c5 0x118239dcbad021a 0x13c43d840cf819e) (w 0x7dc398473d89d6 0x14a629385288e63 0x2ada23ec15708f9 0x5b4505426984d2))) (q (q (w 0x1d16251898882db 0x24a2b0c49d0ac1 0x19cc1b6409388a2 0x65618f819486db) (w 0x17b2106c5a50419 0x19e45af44518b4e 0xbee34182fa8b4f 0xeaa2f6c2470fd1)) (q (w 0x1a402143ab8182 0xf9630f83e48087 0x1bca30fc9bf1619 0x1c0a3a4c6f91c4e) (w 0x18ac5a2474f801a 0x18ae21684a102ae 0x1d4e46180011165 0x1d6e5c5898f196d)))) (q (q (q (w 0x2a9a3b1c50b12c1 0xbdc4a247738566 0x1e764998d928f23 0x20020b7c52302dd) (w 0x160438b47d3979a 0x1f9e2d088588fc7 0x1fa601f82c10c59 0x2f5a3f6c0c910e5)) (q (w 0x2712404c88b12a2 0x166c481480b856e 0x359c47187949027 0x1b844df891513ba) (w 0x23cc2ac81c90dc6 0x22ac47e8389072e 0x20664b189c68f2b 0x1f4e07280ed0fa5))) (q (q (w 0x24b46cb806503e1 0x30f40e4861904e6 0x1b9c6b38ddf038a 0x1adc35e89bf123a) (w 0x22ac47e81090d72 0x20240be88130492 0x7163f385350952 0x12a44048ddb0fcd)) (q (w 0x30f429c41f18a6a 0x1c1c4df86e70e32 0x71407480ef03e2 0x202412488ab11fa) (w 0x1f9c40985350952 0x165447441c5919e 0x2b520e2c1c503e3 0x2acc65380e5013e))))) (q (q (q (q (w 0xadc37f82d915ae 0x27740f2409f84ee 0xce40728717055a 0x2c2c3ef41e59566) (w 0xab402b85ed00a6 0x1cfc0ba820303f6 0x26f453c8a131c8a 0x27c41181e505b2)) (q (w 0x92413b8a930372 0x23cc2ef854b1002 0x23a440988ab0b1a 0x1f9c01f82b70b2a) (w 0x14d425481c51012 0x3f4598898480af 0xf0c2ef854b1002 0x16342ca88f311d2))) (q (q (w 0x20f445582b71012 0x12a43f381b90a6a 0x5f40f8409f9026 0x7163f3809f10e6) (w 0x1e54315806b0fbd 0x24e42498d8d1bfa 0x3f429388bf0a62 0x16ec400819d0a52)) (q (w 0x23a4113854b1b42 0x12a445585df0b2a 0x204c124809f10e6 0x202402b81c50fce) (w 0x163447984a90a6a 0x1ebc01c83ae80af 0x165415b827714fe 0x7963f68056838b)))) (q (q (q (w 0x12a43f381b9038a 0xeea0f8c057017a 0x79453f87e702ea 0x10dc3ef8b7900d6) (w 0x15c05e85f903e2 0x327a0f8c8130fce 0xf0e15b82770b2a 0x6e407281f10fda)) (q (w 0x7c63f38057017a 0x7c40f28a931015 0x7c602b80bd0952 0xc943c58abb0551) (w 0x177c474810112a6 0x5d40048249013e 0x20244e285951656 0x9dc53f8a950786))) (q (q (w 0xe240f28a93056e 0x2f42c688f303e2 0x6e4254881300ae 0x15e29a883d0fce) (w 0x27e22684eb1965 0x1adc36087710bd1 0x79602b89048203 0x1f4c0f28d3911b9)) (q (w 0x142c482803f04ee 0x11041c381e511ba 0x79446e850b1116 0xf0e2cd890483e3) (w 0x5f422080d11031 0x1a644e48a2c8a73 0x1be47058a028bdb 0x1c244eb845b0992)))))))) (q (q (q (q (q (q (w 0x3442f68273051a 0x1e6c52089070342 0x5f422086e30eaa 0x92429c837306e2) (w 0x132430d8da08bdb 0x359c22d82711b2e 0x33042dd896d137e 0x17b4068817d122a)) (q (w 0x14e41b983710882 0xe343c044c98492 0x23cc2ac84c90346 0x22ac47e88e90b1a) (w 0x9240f288dd120a 0x21640f883c31206 0x14e62c689048993 0x104c5ec86f90679))) (q (q (w 0x23a42dd86df082e 0x1d943cc85950c06 0x14e447985df065e 0x22ac47e803f056e) (w 0x21644818249120a 0xf0c0f888dd0a16 0x1654264403f83ca 0x23f45768905007e)) (q (w 0x7961f580a2807f 0x1a640f8cd73174d 0x9dc156433d8d22 0xfae26c88be8787) (w 0x13260848c75021d 0x140c1db8ba50781 0x2b8a1e0cb710a12 0x269c6e54539849a)))) (q (q (q (w 0x2baa2f6c2df061e 0x16dc0fa461b8dda 0x300a315c65103eb 0x67c42d46518a02) (w 0x6842bd419f8c56 0x67c43345e38bc6 0x67e2d0883f0b2a 0x175a132c2651699)) (q (w 0x144c655419f833e 0x35ca2ebc6310626 0x320460d462b8e76 0x17a239fc2ef047e) (w 0x17a638b871f12e2 0x1e0617884df12e5 0x1dde318850b0eed 0x1e56341815919a1))) (q (q (w 0x21c23d7cb970e71 0x30a44d9419f833e 0x113c5c147d388fe 0x1f9e11984bc8fbf) (w 0x31ca3f6c91f182d 0x99c181822103b2 0x8864d28ae883b3 0x67a2d3c5a70cbd)) (q (w 0x1f40fc465f950a 0x170c6c781790482 0xc0c0cf407d922a 0x90626f83ea83f3) (w 0x17121f5c67713d1 0x19a41ff89a91c4e 0xd8c38143ff921e 0x20265be8b0686c7))))) (q (q (q (q (w 0xbdc52586111455 0x135c2a1876712da 0x1bfc1808c4a9027 0x9dc16080d90162) (w 0xdbc68483ae9047 0x1f3448a89711c1e 0x144c0ba866b0f8e 0x1ff45f1805300ba)) (q (w 0x2f34186833f036e 0x9dc5ff8b69055a 0x168454988d913e6 0x240c2ca88e50c62) (w 0xb042c688ef1a5e 0x29cc51b466b8636 0x137c07f836501f2 0x209631880db0e06))) (q (q (w 0x2f443fe8be10dfd 0x22ec26b8e4f1196 0x39405e8823104a 0x2f0c282861a9047) (w 0x17040e284110a7e 0x214c6608e0f0712 0x24cc3bc89710afa 0x1ed43dd87bf13ba)) (q (w 0x1dcc0ce84df0c92 0x2a540ba801b05b2 0x208c53f8c9f17aa 0x239447785590cd6) (w 0x16542c685a10c62 0x19c47a88a311b2 0x34bc18d8a931206 0x22ea033c2770582)))) (q (q (q (w 0x71646c88cb1a76 0x3940768bcd0ff9 0x71646581c50583 0xc6e467803f117d) (w 0x35c22bec4a91a8d 0xfc1b3826f0582 0x129c45d88cb0002 0x116a160cbd70942)) (q (w 0x2f3c465436789ae 0x2b242b6826f0ffa 0x18c417b84df13f6 0x19d448188d90576) (w 0x1a7a160c57d0582 0x1c2c322466b81a2 0x322c3088caa8d3f 0x129c0e248238a16))) (q (q (w 0x9dc03384a90942 0xf8c23840678b36 0x67c2cd82c0838b 0x13944ff406780ce) (w 0x13c44ce42c185ee 0x51e24c814687c7 0x67a412c0671201 0x9cc6c348278566)) (q (w 0x17402983ae9053 0x20be02d83ae80bb 0x1c0a41aca6f033d 0x11c241ec0ff01ee) (w 0x20cc0cf483f8d46 0x14c02882ae9067 0x2c6c298857090b7 0x4a42ec49d01ee)))))) (q (q (q (q (q (w 0x127407f80931272 0x217e2908cce8127 0x2ca21f1c4a307c5 0xd645c3486185ee) (w 0x9a4181822086b3 0x1c32110c6790566 0x47419c426983a6 0xace16d8d50823b)) (q (w 0xc0e6168e0b1539 0x22ea386c4a10635 0x295a431c90314ea 0x127c05048658c62) (w 0x184c67e48678ce6 0x11c2434ca570e32 0x283a435c6b9137e 0x15c46e486f8c26))) (q (q (w 0x21ce4a5853c90e3 0x73a23fc6a508fd 0x20fc3bf46a596ca 0x21de224873a907f) (w 0x135c318870b1595 0x52401f470b8b6e 0x27f40cf41498002 0x21be437828a910b)) (q (w 0x22ca447c4a51a8d 0x26fc403489395ce 0x131c1a1480782fa 0xc7c5a94343900e) (w 0xd8e41e8362863f 0x222c0be80d10e15 0x278a385c87f10f2 0x661b18019036a)))) (q (q (q (w 0x25da024c049033d 0xd8e13882db061e 0x28ba403c4df0429 0x227e2db8915123e) (w 0x22b617480c91405 0x1c241818ab51acd 0x3f454d48b98e3e 0x2f2420687e5061a)) (q (w 0x24364c7890e91c3 0xa72491c2eb0ad9 0x11aa13dc27b01b2 0x3612496c44b0936) (w 0x16dc34f494595a2 0x25b404a494b82fa 0xf2e00683ca812b 0x20aa4aac2f110b1))) (q (q (w 0x25865f780db020e 0x1d3a4b1c9551081 0x294a3a7c0170026 0x205c01f496b85e2) (w 0x127c43d48178002 0x4c1e5497390fa 0x140c2668cc28797 0x26162f289a092ef)) (q (w 0x22ba4c4c4a11091 0x13644c9c4a70942 0x1c36253870c933b 0x1d3a4d1c2db12e9) (w 0x23424d2c4ef09ee 0x10b43a749a78b5a 0x207c4848e489363 0x272649a8c0c9213))))) (q (q (q (q (w 0x149c46149cd9b26 0x2f7c40a49cf8fea 0x23ea40ac4f31966 0x3304301872903d6) (w 0x1de43cf83c51afa 0x1eec3de84871266 0x156416489430f6a 0x18c42db85df1a06)) (q (w 0x2e633980b883d7 0x102e189840b196d 0x139417b89ff0f21 0x1ed420b860a8e53) (w 0x177c2db8acb1286 0x1762305c6310ab2 0x182c26d853708b2 0x18c42ac8d9310a6))) (q (q (w 0x135c3b144598b6e 0x177c22c45d98c62 0x16ec0c1822688b3 0x18dc1a64183848a) (w 0x13bc262846c848b 0x3f43f2446d8c76 0x29bc3c18bf8898b 0x16540cf8389109a)) (q (w 0x16344278d31162e 0x18ee2cd88550952 0xc346be80950f8d 0x21542c6884f02a2) (w 0x94c42384410b36 0x18ec42488470882 0x1b647028859097e 0x15442aa84c707c2)))) (q (q (q (w 0x1a040ac84a91736 0x16544264095908e 0x131c48f82c902a3 0x10b46c985570f8e) (w 0x148c2c18e0510b2 0x213c04a85010a4e 0x2e6c2cd88550b1a 0x25634081590952)) (q (w 0x2540b784031c09 0x1a040ac84a91736 0x5be1de81a8812b 0x20d20d4c02b10b1) (w 0x223c423868113e6 0x212428e8d930f8e 0x6a404a87e507e6 0x1634427859b10aa))) (q (q (w 0x176442340958952 0x16344278989094e 0x166c42a80951096 0x129c00088468353) (w 0x6a60d488591312 0x2144421860b02a1 0x143c26b858d109e 0x177c318834d0a16)) (w 0x166c42a858d109e 0x94e04a884b09ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,4868350298464477935320818852593777),(21,16980385985),(26,1121514519010779269),(31,138546787311701),(33,454910294830161925),(35,53330676457503),(36,1026874047126208553),(37,6936846558568276579038940627583052),(43,138555177050236),(44,1153045214095073440),(46,972891881876021383),(47,127004264505479),(49,11363433067675876753413),(51,16711688304),(58,136348636086288),(60,16644972644),(61,68916926151806324590157960),(62,126035128835760960305438737),(63,3468280653922062213140),(70,62870636662084321626095751),(73,123709488201863),(74,1121520015226765352),(75,508963388446498869),(79,125909182669013),(80,9445872500154771898583),(86,1531274456545288211),(87,267425577478387965482737369108),(89,1544796801508032550),(90,68312389455026564260602003),(92,9335174021314206458072),(97,1824004582758588422),(98,3136239260595290284082),(103,841831266642862133021472489478),(105,262463237744553761983627837444),(106,563012082002829357),(110,4612194984564613455913),(112,14228553877),(113,123160269340830),(122,74961370777932934717628548),(125,136353871487108),(128,154487893975119),(129,1013424828009685150),(131,990910679572848773),(133,1771072098453525004296),(134,153937466695687),(136,16644874342),(141,76169411036720840718901395),(142,34156213174242234870497328),(143,633901773380059439514267467926),(145,1720437186572705854),(146,8412679160296561352741),(147,4169459615997507649616),(154,14094969864054763257903),(158,1932095923027591238),(160,210560839303228),(162,238048629981215),(163,1139528917520236703),(164,4169419072055183679529),(165,436900846740611092),(166,270245117116448776),(167,115465624150921100168511526),(168,136900472766504),(177,51177427936563469212387987540404125700),(178,123709488251087),(179,1616859344019447902),(180,218259904036963),(181,138554573168781),(182,9445872497403442348197),(183,9445872508401713119451),(184,1441214007528095761),(185,1769950940997263366),(193,34156213151735781605679149),(195,10773132750418941878276),(196,1787984032748314628),(197,10773348927599370608644),(199,968382232652865668),(202,1031430430359199906),(204,1026915284316102788),(205,841883855432596268745663037460),(207,1474612),(210,1324083581899038726),(211,15089945617330784911409),(212,1121515617180254248),(217,626472622134718654160500687036),(219,1035923583082487942),(221,4612194981816908365865),(224,1261034836450385940),(226,68725986730020),(229,107599010140683813456879657),(231,14906410425567597305909),(232,77380587498728999716487330),(233,1769972931565568044),(235,13209309965288424874031),(236,76473450290564718604460194),(237,2535563671855633374902139767603244),(238,117110136447109),(239,9445872508950931792053),(240,37783101291024319976538160),(241,4612194981816908087344),(242,66800826302577616448790670),(243,102266259734690),(245,309519165886922851918522531905),(246,1387137825576951828),(248,8276203673190637121831117018202178),(250,563012082606809129),(252,139101174472756),(254,105016045478050),(255,841883855432555732500256227348),(256,81923415244853),(258,1715933584797696041),(259,62871669760841434258464913),(260,228701170204689),(261,125359158239381),(262,37480722248663321169739820),(266,4612194984565083217961),(271,1139547060267884750),(272,1139543211641413813),(275,34156213174254881670037540),(276,131403989008559),(278,594281042661921448489972449430),(279,15975335260535250034708),(285,1914091971288031280),(288,138552692973661),(289,65289927291495658212737160),(290,495449291633688667),(296,3726481021160122384392),(297,9187347835802805248040),(298,1032519373351505834276999733268),(302,901309813685691789857815560200),(303,3726665689086615167007),(304,13577312605488041173069),(306,1085469776657268881),(308,32038895686787773401235486),(310,37783470270965980770877486),(314,1040429382202810518),(317,959370086870974611),(321,107598382906348208862437427),(323,27807507699143586621849612),(324,15385147558008749203492),(337,11806479192865823432752),(338,999917328065257639),(345,1387155418836852789),(346,12416524340),(351,37783101291024319976538153),(352,1391681012522197045),(353,1387177408666705956),(356,1711436585461653596),(358,1270082716897075218),(359,886432171481282706973655941223),(360,9445746396616225054879),(361,262466260059102798556430442500),(362,37782326446705681499455508),(363,963857191810539654),(381,596755108134178589692453453983),(383,487342837754783080039576437392414482276418),(385,14906410421716555046953),(388,51682885140499),(389,18777495616069006601509136089575776260),(397,138552828133500),(398,1117024664284880937),(399,1040437629144154287),(401,869299742987010207),(402,105014904504479),(404,1134993975838253151),(407,15237839329344845758551),(413,106115691356337),(414,58488323989294119036227468410065305604),(416,16644890724),(417,1032507282617142320124358205481),(419,1878047778421612597),(421,13209454080476299665487),(422,549499634189058140),(425,477902286077402023408285507729),(427,2150170653798176453410861072367660),(428,42041723942453838520268600758087327880),(430,1062275868309898563590751469634),(433,3726535069304258691113),(434,136901949825159),(435,12544348973407935283220),(436,75263823593770421912248452),(437,950348591616016516),(438,9335174029560744943764),(442,1459212463857246212),(443,1459221259950268420),(448,8449622214436684669076),(449,8707894651364148945029),(450,69219231389185426411004063),(451,436900846606368821),(455,262470492332633250670230126598),(456,1000289707808124493122096201772),(461,436896997979619336),(462,118209849376915),(463,1035945575865442438),(469,47832312872979),(474,17614360255194815450199064448174727207),(475,15053020595190753755202),(477,216195324518252552),(479,36876406926329292692013126),(480,1010265462141191375150966825026),(481,101167217819798),(482,108210888628097960200814670),(483,96718677764131257546350633),(484,1333127614860410897),(485,981900731069595794),(497,123709353992340),(498,5192923323600290436294946623955080),(499,7969952820925654171781),(500,4169401061502011736081),(501,76473450434700799750308045),(505,136904298913985),(509,2251609936497299083896645445173292),(510,14093821435703147896863),(511,4259612494375747470105333765986047986839797804),(516,1139516820946182196),(517,4612194981814492168223),(518,563000535318773820),(519,1121514519011033236),(527,51177428023221085793878941840464576518),(529,277330608654923736974124138512),(535,972890232742617221),(537,31133566403653505653219348),(542,8855446084306689687696),(548,188022797295635),(552,33854018585804027250196524),(554,1017935026518900883),(556,7748189987760825024799768849334338),(558,1837514832556367876),(564,15053034108739421585474),(566,5131999341297973902823682334802054),(568,169333179719716),(571,62129588387888),(574,8301967182756440096913),(575,3579091739247999762454),(579,1612345298024800335),(580,846777897163571333),(587,972894630655205523),(600,1017936126030790834),(601,1000287591745087702613702836244),(603,1878030185027371028),(604,126035018123768025208995866),(606,7674638256168252850309),(608,1121518367436087494),(609,15385071001762416369684),(610,968366288995155998),(612,15090697708023262289940),(636,3763487110841554223108),(637,138553499295956),(639,563017030879158366),(643,4169256917176542199816),(648,1585320400517718047),(660,123709488275615),(663,1116972981131706408),(664,1013430327178879126),(665,972895730300788883),(668,1441220607819128849),(669,28412155116929533650272276),(674,968378385838784671),(675,75264524615086170844102863),(676,990910679572979859),(677,279807698139019523464284676127),(681,1720437184223666223),(685,1121518367436087446),(686,15436906723),(688,1153045214430683343),(689,9335065929424987127954),(690,34156213174253781957345348),(693,13134644792563807584292),(694,563003285909987388),(696,981902929958592674),(699,115465624470698664615796830),(702,16711950529),(704,1860048775423770686),(723,5192923331761462150471321870934178),(724,876630),(725,68725987008565),(726,563012082606710825),(727,1040449725718372514),(728,227056533618739),(729,563000535318757407),(738,2271899778577775274351287710793772),(739,13429788193594314162220),(740,68725651283999),(741,20771479621279251839931340023090495532),(743,77380587593335930254500013),(746,6896281738756436541406337187848270),(747,563003285909807135),(748,4612194981816639873109),(749,1135039063399170237),(753,13208377720165357707305),(756,176478126530639),(758,563009331411771440),(759,77380144848943670346776751),(760,8523413689382341042342),(761,139104932782273),(762,13135342843908778795013),(763,131407076245678),(765,1139547059999383758),(781,262470492258846274375257702404),(782,1121514517668708511),(783,1032472521240347729596321701894),(784,1121514519010639941),(788,14906410425567597305902),(789,5679337161630752618207224728461330),(794,10921215642202641129513),(799,123160269267102),(805,1711436585126035516),(806,37783433323428591448727593),(807,210013029539887),(808,210021686665247),(809,9187478468785342161058),(810,886430358055547184898269569122),(811,127008694296791),(815,869298643609600052),(817,102770058298488782059905044),(818,18791702536),(821,563003285440004149),(823,9335047913926496157736),(824,141304224686144),(829,1589824000480477237),(831,34155954888307702462160927),(837,1751936540138848260),(838,6267574085787558647063809985314860),(839,1787965338030366724),(840,1787965337157812228),(841,1711436586065559605),(842,1751958533056086060),(843,1823994134176776196),(844,1842008532686258180),(845,959366236768223379),(846,15385147558008749203476),(847,309521886043794948979329105940),(848,3579082729298489475120),(849,3547445),(850,6490650879657526347626970868097077),(852,3318029),(853,3350797),(854,3481873),(855,13023761630398553096200),(856,1787960941393371154),(858,25994340227052891329839108),(861,3449113),(863,3514649),(864,3547417),(866,3350811),(867,3416349),(869,3514653),(870,3547421),(871,3383583),(872,3547423),(874,3252517),(877,1876131),(878,3252519),(879,4169459609949992255536),(882,3449129),(883,3481897),(885,3547433),(886,14352044320389790793794),(887,14499618272979467206722),(888,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(891,14794766178158820032578),(892,14942340130748496445506),(894,1878068121400131634),(895,75264118800221848410169512),(897,131951194325124),(898,495443792129032223),(901,5111731784858287578499800554184745),(902,138555176984700),(905,1860048775423967270),(906,139104865665236),(912,3547457),(913,3252551),(915,3318085),(916,563017029335294002),(917,8302030245798761267240),(919,3318097),(920,1207024624592855044),(921,9335183041157442216142),(922,756685010740740136),(923,1441220604597706769),(924,14610298737421724516418),(925,14647975850254233051154),(926,1117016417478811854),(927,4612235513111626752041),(928,72539681652918763341316112),(930,123709354033357),(932,519971729674304447843774417452243958054956),(933,671105069659865153),(934,16174612520),(935,131956026753228),(937,1139536064413335652),(939,3449175),(940,9445746397716004724881),(941,562997786539687967),(943,963850593599782998),(944,12876304794493026664514),(948,563003286044246078),(950,37783101313563211451580452),(951,1008886589873487968),(953,7121258461852519940258),(955,68725987008577),(956,3449189),(957,3481957),(958,13171389646529085603860),(960,563003285104500784),(962,3449191),(963,3481959),(967,14610379814311725465644),(968,169333179719730),(970,8892344074404737065119),(971,175930249584699),(974,1860055373164896350),(975,3481969),(976,30527885995230375845429289),(977,1661881595122647120),(978,175934544551967),(979,3468280652822080643092),(980,9335065928322052685958),(981,1121520016703504543),(982,51177427936563469212387987541813526534),(983,5679337159514763458467752835358751),(984,136354073264332),(985,4612194980714980483113),(987,1715933587817988144),(988,11843372695856515293204),(993,14906410425567597305916),(994,562996687028002864),(1001,56830176156968597671105409694923145234),(1004,12581165902558564524052),(1007,1031445275242299539),(1008,118211795656837),(1009,1445717609705685054),(1011,7674566190327676313649),(1012,9445854480806714507316),(1014,229256563753019),(1021,4612194981816908169281),(1025,125908847091925),(1027,4612194984565418762281),(1028,14094924823110016024646),(1029,1121501872479453332),(1030,16644972646),(1031,28789866504),(1032,4612194980714644938793),(1033,563003285440167989),(1034,633901773896658350518551879890),(1035,5839167553),(1036,30528513261094473681895444),(1037,14094852763866106617878),(1039,153934379515921),(1041,436899747228794902),(1042,16107708528),(1043,12953526324),(1044,15385134050510213914643),(1045,950360688592978068),(1046,125908511531156),(1047,7969930296327293436039),(1048,103366241058964),(1049,9445818439363231744052),(1051,307042076661112988414421516332),(1053,4612235513113841639501),(1054,131955824976004),(1055,196271214600228),(1058,59152694578462176571797440854736879652),(1069,104465953792135),(1070,1013428127349883027),(1071,9445818456959310586071),(1072,68725315641375),(1073,76171182027701718755057717),(1074,563009331411722288),(1075,1139547610023682263),(1076,794795288137866580532895547412),(1077,154489772744740),(1078,153935184994309),(1079,940927521757171778295085572116),(1080,138555176222816),(1081,495449291633688638),(1083,119998506430757941472149545),(1090,75264044851091775717294132),(1095,136904298897601),(1097,1026937271662444597),(1099,77380144799411771899838671),(1101,67132261031769992436841700808414363654),(1103,15385147569556372815908),(1104,1441255792191217705),(1106,279807395833728110513388732462),(1108,136349240836228),(1110,508962287592579113),(1116,71115847959994823887404515948463439876),(1124,11363649245956354228265),(1131,2150098845719447346883892655210500),(1136,41376582535055365371126535522213134376),(1137,13134536697925339521029),(1142,37480832969660160073408558),(1147,210014103412795),(1149,1819512527936544812),(1151,8302025743298779676831),(1155,12618036870511105556559),(1156,4169401060402500108305),(1157,896320791397974151),(1158,176480005636158),(1159,210015110283326),(1160,1540282755446382614),(1161,210013029818430),(1162,3416421),(1163,196820165517379),(1164,463922444504473607),(1165,1387155418836803634),(1166,3383639),(1167,3416445),(1168,4612235510914550038588),(1169,4612122918174616723509),(1170,4612235513113774637133),(1171,1720442135448969278),(1172,1819512527936528430),(1173,1819512527668027438),(1174,1121517267924459716),(1175,188022998622275),(1176,1531274456680013844),(1177,3383679),(1178,3137917),(1179,562997787881906207),(1180,123709488226454),(1181,153937332322312),(1182,972894631594729605),(1183,13134644792563942072388),(1184,563017030879060050),(1186,4237311749177297981555786200275051154778791982),(1187,169329153187890),(1188,169330361245749),(1189,309521886228262389716424663060),(1190,228705801322558),(1191,238047019040785),(1192,1157562001754161216),(1193,1612349146651205702),(1194,1134999469436674088),(1195,119309897203776),(1196,4612194981814492184624),(1197,828761847910023316),(1198,1116981224716894238),(1199,3121473),(1200,8117540287062052610181),(1201,1135012670488420392),(1202,549490835948290108),(1203,3449141),(1204,226505905651792),(1205,563017030878896190),(1206,3416405),(1207,53332153114644),(1208,3514721),(1209,9187455935386055524416),(1210,2398355985748044693524),(1211,53332421566486),(1212,32040223973969267557703684),(1213,1040450275608510614),(1214,210015110414430),(1215,3449173),(1216,27808430166961558508437516),(1217,1062975420302393508),(1218,309519166071417308204323258414),(1219,4169428086951623770150),(1220,1121515615501860904),(1221,210015110414398),(1222,153937332576278),(1223,3137857),(1224,226503757905968),(1225,136903760986196),(1226,549499632041312304),(1227,4612194981816908087334),(1228,19647332235247981995261972),(1229,1585320401323090000),(1230,1121515610737188950),(1231,210014103650355),(1232,309519165997544756919495245870),(1233,2398355985198288879636),(1234,1139542661952872654),(1235,68917036422390967108542505),(1236,262470492037476332793191841836),(1237,1720497661390233703),(1238,959370087072440467),(1239,968383332164452484),(1240,1080987620258488526),(1241,262474421489161483201370275844),(1242,14093875484396838723671),(1243,1139543211977121997),(1244,1387141674538803220),(1245,1720437186975481918),(1246,136901815607429),(1247,3416373),(1248,9445872508950931939516),(1249,963862685744357416),(1250,864792295672823956),(1251,25692699239112873404039188),(1252,1724947384343765052),(1253,30528992889958886600376340),(1254,4612194981816908365884),(1255,8412728730129971986462),(1256,495447640419844144),(1257,124830114099726113311481878),(1258,4612194981816908349520),(1259,3514709),(1262,3383655),(1264,210013231210558),(1265,116010826121366),(1266,210013029646387),(1269,15384967400829514850324),(1270,4612194985664729186352),(1271,4612194981816908103728),(1273,140754200232117),(1274,10478313637150787272716),(1277,563017030140600370),(1280,37783433282875301464145940),(1281,34155880939183128199897108),(1282,208915598680117),(1284,1445688469291941908),(1286,208915598639164),(1287,14020088513050138124341),(1290,945889561695021247652740915262),(1291,18135842865286575351300104),(1292,292768063391170577),(1296,175926222913567),(1297,11807303351597028188180),(1298,2150190453584585897409895756611588),(1299,1139514621721690274),(1300,1878069772278267964),(1301,4612235510914415722556),(1304,101167217803412),(1305,193520556744784),(1306,13134545706772720951337),(1308,9150584978438899777668),(1309,1139547610023633080),(1310,3514711),(1311,193528878342231),(1314,226505905651804),(1316,1531274456545771573),(1318,3579091739246523301948),(1319,563009333559541845),(1321,4612235516959917588540),(1324,14020088513050473668653),(1325,193522435891294),(1326,226507784724574),(1327,115154353777909426801123369),(1328,309514329740872988338164064278),(1329,1585329197751713809),(1331,114860497212360430753120276),(1333,1531274456545517588),(1334,193522435891280),(1335,229256563695669),(1336,153934379532305),(1337,117658348167263),(1338,563003285440045109),(1339,4612194981816639930460),(1340,103366442524836),(1341,7748358370276404903083675552161841),(1342,53332622876734),(1343,136901345706132),(1345,37783433354950489835978772),(1347,5839167519),(1348,1711436584052219964),(1349,1031448024491663508),(1350,4169450602750603296816),(1351,250466599549441634000837836016213566169129),(1354,828761849185280148),(1355,436899747228958751),(1356,136901815607460),(1357,136901949825174),(1358,14906410421716555104297),(1360,4612235519711112765522),(1361,886432171481282684980134993958),(1362,136352395370548),(1365,33249039131141550169825316),(1367,2941237),(1368,2629913),(1369,292766964349321236),(1374,137454121820307),(1375,1711498158918041660),(1376,15790975927630359339028),(1377,136903425654868),(1378,563017030140936245),(1379,68725987065909),(1384,14020088513050473570349),(1385,1441187618913329169),(1387,138551351550127),(1388,14093821435702678134815),(1389,1711436585126060123),(1390,1139547609218162872),(1391,59485103001838242485684987619474292740),(1392,972895731307806868),(1393,175930249584688),(1394,1117016417612955807),(1395,8389304373),(1399,19931496456),(1400,2150175606465544500002193808932908),(1401,1612349146651058246),(1402,1860047126156468231),(1403,186925366042709),(1404,64080189711547997661339780),(1407,77380587377133458239512721),(1408,756683909819277361),(1409,562996688168910868),(1411,1720442135448969310),(1417,222655533981702),(1418,117658348609669),(1419,1013430327178879174),(1421,118761685827731),(1422,3468379732013882720276),(1423,15385147566807594008612),(1424,68725181661244),(1425,193520556703775),(1426,74961075454363176883257360),(1427,423386197755600918),(1430,9150431838457100951686),(1431,33551491928950896100589612),(1432,69521019982594984262156422),(1433,4612194981816907989030),(1434,116011228922022),(1435,1612350795918622790),(1436,1657386792527913008),(1443,77380144799408473029337248),(1444,14020088513050473963580),(1447,77378373745326614956466321),(1448,9335137974922450845856),(1450,1333122117302255623),(1452,1080990368634101844),(1453,139104932765889),(1454,1607818055877165076),(1456,1040432680938946695),(1458,14942340134597927993410),(1459,8449568153646822473861),(1460,101167217893526),(1461,76473819184912146277613718),(1462,1612349146651205670),(1463,1261030437128667153),(1465,101167016493119),(1471,14228299911),(1472,1126026365982359730),(1473,1031445275242807444),(1477,1720443782971269151),(1478,972891881875767367),(1479,1135033556780195901),(1480,562997786539589663),(1481,945882303786117976143639724062),(1482,1720443782971244575),(1483,14647975849154721423391),(1484,118761685926023),(1485,9445746394416597434527),(1488,23623114843),(1489,869296994543485073),(1490,123314603042287727034376258),(1491,123323420617485105863835714),(1493,1130522268155822230),(1494,18790817797),(1495,1585320401255964703),(1496,15938495839774628634672),(1497,1441214007528095785),(1498,202317723689008),(1500,3023129),(1501,136349240926345),(1503,999917878962176159),(1506,98966181159044),(1507,7969930302377627287687),(1508,563003285909766175),(1509,53332421550142),(1510,1121502422034014358),(1511,968380035106226335),(1513,1117010918041362462),(1514,106115490029716),(1515,140754200232129),(1516,193520556793941),(1517,8892344059559182352544),(1519,1139529467276443853),(1521,106115490029732),(1522,68725986828350),(1524,77380587593326032837787810),(1525,47833453682696),(1528,7121289988699447361695),(1530,1117015317564457119),(1531,1139547059596730527),(1532,1612350795918647366),(1533,1139547059596730398),(1534,13208985767694482415717),(1535,106115624247446),(1536,1585329197751640141),(1539,139103723774005),(1540,122060220833942),(1541,968379483134885918),(1542,1711436585461653564),(1543,1842020080779714564),(1544,120960709206164),(1545,12987016794579311231025),(1546,136353669718109),(1547,208915598639163),(1548,153937332477957),(1550,1035950524204638342),(1551,139101174407316),(1552,9335178533710866424028),(1553,9445872508950931742893),(1554,1603340847884836932),(1555,139101174407332),(1557,193521630584909),(1558,175926222905385),(1560,63472786966907651102848931733105393708),(1561,107606942186589563183054925),(1562,1720568579890094159),(1563,14905446628855839596585),(1564,108312969494662),(1565,193520556802079),(1566,1333121018260430853),(1567,127008023158934),(1568,1603411766384828452),(1569,1265537886321950728),(1571,216195324518236168),(1572,1720568578346590287),(1573,869295895099048086),(1574,968378385436033183),(1575,972895730300797023),(1576,972895727079120967),(1577,210014103388219),(1580,9445602263833614090415),(1581,9445602263833614090399),(1582,77380144655278989489987729),(1583,51681409089595),(1584,2398355979150169522184),(1585,1040435979876712583),(1586,136353871487006),(1587,1715940185089040446),(1588,138555108892765),(1589,1121517267924459668),(1590,3579091739246523285552),(1592,1585335794821480533),(1593,1085473625552068770),(1595,436900846270316552),(1596,495449289687171103),(1597,7859209291242790887558),(1598,122060287959175),(1600,209461327659056),(1601,972895731106570399),(1602,4169428084750654242847),(1603,9335065929974743072916),(1604,3579091739247865643028),(1606,1134999471584419880),(1607,563003286044188725),(1609,81304430810679363213336642),(1610,4169459609949858037808),(1611,175926222889001),(1612,64683730018394713165889576),(1613,37782510954696409709248534),(1614,9445818456959444811989),(1616,756692158707171368),(1617,972895731307823254),(1618,7859128219301800099880),(1620,1720437186975457367),(1624,1842008535035191302),(1625,1031448024491663570),(1626,1657439569421647920),(1627,175926223011871),(1629,86441664509200697687007254),(1630,972895731307823239),(1631,13577312605488510672941),(1632,1603340847884836900),(1634,563003285842878486),(1635,1134986277444886544),(1636,990910679573217413),(1637,103371053495136415403098134),(1639,9445818456959444811991),(1641,68725181521982),(1642,1603336997177827369),(1643,1657454962584379440),(1644,1031443076219551892),(1645,1040435979473903751),(1646,972895731106570390),(1647,1657386790648406055),(1648,36875853429412795251048468),(1649,972894631594926228),(1650,1441187619047546897),(1654,999917878962176135),(1656,12080816263),(1657,139102651064525),(1659,1540287703718486023),(1661,1333127614860394513),(1663,7139687986974379796684182502031364),(1664,13577312605488510509093),(1665,13245325257006199382081),(1666,13577312605486631624745),(1667,495449291633590334),(1669,8228220748206714683528),(1670,1585320401323089951),(1672,102770058275970783923052564),(1674,9335065929974743187652),(1678,1927609368179474524),(1679,125906229469332),(1680,196828688343107),(1681,1441220604597878837),(1682,7969952820925654245509),(1683,563010433071169621),(1685,68725181661206),(1687,139104932790465),(1691,4501514517374382620752),(1694,14020088513049064382509),(1696,139104932864184),(1697,115460385735012014806450286),(1700,210014103625815),(1701,1720563081526566943),(1702,13577366650333441073200),(1703,262472003526792244406432153644),(1705,1022438075987951764),(1706,193520556818509),(1707,32038674249289998237229062),(1709,1139547610023649464),(1714,122060287959187),(1715,11363649242107862130708),(1716,7969952822025636069509),(1719,105565801316527),(1723,8117540287063663362181),(1724,1711436585125765173),(1726,1720443784716410942),(1728,63473172402018691619650015179443634207),(1737,1720443784716410974),(1738,68725181521973),(1739,2150190453584401461496005454520324),(1741,402911936794586905668454704529741002719236),(1744,33249260523574189116170278),(1746,487302628465916385529092530473523625476100),(1751,6247244621162532862840330308976646),(1755,1612345298024652847),(1758,1012738319093439253098075930628),(1763,30226355566147163803279364),(1766,1720513053948960862),(1772,1711473419906539573),(1773,11363649248705133223956),(1775,11363649248705133256724),(1777,14610298719827592028177),(1778,11363487112520941248532),(1781,1720437186371239983),(1782,119688268305299409180672066),(1786,1387137825308483604),(1788,855785095411523719),(1789,10920936388789107236900),(1793,126035128804232467466305562),(1794,981897982156013608),(1800,1080962874132307989),(1801,14094753691269427855407),(1803,11806425149670295044143),(1804,106115691282594),(1806,13577312601638340788271),(1810,1008893737839919200),(1811,1720442135448633391),(1815,1657386792527462447),(1816,136350113390724),(1818,1878091761571389541),(1823,7342632901535245418628),(1827,2535563671855448907461402672087084),(1828,1585329197751697425),(1834,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156a1dec9711801 0x14044e18513098a 0x177c42584df069a 0x211c318858d109e) (w 0x166c42a809504a6 0x116449a82c8812b 0x27743b882fe84a7 0x100e2ef86b70d82)) (q (w 0x34ba0b7c4ef02dd 0x25604a88590352 0x67a0d4c6110699 0x25442b442d8912) (w 0x12264e18a5a88b3 0x159a25fc0cb108d 0x1cd2291c5bb1a02 0x112c6718d690a66))) (q (q (w 0x160e3d387e48aab 0x15540168d0b1c09 0x2b842998b990e6a 0x14ce24c844b091a) (w 0x12ec299837f031d 0x328c225848d100a 0x33240c745338932 0x2014651853308d6)) (q (w 0x14ce1c4844b0932 0x151a2aac64112c5 0x10c41f545478a4a 0x1c844b18cb687d7) (w 0x94c0a8460b8f9e 0x163442788511086 0x211c26b885508ea 0x267a31dc8590b36)))) (q (q (q (w 0x18cc3da89fb1266 0x17fc2fe89a90c96 0x348c19c82cb047a 0x140429f841301aa) (w 0x1aa4040801b06d2 0xce4165823d0de6 0x1a7438c8d2302e2 0x1b2c4b889f50266)) (q (w 0x24b42638ac101aa 0x2014428884306f2 0x338c2aa80bd079a 0x254420849b0896) (w 0xccc18683648bfb 0x1aa604a88410d03 0x1404354879d0e2d 0x67c06d8ca506d2))) (q (q (w 0x112c67185550bfa 0x166c42a863b0936 0x16344278859100a 0x25c42444369812a) (w 0x155465286810e3e 0x12260cf80951082 0x17f604a80e51015 0x1b0448e84490fa5)) (q (w 0x214452d87710eca 0xf3424485fd198a 0x21242c6884f033e 0x122642c83691386) (w 0x137c04a89231081 0xda442c84891092 0x2544b1856c8913 0x1224423885909ae))))) (q (q (q (q (w 0x23821b4c3691092 0x258c04a884109ae 0x210442c8a75033e 0xc4c4864489812a) (w 0x381429587e5196e 0x21042ad8cdd0a02 0x2432295c44b012a 0x131465b83130a26)) (q (w 0x2542aa88410a56 0xda442c8489108e 0x122654d819e86d3 0xda623a898906d1) (w 0x323404a89631931 0x192a262c85906d2 0x1b0448f87711826 0x14ae55981090d72))) (q (q (w 0x288a2adc9bd033d 0x1f0453345fd8192 0x1b3409b463b8ea2 0x67a340c4e50c76) (w 0xa5c0cf418d831a 0xa6e14d819e852f 0x67a14cc299033d 0xc040cf42b7856e)) (q (w 0xa7614e819e8603 0x67a14fc29f033d 0xa4c0cf40d981b2 0x36e06d819e8527) (w 0x67a14ac295033d 0x9dc0cf41918322 0x9e613c819e84ef 0x67a0c9c193033d)))) (q (q (q (w 0xa041624197832e 0xc1e183819e858b 0x67a354ca79033d 0x256c0cf46d99532) (w 0x1d8e53f819e8e6b 0x67a3ceca95033d 0x27140cf47d3944e 0x20d6596819e9017)) (q (w 0x67a429cb69033d 0x2ffc0cf48e197a6 0x248e60f819e921b 0x67a4a1cc27033d) (w 0x2f8c0cf495b98b2 0x271662d819e937b 0x67a418c831033d 0x24f40cf49d997aa))) (q (q (w 0x276e5f8819e927b 0x67a4efcca5033d 0xcec0cf436586ca 0x1a6e34d819e8677) (w 0x67a3f0c7e1033d 0x28c40cf49e79a3e 0x27c6611819e93d3 0x3824fbcc7b033d)) (q (w 0x7740cf40e18502 0x27e61408d6e83bb 0x38424fdcb6b033d 0x2f6c0cf49fd8502) (w 0x1bfe37f819e93ff 0x67a0e8c1d1033d 0x77c0cf416d82da 0x281e5f4819e83bf)))))) (q (q (q (q (q (w 0x67a17dc2fb033d 0xa045e249f393e6 0x158e14085629417 0x67a2a4c549033d) (w 0x26b40cf4497892e 0x6560ca819e935b 0x33c21c1c383033d 0x2d9c0cf42818502)) (q (w 0x1dce3b9819e9423 0x67a1e1c3c3033d 0x9ec0cf482b9056 0x7660ec819e84f7) (w 0x67a110c221033d 0x163445a419f92c2 0x177c1e24961917a 0x3cc3af4a138ab2))) (q (q (w 0x354c2b9475f81f2 0x18e06680629437 0x28763f780010fe1 0x287e0368d251151) (w 0x2eca513cbb310ad 0x10944d847b98f72 0x9344348170884b 0x5ac4c1486985d6)) (q (w 0x65c06d803b08de 0x197a0b5c4971152 0x10745924197840e 0x142c38942078822) (w 0x12ec1f087b088df 0x247435d88769307 0x2a7443bc7170e36 0x133428586f90e72)))) (q (q (q (w 0x2c4c18449b189ba 0x23ec378810d0d22 0x325c6168bad061e 0x26c42f481010666) (w 0x355461849b18a16 0x40449987711742 0x30b464b86b70d82 0x28be05f8308945b)) (q (w 0x23e443b8a2d0e75 0x21ba43bca2f114e 0x1d12437c9bf123e 0x1d1600a885d0896) (w 0x332242ec7a70ffd 0x22a2516c44b093a 0x28b4518c7030b36 0x1d1424e844b1732))) (q (q (w 0x28b66648a0a8e8b 0x40e2a681030aa1 0x221a51bc6311b01 0x5943a74a41904a) (w 0x1d1427884eb0896 0x1cf4225816489d7 0x13ae3a284eb0b36 0x13c627684f50ae1)) (q (w 0x8b201fc001007d 0x25b4688422d8c46 0x87c2ab4745937e 0x319c5074a43968e) (w 0xab41578277061a 0x18c46818b6d033a 0x35f2507c5b70bbe 0x135c12949c99392))))) (q (q (q (q (w 0xbee0ac82fa948f 0x178a1f0c3e109f9 0x37d414587ad0c2e 0x1eb611c8e1c89fb) (w 0x292e17b84df0d39 0x2f1a528c4cd15e1 0x16ac4824a55884e 0x113c22683ca94af)) (q (w 0x8ce1198ae28797 0x22a202dc05b1215 0x7764f381dd01b2 0x206a226c06d14a9) (w 0xe6a485c91d1266 0x2ee440f439b883a 0x279e125841d0c12 0x311c14882391255))) (q (q (w 0x133434c86f902f6 0x14f45d38cf70826 0x23e4453850b18ee 0x30ac35b891d137e) (w 0x301c47886c10ee2 0x43c35c8a4b120a 0x1d2495c0c900c2 0x804054892b0736)) (q (w 0x24040648061005a 0x131c3ef439b8b26 0x1bc0398e490e06 0x164c480845900ea) (w 0x113c51f8b828fbf 0x182641b86089257 0x298c12584cd0a12 0x1f7251fc41d1c92)))) (q (q (q (w 0x37d44958a3f1776 0x229c2af839b0fbe 0x30ac35e879f137e 0x1ae452586c10ee2) (w 0x24040648061021e 0x5c403a439b8b26 0xe6c44482e91766 0x32408786bf0e3e)) (q (w 0xe6e2c9890100c2 0x1be42b806f03b9 0x4ae04e812b1c91 0x1aec3568971103e) (w 0x92438d871d0e3e 0x1abc72441dd883a 0x4a620e812d0252 0x1af409786ad0139))) (q (q (w 0x5c4094810f1212 0x276124841d03ba 0x25c4094cc2b0679 0xeec06386e901de) (w 0x9ec0ba85070392 0x222412488f9114e 0x434094412f8152 0x1c7c35d8971175a)) (q (w 0x4bc16c8bb30e36 0x1c403688a90152 0x2224037809d0fba 0x240403088f9114e) (w 0x792037c39b0b26 0x197c0cb8257011e 0x34343ff89d902aa 0x1dc5c183ad098e))))))) (q (q (q (q (q (q (w 0x1b6c004844f092e 0x6e4037839b06fa 0x92c0954009807a 0x1c0c03887dd083a) (w 0x43435e86ad0012 0x229c615833d007a 0x164c480806111f2 0x2606380bf017a)) (q (w 0x161448289b511e1 0x243b289331246 0xe6c2c98901017a 0x17fc0e4400980de) (w 0x137c0ba85430c96 0x248c413890513d2 0x22a406c89ad05b2 0x9dc4138a1110b6))) (q (q (w 0x247c3738771032a 0x43c35c86bd0d82 0x240403086db0012 0x26037839b0b26) (w 0x1bc004859908b1 0x292c3e38d928013 0x337428085fb120a 0x2c44bd88f11472)) (q (w 0x164c480837d092e 0x2f424c844b1006 0x24466882d005a 0x1bc5cc870280df) (w 0x20b42258499005a 0x262c98009119a 0x1be0ca8827055d 0x85438c826d1451)))) (q (q (q (w 0x71c0d0873705e2 0x1cf448283f115de 0x222445384c709e6 0x23c4480824b00de) (w 0x164c36d80610b0a 0x1c7203bc00911b6 0x33942da809d8476 0xac414a830d0ae6)) (q (w 0x1dc659862313c6 0x92c13b806f1112 0x14402988f10fba 0x14bc381858500da) (w 0x1b6c05e802d0402 0x236c2c9890106fa 0xbdc27e40778012 0x65435187850192))) (q (q (w 0x35f444487cf0f92 0x14c158830d12b2 0x23e4453803d00a2 0x32417b869c80a7) (w 0x176c59c829d0f36 0x1c0a054c5730b6a 0x92c054802f00a6 0x23c442b8a1f0fba)) (q (w 0x188c2c285990752 0x336448284c70c4e 0x1dc1c08c871516 0x128c480837d0db6) (w 0x236c2c9809f084a 0x203c560402f8012 0x11ac26380c900c2 0x113c68a890505ee))))) (q (q (q (q (w 0x128c1be802f092e 0x2982004c00911b6 0x248c16c890509be 0x143407682770532) (w 0x14e41e890c805f 0x1d9467b8bad19fd 0xcbc0598a2f0d6e 0x1de47c88a70a16)) (q (w 0x109402e802b02d5 0x1dc46d84a3013e 0x215c1be806f033a 0x14c466858511e2) (w 0x16640ca82771422 0x1b6c2c989010012 0xac417816a80bb 0xdf4251809f084a))) (q (q (w 0x1ada037c0090b26 0xbc05e8109065e 0x1ffc03788db0a1a 0x233402e80e51c62) (w 0x6544788a1100a6 0x164c480858504ee 0x2fc19e402f8db6 0x1f8406c870280a7)) (q (w 0x5aa02ec593105a 0xebc279873d072a 0xdf42c9809f084a 0x38fa037c4a30012) (w 0xebc659819f0c4e 0x27c212806f092e 0x164c1be86db0946 0x9dc71f40778012)))) (q (q (q (w 0x2a636d800f000e 0x2a44fb83a708e5 0x332a054c37d0db6 0x6744f180f901ca) (w 0x1c6c48e86e50386 0x215c1248bb30e2e 0x5d40c988a905b2 0x118c4158a110532)) (q (w 0x2404313843f089e 0x233401788890b26 0x31e03b88db1006 0x14ac63685bd0615) (w 0x137c17888070f02 0x141c0d98069120a 0x23e445381750ade 0x2404444824911b6))) (q (q (w 0x30ac0f841298d52 0x25c439d84c90257 0x1c6c38f80e90d76 0x4a416c8bb31566) (w 0x229c2cc88570492 0x22242c9890111f2 0x236c40188cd005e 0x4be5c180bd00ee)) (q (w 0x1f4c55980e510a5 0x31e063812e82d7 0x1e0416c816b1209 0x104442b82490252) (w 0x11cc1d780bd0b32 0x200c46680a9018e 0x236c004837d0db6 0x22242c9890100ee)))))) (q (q (q (q (q (w 0x92435040a9805e 0x23340c982d910ae 0x112c232882b0532 0x240403b88db0c4e) (w 0x131c01788890b26 0xb6435040c78152 0x131c13b82990253 0xbc44482490152)) (q (w 0x1dc46d85931202 0x3a435d862a825f 0x31b4559871b0b7a 0x24141788ae3100e) (w 0x22a43ee8a55134a 0x36c06c84671212 0x229c1be812f017a 0x1dc46d800911f2))) (q (q (w 0x222412480a9098e 0xbe2c98901005e 0x1de24c8b9900b9 0xbe063802f119a) (w 0xbe017859910ad 0x29da054c30d0fc5 0x2fc26440c78a16 0x1bc205fc6bb0e76)) (q (w 0xb7417686eb1bf6 0x14f443b8c6d0ee2 0x209c44482491caa 0x5d414a882d119a) (w 0xbc47c85931202 0x215c03788db098e 0x4be2c288f10b32 0x23c426380c71209)))) (q (q (q (w 0x20c20b5c90111b6 0x240412484c70252 0x209c46d88571112 0xbc0378599025e) (w 0x29543ee41298b26 0x36423389091152 0x17ec09480bd01b6 0x131c004837d02d6)) (q (w 0x236c2c2859910ae 0x1be2c9890100de 0x1bc466844b00ed 0x241466b81b280df) (w 0x1afc3cf871f15c6 0x222412485350d7a 0xb746cd40779202 0x1ba464b8bb30316))) (q (q (w 0x4aa094c2490e3e 0x1a5c36b812912e2 0x42426480e90e76 0x215c4448077175a) (w 0xf447882b5104e 0x36414988a90b0a 0x229c2af80bd01b6 0x200c466802f11f2)) (q (w 0x4a62c9890100de 0x3a4607873b03e1 0x422095cc2b175a 0x434615812b00a6) (w 0x15bc14e4053975a 0x2ecc48282d90366 0x14d43b8872115c6 0x1bc0948b830c4e))))) (q (q (q (q (w 0xbc41388890492 0x2282094c5931202 0x14c35f80770e3e 0x229c41388890252) (w 0x200c466802f11f2 0x164c48088f100de 0x14e2c2859910ae 0x92457180a900b5)) (q (w 0x174c4828aa51112 0x23c42b988570796 0x16641c489f7072a 0x16143138623052a) (w 0x10946598a8b075e 0x14c46d84a3013e 0xdf436d802f00de 0xbe00485931202))) (q (q (w 0x14e1dc8281073d 0x5641a88b151661 0x274513406f91b6 0x1bc44482e90492) (w 0x153408385730b6a 0xe5420387030a9e 0x188c22780530796 0x240436d8cb31516)) (q (w 0x23c41d784eb005e 0x128c2cc88570b0a 0x164c46d809f084a 0x36ba029c37d0012) (w 0x15fc35181a30342 0x1a7432487830f82 0x1be17b85df0c62 0x131c27989050192)))) (q (q (q (w 0xe24478885700a6 0x10941d785850b32 0xdf446d84a3013e 0x23e445385931202) (w 0x32c2029c02f0012 0x302203bc4c9021a 0x2334280851318ca 0x24cc08880c71b26)) (q (w 0x24042638a050f6a 0x2414029802f0b26 0xbd43d680d2813b 0xa243cf810d0586) (w 0x1d9c3b586c10d46 0xeac1e08ba50ee2 0x18cc2818ac4813f 0x241426580c68153))) (q (q (w 0x27440188cd00a6 0x161447885931202 0x1dc436809e81a7 0x241447c88a710d6) (w 0x14c04e8803119a 0x164c4808857005e 0x27e069858511e2 0x24744ee8af308f1)) (q (w 0x34e28485e10716 0x14c48284df013d 0x2a3414281c0813f 0xedc26d85bd0c96) (w 0x1dc06980a9174a 0x1d9c3b286c1123e 0x31c47840a98ee2 0x2f450d40c79202)))))))) (q (q (q (q (q (q (q (w 0x9c46bc828b0b6a 0x185429b847a820f 0x41a086c5e30f5a 0x31c08686f505c6) (w 0x247c48e89dd0f3e 0x1ae435b86bd137e 0x2a41e08077181e 0x27c0ba817702f6)) (q (w 0x23e4453837d10ae 0x164c4808905005e 0x23342c288f100a6 0x1de2cc809d1006) (w 0x8e43b886f5174d 0x311c36082f305c2 0x1a40bd8bad029a 0x33447c88a710ae))) (q (q (w 0x240401780530b32 0x276029850b0b26 0x17ec1c98a0b0485 0x233441688030932) (w 0x241be801b013a 0x41204ec077005e 0x92c07286071772 0x1f7424985df00d6)) (q (w 0x109c20288f110ae 0xebc2c285990822 0x126405e85fb0726 0x24041be882d1006) (w 0x2603b80090b26 0x24cc28585df1035 0x42435b809f923a 0x2e9c60781088153)))) (q (q (q (w 0x23e445380c90a16 0x24466809d005e 0x1adc2c9890100a6 0xf7c09840c78eca) (w 0x1e7c39c860509ba 0x1dac32789070d9a 0x2e9430882cd0ee2 0x35245838ba71726)) (q (w 0x1c44361850b0bbe 0x303c34b80050d22 0x229c07780e901da 0x32404f832b11f2) (w 0x164c4808053013a 0x1dc0178c0711e2 0x24cc48e8009119a 0x27c0294005818e))) (q (q (w 0x301c47885931202 0x31c00488cd00ee 0xd7438f4107805e 0x142c2ef81cf1a92) (w 0x3bc0748c0f0d2e 0x24cc0028889020e 0x27447c88a7018e 0x23c42c9890100a6)) (q (w 0xbc00488cd180e 0x365c146400580ee 0x251c244402f837a 0x184c351809f01ca) (w 0xd343b88765061a 0x14e2ef853d10e6 0x104404ec1570a9d 0x20140a3409f8fa2))))) (q (q (q (q (w 0x210402389de818f 0x2132083c857012a 0x144c083867f19b2 0x13ac42a884b0a66) (w 0x21042c6884f0b36 0x215c24d844b012a 0x19ba083c0c70fca 0x2c04401837d089a)) (q (w 0x177c33f8c79109a 0x13ac42a884b0a66 0x21042c6884f0b36 0x140406387e5012a) (w 0x215c24d810719da 0x16cc3f240c78896 0x131c42c88410a52 0x212c402865312c6))) (q (q (w 0x31c42b809506d2 0x243c2aa8140820f 0x140429387e50626 0x216404a8841020e) (w 0x215c06383691096 0x1a343e08ad0818f 0x3282083c6310d46 0x10ac23e86030fce)) (q (w 0xc344d081570122 0x23dc3348ca90fa2 0x24cc3cf85391c26 0x1f043da87bd0e42) (w 0x131c395864907e2 0x212404a88411086 0x213c2ef8631018e 0x1802086c8570b1a)))) (q (q (q (w 0x1c843cf8171013e 0x268432387c10f7a 0x19a4654851b0622 0x21044218b0711ee) (w 0x12940638849012a 0x163442785df0c62 0x54204fc10d10ae 0x27c3e3891f181a)) (q (w 0x19f464e409f90ae 0x1d3442a410d90ae 0x215c04a8963013e 0x10942a6409f8c82) (w 0x13cc05c810d0223 0x129404f80570ce6 0x2e4088409f90ae 0x2e642b84a50ce6))) (q (q (w 0x163442789630815 0x215442b80951082 0x27c3f280b910b2 0x153421d815c8173) (w 0x129404a80b90cfa 0x2e2a05cc09f10ae 0x31c424810d8c16 0x215c04a884110b2)) (q (w 0x129405c85510ce6 0x2e604f87e510ae 0x2e4279810d10b1 0x254420809f0fca) (w 0x27e063884910ae 0xb74494823d0721 0x104c37c87c305da 0x2e638b87650a82)))))) (q (q (q (q (q (w 0x3241748a09039d 0xc3448384890df2 0x19b407286130c22 0x2474499890b160e) (w 0x14c26e84cd0172 0x21442cd88550bbe 0x21242c6884f1086 0x215c04a8841018e)) (q (w 0x212c05cc0c71386 0xb6c6ab409f813e 0x215a086c23d130e 0x35dc1b541118b2a) (w 0xa045ef8c1d089e 0x163440282d11c0a 0x129c339809f018e 0x432094c4f310ae))) (q (q (w 0xc4c38287a7071a 0x1f942ef81830cfe 0x5bc05e84250252 0x28ec339836d056e) (w 0x44442680b91096 0x21042c6884f10a2 0x31c4248857012a 0x2e62fc809f0a02)) (q (w 0x2e4063c59b10a9 0x273406340b990ae 0x213c42689f305d6 0x140404a88410b1a) (w 0x212c2528859013e 0x44442b80b9098a 0x21542aa89cc818f 0x212c063867d012a)))) (q (q (q (w 0x216404f8501098a 0x215c2c6884f0172 0x27c088884c813f 0x27744c48654813f) (w 0xc34583860f10ae 0x19b41fe87e501fa 0x355a05cc8490bbe 0x1164420404d809a)) (q (w 0x4361888dea818f 0x74c307872d0789 0x2d92094cc530cd2 0x19dc667412b882e) (w 0xe941f78570825f 0x54649b803e8283 0x5ae23083cf03fd 0xbfa0c9c313121d))) (q (q (w 0x26a20cbc9dd12e2 0x141428782610a46 0x2e43cf81d711ee 0x1dac39089dd1266) (w 0x210c42887710eca 0x177c088884d0ab2 0x12fa05cc767122a 0x44aa8b03013e)) (q (w 0x27c423803f0882 0x13940f540c7818e 0x211c088884d10a2 0x163442780c7013e) (w 0x6ce42a80951082 0x212428085270b05 0x25d20e0c2e9018e 0x32dc18987170b62))))) (q (q (q (q (w 0x13c424980fd0fca 0x177c17481c10a9a 0x19cc43382b7084a 0x20140d988591ab6) (w 0x128442a858d109e 0x211c06580c71092 0x6ce04a8841013e 0x1e0c287896d0335)) (q (w 0x32c17f853d0806 0x210c42885df0172 0x16344278559018e 0x136442a8111109a) (w 0x6cc425809f108e 0x246a04ac0951082 0x117c30c86110582 0x1cc204fcac113ae))) (q (q (w 0x166c04a40b98d4e 0x13d44e0409590ae 0x44629087b0818f 0x842dc869908b9) (w 0x2fe20cdc5690ace 0x1a5c181416782ce 0x24d45c541b390da 0x24cc0a741c1981a)) (q (w 0x2b820a7c5df13ba 0xdfc1d781cf805a 0x8f402641dd880a 0x25820f2c57b0af2) (w 0x218c443421589b2 0x130c61988ec8477 0x92c11b896d122a 0x1ae430b861904e2)))) (q (q (q (w 0x34440f8251188e 0x90e035804902fa 0x9460fc858d0dfd 0x22bc32082430ea5) (w 0x334034814c8487 0x2cbc5b68376819b 0x6fc39384d5138e 0x2b4222830f047e)) (q (w 0xce41818bd904e6 0x19406681b30666 0x275c38089dd029a 0x4244df871912e2) (w 0x2b614887090d7e 0x32520dfc59d0129 0x177c125841d133a 0x9b64ce834c84af))) (q (q (w 0x95c3eb8b4f14e6 0x198431785df0c5a 0x232c2c688c5103a 0x95e15d86750b36) (w 0x9ee5d1815506b5 0x107440f8bb90c0d 0xc8c13d87d70496 0x18b42ef826d14e6)) (q (w 0x166c465881d0c5e 0xaec33a858d118a 0x264c30883868497 0x1f5c13d8a7304da) (w 0x177c6978e1913ce 0x23142cd88cb103a 0x16d415d86750b1a 0xbf4064824b0cba))))))) (q (q (q (q (q (q (w 0x230412b830503f2 0x2aaa125c675012a 0x49457f8a730bbe 0x264c12182510fae) (w 0x131c6978595094e 0xaec01588c10496 0x1634462881d0cea 0x90e04a859b1196)) (q (w 0x10cc35f898d06e9 0x6c51280c11172 0xaa4072875f04de 0x2d944e8830d055e) (w 0x16e434a86f30e4a 0x1fc40ce81a10346 0xd8c0c18da1044e 0x224446385df18f2))) (q (q (w 0x230c02481250492 0x232c04a858d118a 0x6e121887b0b36 0x7fa092c1a91911) (w 0x1c6438d896d0d76 0x105c20981250d4a 0x165400d41a9992a 0x165445688c28037)) (q (w 0x232c121887b012a 0x165446141ff8b36 0x6c0ff82b6844f 0x19cc25489f28037) (w 0x16840ff801b1182 0x1c0c07982d68037 0x27a0ffc3650912 0x10f41d7409f81ae)))) (q (q (q (w 0x252121c48b0c7e 0xb1c629424b8b2e 0x33cc236857084a3 0x198212bc3990896) (w 0x2312136c5fb0e66 0xadc3ff427b8b1a 0xa146ad87fe850b 0x165402442859002)) (q (w 0x168404a428988ea 0x1fcc3ff8289052b 0x4b44d84285850a 0x39402986b70212) (w 0x165404a8885065e 0x1fdc3f98a730b42 0x1ffc2c682b71476 0xcac14287f1143a))) (q (q (w 0x14e40087eb0ff2 0x14c3fe859b0ffd 0x31e33b80c680a7 0x1092096c59f0129) (w 0x3f43af4285886a 0xac657b803e8513 0x762160c4051305 0x9dc3b941d98812)) (q (w 0x2d605b80b48587 0x186a166c5a50b89 0x179c4c242d186be 0xb76175886e85af) (w 0x6217ac48307c9 0x18c47094019907a 0xbfe33c85a685fb 0x27a0a0c3a30281))))) (q (q (q (q (w 0x177c2a5409f85ee 0x6360c680948607 0x252133c2670129 0x166404a43058b0e) (w 0xc8e2c580948617 0x25219ec58f0129 0xae404a42bd857a 0x6460c880948573)) (q (w 0x25215ac2b50129 0x6bc04a41ab8356 0x1ce0398094835f 0x2520d6c1ad0129) (w 0x6e40db4095839a 0x6660dc8198836f 0x168a0e6c1b904d5 0x6e4162426b8372))) (q (q (w 0x38e12180e28373 0xd6a121c5a507fd 0x1ce2133c2670572 0x1f3c6a542c58e76) (w 0x8e471743518eba 0x12541d0848e86b7 0x43c02086b486bb 0x2ac06887450d72)) (q (w 0xa1c30c898086bf 0x7600f8021003a 0x1b244bf89670cc5 0x43c00e835f0266) (w 0x8606887450d72 0x2eac4788c4105fd 0x239c24c8839187e 0x14451840098012)))) (q (q (q (w 0x2b841d780b1005a 0x24140048a3506de 0x2ba004c17d0932 0x1f6422d86190c2a) (w 0x1e24404402d82fa 0x149408840af8f9a 0xa1e24f85468223 0x37946ed81890de1)) (q (w 0x22bc29387ee8313 0x22e04581b685ff 0x13e053804f0145 0xce1f680330ae5) (w 0xab418686251429 0x6bc4e980e5055e 0xa32051c933123a 0x1dba053c0c104e6))) (q (q (w 0x15c2060c7e1092e 0x328c2ae827f0962 0x63c2d7835d0ede 0x2e64410837f06f2) (w 0x306060835d8896 0x350c280819d1545 0x177c4ee89330aee 0x26ec628858086bf)) (q (w 0x32f451843699266 0xd43b1436b9c7e 0xc344c8403581b6 0xadc07e848906be) (w 0x2e6402e80c086bf 0x2abc5fc405d8896 0xebc14a83891ace 0xc601881ce8183)))))) (q (q (q (q (q (w 0xe741558225036d 0x41a0e7c27f01ee 0xb8c4dc42258bbe 0xc442f5898a85c7) (w 0x9cc6cb8ade86eb 0x170c267864319c2 0x1dec4eb8cc108b6 0x1c04383870913ba)) (q (w 0x272c148837106e6 0xfc220855902fa 0x1a40bd8a1686ef 0x53c47b8a248703) (w 0x23ec19887171266 0x6ca198c5df0492 0x1c244df86bf0e32 0xe0434b83311bca))) (q (q (w 0x36dc1ab43318492 0x2cbc334895312fa 0x33da1abc6310ab2 0x6ac16143878a16) (w 0x28c2161c3010cbe 0x360068013002e 0x225a009c4f509da 0x73430640178a4a)) (q (w 0x21e20e6c5f70b9e 0x174430643018056 0x23c04543918862 0x23e0c686a88117) (w 0xad40d680ff0785 0xad4183808e831b 0x69e0d383b6811f 0x23fa183c4130a21)))) (q (q (q (w 0x2a241b34395850a 0xd9e26b896d123e 0x25615381fd0129 0x1eba0fec48b085d) (w 0xa9e6008307175e 0x1bc2183c1d5036d 0x13bc0064399972e 0x2c0088a308737)) (q (w 0xfc4006400b802a 0x5610e82688023 0x25e210ec2711345 0x1a8c511439f8052) (w 0x377c1cf43a18e42 0xe7e4df89eb0522 0x1e2c3e78c490695 0x95c07a434b8ee2))) (q (q (w 0x12646798cc917ea 0x2c22580470ffe 0xa5426384d9117a 0x342ae80b481eb) (w 0x33746798803016b 0x95e2258a0b0402 0x112c24d8c6b1992 0xa5407a8c688747)) (q (w 0x5f45ae8a3481eb 0xe1629683848753 0x304424c8a2d187d 0xdbc1d443ad8896) (w 0x1424c88e708d6 0xba406483ad11e2 0x305407a84c70896 0x1e7c6f28608875b))))) (q (q (q (q (w 0x92438c871d137e 0x1e7c2f08d048773 0x1fda1dcc71d0772 0x1e8446f8047070a) (w 0x194c496836f05d2 0x85400582490b1a 0x163447780f5098e 0x8561d6859b075a)) (q (w 0xd8c0c18a251b41 0x23a21c2c5df0492 0xba44968a0306fa 0xdf62638903117e) (w 0x131c1d1c58d0745 0x23dc6fa89a88777 0x26fc2098537021a 0x1c5c38c83b91266))) (q (q (w 0x133417483391406 0x22ec5ac824909ba 0xdf41dd88b7111a 0x163426f80f50192) (w 0x359a07ac215075a 0x26a2086c933133e 0xbc0d086a30696 0x5f40218c471b42)) (q (w 0x130c4a6402f965e 0x30dc476832d16ca 0xb6c597802f046a 0xbe0be80ad05ce) (w 0xeb2021c4d901e9 0x2062021c0430b36 0x2b60be84330c32 0x217a07ac4eb11a1)))) (q (q (q (w 0x1f1c2bb42158cfa 0xa142a642358f06 0x207c5588ad285b7 0x163400781ce85cf) (w 0xbfc49983fc801f 0x2ecc16d87170a02 0x19cc23a859b1176 0x127c1d182e910ce)) (q (w 0x25844588d5b057a 0x2d20e7c8710746 0x80466e880306f2 0x126c6358cc91416) (w 0x2d62c6844b125a 0x24cc280819305fd 0x376c21887010a9a 0x19f410a88b3001a))) (q (q (w 0x127c23a8591050e 0xbfc16787ee8327 0x2d64205830d13ba 0x9245d989590e2e) (w 0x163423a81931176 0x22ca0c9c49f05d6 0xaf407e824b141e 0x6fc45d840b0fde)) (q (w 0x258445880c90326 0x64e05a81cf05d6 0x23dc0c4831106d1 0x24cc4df83470942) (w 0x2acc38b871901ca 0x9245d985df0702 0xba446a859b11b2 0x138c14a858d11a6))))))))) (q (q (q (q (q (q (q (q (w 0x9941c841cf8196 0x73431e81e70bee 0x10c40638c2113f2 0x1634143800d0b9a) (w 0x73600588670ce6 0x19cc24f852705b5 0x1e3c66041e790ce 0x1ae411f877b172e)) (q (w 0x376c12a89990e0e 0xc4c2ca88e502fa 0x228c3fe84e305d2 0x19cc065858d11de) (w 0x131c19581e7039a 0x22b42ca89ce842b 0xb6c28089d10626 0x19cc26384750bbe))) (q (q (w 0x92e124849f10ce 0x5dc30989330e91 0x8744ba87170a3e 0x138c174853b1332) (w 0x1fdc1898a2109a2 0x9242c6824b113a 0x11d42d480cb042a 0x73c43884c703ce)) (q (w 0x131c0c9829509ca 0x139443841778086 0x1404293885c8327 0x22f20e7c0c905d2) (w 0x10c46d84e50a52 0x127446d421582ee 0x32125c1770086 0x19dc1f580a1002e)))) (q (q (q (w 0x139427588bc802f 0x92c00b8265920a 0x5dc02188db039e 0xee44784017898e) (w 0x22f4255865709c6 0x153c20884eb072a 0x236c0e780c9114e 0x2ecc45684c70086)) (q (w 0x5dc17480171202 0xb9c3ee81570c82 0xba4064804311b6 0x154c4d4424b82ee) (w 0x22f4271891b0566 0x12b428f8d650ac6 0x92c3ff83130f4e 0x236c0e788a711f2))) (q (q (w 0x37d438b89330086 0x24045d98719137e 0x5dc06482e9002e 0x153416b8cb48497) (w 0x1a14269886505c6 0x1e7c24e824b120a 0x2ecc38c871d137e 0x32417488a70656)) (q (w 0x131c02188db039e 0x5dc00b89010492 0xec01988e68497 0x23c41bd807317f2) (w 0x5d41cb89af0ae2 0x1c644ee89bf0522 0x55c3ee81710e2e 0x14c41c48623072a))))) (q (q (q (q (w 0x3f46b28493091e 0x324174852901c2 0x239a019c00b039e 0x26a44788ddf060a) (w 0xacc3098e27124e 0x158c45e84e3018a 0x147c49989bf1aca 0x1e9c38b8719095a)) (q (w 0xcc3ff8313196e 0x32417488a711f2 0x131c02188db039e 0x5dc00b89010496) (w 0x1a1410a81028077 0x73c195803b120a 0x5c263804311b6 0x10c46d849d02ee))) (q (q (w 0x136443c401782ee 0x64c458403b90fa 0x17cc01d40438482 0x2d201dc0170776) (w 0x9bc25b40e1898e 0xaec07e8bcd046a 0x1b044b882a68207 0x1c220bbc7cf0f9a)) (q (w 0x184c1468701032e 0x40c4008177160e 0x23a4068855902fa 0x16a42ef88bf1156) (w 0x134057410388ea 0x7b43db41778e26 0x10a0c9c5bf15a2 0x95a01dc03b01c2)))) (q (q (q (w 0x30442358cc90b5e 0x10e005844b0932 0x84c0bb40e1898e 0x1d944b886390b76) (w 0x34dc09386df1a0e 0x3052093c5df0a82 0x31a401d88db01c2 0x239a01dc03b11b6)) (q (w 0x172a070c2f71022 0x139445e41778bce 0x22240158264832f 0xa540e7c03b002e) (w 0xec1f981ce83db 0x124403682f4842b 0x2c6c217883d1462 0x5743c18bf90712))) (q (q (w 0x342a6855704aa 0x16542b0828510fe 0x1634440849f0192 0x79c4338951110e) (w 0x21e211ac53510e2 0x92e26380b509ca 0x5c0f68215046a 0x7b6263803b039e)) (q (w 0x15a0dfc1cd037d 0x7b410a81bf0496 0x5c263803b039e 0xee40188e6802f) (w 0x189c15283a7091d 0x3f41908bcf055e 0x49428085130ffe 0x32448080170bbe)))))) (q (q (q (q (q (w 0x6fe45e88db0572 0x73619e88f10086 0x5c23a82530075 0x23c445e88a711f2) (w 0x12d4649403b9202 0x7cc01181330102 0xb543668417083a 0x18ec4098681191e)) (q (w 0x73448282f70076 0x229c47c8017067a 0xee06488db1202 0x3ec160807307cd) (w 0x12642b88cdd091a 0x112c27789a509ee 0xec47881bf0016 0x94c4734073867a))) (q (q (w 0x5c23a88f1000a 0x241419e88a711f2 0x236c01d807309f6 0x105c4d4403b9202) (w 0xee096803a80e7 0x30244828501158d 0x11c3ff80fd17ee 0xe840b141bf9112)) (q (w 0x84c020801d0d46 0xce44c6810f0ea2 0x1ae41fa816b0666 0x1d1429e85430e32) (w 0x5c0df88bd0cf6 0x222417488a711f2 0xec46d801d8192 0x12340ee80fa8077)))) (q (q (q (w 0x13bc4d2857119ba 0x16b44828cf30086 0xec002849911ce 0x106005844b1202) (w 0x1d1401086b91319 0xef44bc402181a2 0x4942bd850f0f12 0x161447885df144a)) (q (w 0x110c6b3806311ce 0x118430c8615088a 0x23e44df896d08b6 0xbcc45e80d1114e) (w 0x1b34098406385c2 0x1aac05587510102 0x143c5d286b502d6 0x2e8429e854300ca))) (q (q (w 0x30644c6810f1802 0xbcc03186b90ece 0x22f406889090042 0x11d400b88f9114e) (w 0x1d9c031867a80cb 0x22f400b80651876 0x25b45358d6680c7 0x18c4804065937e)) (q (w 0x16dc016406391b6 0xec02080628263 0x11441c980088083 0x199c18b826d0013) (w 0x279416c8411082a 0xa4429f861304e2 0x24cc3b88df51ace 0x1adc36089bf122a))))) (q (q (q (q (w 0x12642fc80170d72 0x190400288e702fa 0x33742fd40638a26 0x126422580e50086) (w 0x9b41fb800882c7 0x279416c8667062e 0x14fc21c861304e2 0x1f746fa8d670522)) (q (w 0x26fc48a89330ee2 0x1ae435b86c100c6 0x5f424c85f9002e 0x144c320800511ce) (w 0x337469280fa8013 0x10c27785fb0ae2 0x41403587dd0872 0x2fdc3ff81630012))) (q (q (w 0x112c01d88890ce2 0x33cc24c80c911b6 0x2fea004c00b0082 0x2646d8009008e) (w 0x5f400481c51209 0xec46d800511ce 0x10e1908c5c8013 0x239c3ee80650411)) (q (w 0x8416c85930086 0x34445384750272 0x24143388889002e 0x22f401d88db15ce) (w 0xe62010c0410012 0xc5418b86c105e6 0x30ec53e87710cf6 0x5c01087ff0a26)))) (q (q (q (w 0xec46d88a711f2 0x72004c009117a 0x2646d80090656 0x2c021815506b1) (w 0x13ac57388bc803b 0x24444802b120a 0x24e4298800c8043 0x2c32f400d893a)) (q (w 0x10600588328077 0x1ea2021c00b0fa5 0x2c63940638016 0x58e0058b5082ab) (w 0xd4a0dfc00b0ae1 0x2c4fd41cd8016 0x7760058e18839f 0x27fa0f6c00b0649))) (q (q (w 0x2c57f42098016 0x74600581d08427 0x63a10ac00b140d 0x2c0ca418f8016) (w 0x92e0058652832b 0xbea0a3c00b028d 0x2c27842578016 0x506005814084cb)) (q (w 0xdaa136c00b135d 0x2c04a42878016 0x2e00582c2812b 0x156459780251b49) (w 0x18c4500428d946a 0x117c1b889a8854b 0x26fc4b68e271bbe 0x147c30986191266))))))) (q (q (q (q (q (q (w 0x31438b87190a32 0xc4c65b87a7043a 0x24e410f40c581a2 0x3143ff803301fa) (w 0x127445388f9002e 0xba400484eb117a 0xc2c47389010042 0xf6c1694033825a)) (q (w 0x4cc09b82cb004a 0x8f438c86cb0666 0x27c5378ac1049a 0x23e448080d50f8a) (w 0xcc096890505d2 0x2427588bd01a2 0x23c2012c0170042 0xf6c2c281890bc6))) (q (q (w 0xa44011845f0c2e 0x4dc4a4891b0566 0x277436389bf12da 0x23e45d987170e32) (w 0x34448082e9004a 0x8400484eb117a 0x22b44734023802e 0x8401289010046)) (q (w 0x202019c5930047 0x1a2c35580ab16de 0x7dc2e3878d0f26 0x2d54660837106e6) (w 0x229c2c488f1146a 0x4dc0be85f901a2 0x1dec35f86cb0266 0x376c38387090dce)))) (q (q (q (w 0x5c320803311ce 0x2427588bd01a2 0x8c01082e9004a 0x1ffc13785448047) (w 0x10342d98729061a 0x13ac45e80170c62 0xcac01281b90012 0x8c482802105d2)) (q (w 0x454089828c8013 0x4cc09b81f7022e 0x27743bd86cb1982 0x1c04383870906e2) (w 0x5f406b82910752 0xdbc3be8a348043 0x28344af83c68047 0x492012c2eb0626))) (q (q (w 0x23942ef80338a26 0x27e06888df0fea 0x6a2055c27d0399 0x1872062c0d10492) (w 0x2832055c3210156 0x83206ac2eb040a 0x180c1ea86170bc6 0x4dc48d8de51a0a)) (q (w 0x1b1c4df879f11ee 0x1c6438e89dd1266 0x177c1748bb30e2e 0x1ff206bc24901a2) (w 0x94c4594047808e 0xcc4004137916e 0x22fc06885df0c3a 0x4de44681368313))))) (q (q (q (q (w 0x128464189a50169 0xa5400441a98896 0x165409888de8373 0x188445a41318b1a) (w 0x1de405e80d10ad6 0xb242db87bb0d3e 0x165431888df02fa 0x16344408d2f11e6)) (q (w 0x34bc43f41cd8942 0x349407141f791d2 0x20f4202803106fe 0x26940df8cdd0982) (w 0x2f7c0d480b509de 0x2d622585350942 0xf841d284bb0981 0x2f3c194816681c7))) (q (q (w 0xebc13786130712 0xc41bf80e30182 0x2e640078a311992 0x290405a888b0576) (w 0x16540fb844b0a6a 0x12ec00840b58942 0xe2439684c11426 0x2d545fc8d2102e6)) (q (w 0x1dfc3ba86eb13ba 0x31ac671836f146a 0x5f405a80bd081e 0x11d4225859503ee) (w 0x4a2008ca410942 0x178c32a830d0246 0x1e0c3e385bb1816 0x21e4032802d0066)))) (q (q (q (w 0x15642ef84750b52 0x14045df83288067 0x34bc0c481030c4e 0x12840fb81cd0066) (w 0x22fc69788788067 0x442ca803301a2 0x4652081cd0942 0x38c5c6889900dd)) (q (w 0x28c4664803106fe 0x252c43f82bb001e 0x12845cc86310c82 0x11540df40318896) (w 0x63c3818ca304fe 0x103c6358ce306fe 0x15745cc8031017a 0x16a4250858d0b2a))) (q (q (w 0x29040e6853508ea 0x2ac3ed40338896 0x252c484809f05b2 0x4dc15d80d10cd6) (w 0x11d431885950e16 0x190452081cd0b1a 0x2202008c0110066 0xce2c688d307e6)) (q (w 0x10fc0388023075d 0x59438180fd02ba 0x2c6c049800d00b2 0x13d400980d1050a) (w 0x8d418080a104ca 0xcc5eb887d09d6 0x21c44a8859503ee 0x252a011c0110942)))))) (q (q (q (q (q (w 0x22d446f805981a2 0x163446984eb0b2a 0xd7405e840e80df 0xc625084eb0062) (w 0x24e62583070559 0x3244a583f311a1 0x16443f409f8c62 0x1654018809f10f2)) (q (w 0x11d42d48a4100de 0x5c00880230c62 0xb3a008c1b90012 0x177c4ee89331356) (w 0x177c04b80c48047 0x16645688de8063 0x6a4474406f8b1a 0xc445688b30fea))) (q (q (w 0x1bc1248c8501aa 0xc623a85a90b2a 0x240a023c147008d 0xba023c047038a) (w 0x1941ec876717b2 0x19044fe802d015a 0x5f4023823b1176 0x23bc451859511ca)) (q (w 0x16a42c680170062 0xcac23a80090372 0xc0c3f9402d8022 0x3d40d488d3112a) (w 0x22ca017c58d09d6 0x164320801701ae 0x3412018c0090b1a 0x1e0c3cd8a13090e)))) (q (q (q (w 0x42a023c5590bbe 0xc0c013806901e2 0x29c66a8a35070a 0x1cb402389bf122a) (w 0x6840d181d30d66 0x5f41b181831b42 0xbc02c85df0062 0x92423a85a90b1a)) (q (w 0x6e4008802d0b2a 0xc3401140278012 0x283415f87f50f6a 0xbac318802511be) (w 0x165401388710f66 0x6e4250858d002e 0x96008802d0012 0x79c07e82650925))) (q (q (w 0x82013c4a10a4e 0x23bc01387fd05d2 0x13ac45d88a30b1a 0x21c417582a48043) (w 0x1654472817d0042 0x236427588bb13fa 0x442d48017004a 0xb423a80090372)) (q (w 0x234c29487f68023 0x242cd8010802f 0xa8404581528013 0x4242fa8c0e8023) (w 0xae419786b70eea 0x32426e84cd076e 0x233428588f9114e 0xac46d85590012))))) (q (q (q (q (w 0x28f44834021920a 0xe2c0b380af0c22 0x236c01080258a16 0x2446689050056) (w 0x241438a800511ce 0x26fc08640218012 0x1ce439d86b90d6e 0x142c06484dd0612)) (q (w 0x940108027899a 0x1446d85df11ce 0x301c38a802b11e2 0x233447c88a7120a) (w 0x15ea010c8890012 0x1ed44ee8af5034a 0xb639c86dd128a 0x1a8c17181931351))) (q (q (w 0x65a017c9450f82 0xefa018c64100ee 0x78a023c38b0a36 0xbdc01789970422) (w 0x16dc2ef86310192 0xf5c1e88564805f 0x23e4453802e80b3 0x177c2db855900b2)) (q (w 0xe2c28d8166805f 0xa0c37e40658c62 0x32a44e687c7122a 0x1940178515095e) (w 0xc447385b70ab2 0xbe3188009119a 0x84017833d11e1 0xc4070402f9202)))) (q (q (q (w 0x864808021005e 0x162017c76109d1 0x142c017403187ba 0x12ca017c03f095a) (w 0xc437c82e90192 0x2db40eb8d5680b3 0x1c8437e878504e2 0x1f3c3e387c9071a)) (q (w 0x18dc2578ca902ce 0xc40c1802f00b2 0x4f2032c5df0ab2 0x1be0b380af0c22) (w 0x722045c38b0a36 0x1bac48a88290336 0x36843e787c70346 0x9240be86371952))) (q (q (w 0x22c017806500b2 0x239c2ac81830062 0x1c5447885df000a 0x229c482803f180e) (w 0xbe00488cd11f2 0x156465480310059 0x23e445388f10bbe 0x16dc3188009119a)) (q (w 0xcf460687b51266 0x1ed4390893305fa 0x239c3d98c0d0f82 0xb6175864100ee) (w 0xe7c0c087551b79 0x69c13981e111f6 0x894159828b0522 0x1be422080d105d6)))))))) (q (q (q (q (q (w 0x14040254059876e 0xb743ee87550eb2 0x110406888f910d2 0x29d446d8009119a) (w 0x263c151404b917a 0x338413881a70486 0x16dc2df816911f6 0x37b437c80590096)) (q (w 0x34422084e1099e 0x23e4453802d117a 0x19043428631098e 0xbac3ad87ff0656) (w 0x840178009119a 0xa46e3402d9202 0x24444f5829108f2 0x1dc45e80d10882))) (q (q (w 0x247c3ab8b4911ce 0x41c4be87c70f92 0xb41d885e50a36 0xbc32082eb0c62) (w 0x240447c88a70042 0xa2a010c009119a 0x2cc38083871962 0xc6415c8217065e)) (q (w 0x184c3088639152e 0x142c4538b071376 0x2414444802b11b6 0xa42016c009119a) (w 0x11246588691030a 0x1f243518757070e 0x36da017c50b0f9e 0x2a5c18c870113ba)))) (q (q (q (w 0x184c30886391192 0xbc58389bb005a 0xac46d850b114e 0x2446689051112) (w 0xcbc522402d8ab2 0xac46d850b0572 0x3682025c9051112 0x2a5c18c8239042e)) (q (w 0x2c1c4dd82510c22 0x97202cc50b0bbe 0x29c660899b0336 0x1a8c48a897116aa) (w 0x1f3c3e387cd0dd6 0xb4025817d00b2 0x1bb41db870f0f1a 0x23e445387390dee))) (q (q (w 0x239c0128559007e 0xac46d8715000a 0x2446689051112 0x105c3d18260805b) (w 0x24042ef82448097 0xb401588db0a16 0x142c00288e70096 0x84444802b11b6)) (q (w 0x301c47885df0e2a 0x240400488cd120a 0x2bd46588974805b 0x5c44ca87170c26) (w 0x27202cc5df049a 0x1ffc27984a3086e 0x1404285851d11b6 0x337c658889a80cb))))) (q (q (q (q (w 0x1d5c3cf842119ee 0x1f243e5802f0d46 0x1944dd89870f9e 0x1d0c47d80590fba) (w 0x1ce437786f9076e 0x239c0c188f9114e 0x23342ef8715000a 0x239c04582e90012)) (q (w 0x244668715000a 0x93420d811c805f 0x16e403287dd00b3 0x272032c00511ce) (w 0x5141a8408b95ca 0x1f7421b808b0ffe 0x236c27984a300b2 0x16e41e680650096))) (q (q (w 0xbc174800511ce 0x301c47885df0e2a 0x24140108009119a 0x385a017c02d1202) (w 0xba430f8d570622 0x2db437e838d04e2 0x239c2ac818302ce 0x1f243908785000a)) (q (w 0x111c65487cf0f8e 0xbc1d986370a2a 0x1c5447885df005a 0x23e4482803f180e) (w 0xb600488cd1202 0xbe45e80d11261 0x1dc47388110679 0xd02025c2f70c82)))) (q (q (w 0x3442208a830b6e 0x24466804b117a 0xb431889010042 0x292445e404b91e2) (w 0x20ec01482d080b3 0x15644ea893f1982 0x115c03b88e70b6e 0xbc318864111f2)) (w 0x25fc3bc8d930a36 0x23343da87bb1266 0x12c31886930012 0xa64808021005a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,16644874453),(4,1761333),(5,106115556081704),(6,123709488201878),(7,1121514517064474665),(8,4665503911648129385541190712172585),(9,139103322218702),(10,33551602492314600683700254),(11,8486470664931112648734),(12,594281042293027091713698594929),(13,139104932773974),(14,633901773564472824407692288136),(16,136355548733493),(17,1022603762376939020085780947047),(18,4169428086951825301583),(19,18279035127553788147751009537541709865),(20,136355548708917),(21,16980385985),(22,136355548987445),(24,4169459612149284053069),(25,1121514511561130048),(26,1121514519010517044),(29,106115557081140),(31,8322211925),(32,1153054008711315508),(33,139100905914420),(35,4501514517373711433807),(36,1026874047126208553),(37,136355548807221),(38,32039153918680209994088487),(39,7674638256168252833927),(41,711636915207962654),(43,138555177050236),(44,12544902979384490213429),(45,109414159106183),(46,8265114240753186111540),(47,127004264505479),(49,1139534415078260870),(51,16711688304),(55,4169428086951623974982),(57,18777495616067495222860172621615841324),(58,136348636086288),(59,138555109974229),(60,16644972644),(61,68916926151806324590157960),(62,126035128835760960305438737),(63,3468280653922062213140),(69,614086269680442223555658375313),(70,62870636662084321626095751),(71,139099831173160),(73,69520355899813827470999593),(74,57733181584610906826932264),(80,9445872500154771898583),(81,15238051037559390920744),(84,4169428084752130424852),(92,1783485376896278532),(95,15534000700569934118953),(97,1824004582758588422),(99,1139543211977056444),(102,270245117452124165),(103,841831266642862133021472489478),(105,15237519568273341603919),(108,117107988783156),(109,117107988668468),(110,4612194984564613455913),(125,136353871487108),(128,154487893975119),(136,1117016417613045964),(141,76169411036720840718901395),(143,633901773380059439514267467926),(146,4058720597063177510932),(147,279806489213199925879486677032),(149,122407908677576755488890946),(150,1974312),(151,9335137992517187502295),(152,5050629510475005234913799804624916),(154,14094969864054763257903),(160,8707854114570127335564),(164,4169419072055183679529),(165,436900846740611092),(166,270245117116448776),(167,1860048775423705126),(168,47834460594207),(170,132504104681649),(177,1139543209829400736),(181,841883855432555732500457570324),(182,9445872497402972512308),(183,9445872508401713111253),(187,2535581008456939921866618655162412),(195,10773132750418941878276),(197,10773348927599370608644),(198,118206560108584),(200,90718635196456),(202,125907034955828),(204,1026915284114505769),(207,8117540287062052216884),(213,11745419304),(214,11208286248),(215,15503515688),(217,6491064351629503831385582300446726),(219,1035923583015108649),(221,4612194981816908365865),(223,119861197504711),(224,37783101282029215551029279),(229,107599010140683813456879657),(231,9335183005970116821044),(232,9445872497402972569652),(236,9335137974922450968628),(237,2535563671855633374902139767603244),(238,12953575596),(239,9445872508950931791924),(241,4612194981816908087344),(242,487303127007551872439725161050508020252712),(245,309519165886922851918522531905),(246,12819202207),(248,8276203673190637121831117018202178),(250,563012082606809129),(251,9187505488177975296064),(252,139101174472756),(254,67405584405342048977297541),(255,75264487672040830572462132),(256,81923415244853),(259,614071458125209349542170599505),(260,1085491218207735860),(261,125359158239381),(265,9445872482560236576913),(266,9445872508950931685428),(272,1139543211641413684),(275,136903559774294),(276,131403989008559),(278,594281042108519126278685900950),(279,15975335260535250034708),(281,175933739737153),(288,138552692973661),(290,495449291633688667),(293,1121518367771648213),(296,210014103380027),(298,1032519373351505834276999733268),(299,8892344059559383654452),(303,3726665689086615167007),(307,9445818439365110792232),(308,32038895686787773401235486),(309,1117024664420122665),(310,118210855846020),(314,1040429382202810518),(315,1466420),(316,12550823988),(317,136903559790678),(320,10000326709),(322,15101280465),(323,65289927318509558187573380),(324,87421308928086),(329,103916265185332),(330,2039848),(331,846777896962129972),(332,846777896961998900),(333,828760198978109492),(334,846774597487591476),(335,846777896022474804),(344,22817726549),(346,12415565864),(347,16711622708),(348,12953526312),(350,16711622696),(354,5679337159514837245444047673565202),(356,1711436585461653596),(358,277331515718263861816842534956),(360,32039855012066195602448388),(369,1387177408666705940),(382,14094753692918695297071),(384,1139534415010627648),(385,34155954888292308963631135),(389,1876008),(397,138552828133500),(398,1117024664284880937),(399,1040437629144154287),(401,16175128616),(407,15237839329344845758551),(408,153825244208459952529327438605452329500678),(413,106115691323444),(414,1892392),(417,1032507282617142320124358205481),(421,237501424607311),(422,549499634189058140),(427,520010942143569022035702651878717310582828),(429,1657386792527454249),(431,5050854846391866597706766873952304),(434,136901949448244),(435,15385147560759206051860),(438,9335174029560744943764),(442,1720443784045010991),(443,17614360282429496646496306924706144276),(448,2213848006016427524101),(449,8707894651364148551732),(455,262470492332633250670230126598),(461,1139532216055480524),(462,118209849376915),(468,31133566403657354145243156),(469,47832312872979),(474,17614360255194815450199064448174727207),(475,15053020595190753755202),(481,101166211055668),(484,1333127614860410897),(497,123709353992340),(500,4169401061502011736081),(501,9335137992517187469517),(505,136904298913985),(509,2251609936497299083896645445173292),(518,563000535318773820),(527,51177428023221085793878941840464576518),(529,277330608654923736974124138512),(534,846777896961876020),(535,972890232742617221),(550,972891332120027271),(564,15053034108739421585474),(567,15237519568273341603878),(568,169333179719716),(571,62129588387888),(574,8301967182756440096913),(575,3579091739247999762454),(580,136901949571124),(604,126035018123768025208995866),(606,7674638256168252850309),(609,15385071001762416369684),(612,15090697708023262289940),(629,15101255893),(636,3763487110841554223108),(639,563017030879158366),(657,111234309995293603084910637),(660,123709488275615),(676,990910679572701236),(685,136901815214132),(686,15436906723),(694,563003285909987388),(702,16711950529),(704,1860048775423770686),(724,876630),(725,68725987008565),(740,68725651283999),(746,6896281738756436541406337187848270),(747,563003285909807135),(748,4612194981816639873109),(753,13208377720165357707305),(756,176478126530639),(758,563009331411771440),(759,77380144848943670346776751),(760,8523413689382341042342),(761,139104932782273),(766,1441321209911746605),(788,14906410425567597305902),(794,10921215642202641129513),(806,37783433323428591448727593),(808,210021686665247),(818,18791702536),(824,141304224686144),(831,34155954888307702462160927),(832,562996686692188172),(838,6267574085787558647063809985314860),(839,1787965338030366724),(840,1787965337157812228),(842,1751958533056086060),(843,1823994134176776196),(845,959351393092788276),(849,3547445),(852,103366442385460),(853,3350797),(854,3481873),(856,1787960941393371154),(861,3449113),(863,3514649),(864,3547417),(866,3350811),(869,3514653),(870,3547421),(871,3383583),(872,3547423),(874,3252517),(876,136901815468084),(879,4169459609949992255536),(882,3449129),(883,3481897),(885,3547433),(888,1783483730447679532),(889,1819512527466643500),(890,1842030525603495980),(892,14942340130748496445506),(894,1878068121400131634),(898,495443792129032223),(902,138555176984700),(905,1860048775423967270),(906,139104865665236),(912,3547457),(913,3252551),(919,3318097),(922,828749752678121524),(923,1441220604597706769),(924,14610298737421724516418),(925,14647975850254233051154),(926,1117016417478811854),(927,4612235513111626752041),(928,72539681652918763341316112),(933,671105069659865153),(935,131956026753228),(937,1139536064413335652),(941,562997786539687967),(945,136900204724276),(948,563003286044246078),(950,37783101313563211451580452),(955,68725987008577),(956,3449189),(957,3481957),(963,3481959),(968,169333179719730),(970,8892344074404737065119),(971,175930249584699),(974,828760199582089268),(975,3481969),(978,175934544551967),(981,1121520016703504543),(985,4612194980714980483113),(988,309519165370242858526209024020),(1012,9445854480806714507316),(1014,229256563753019),(1021,4612194981816908169281),(1029,864792293592432692),(1030,16644972646),(1034,633901773896658350518551879890),(1035,5839167553),(1039,153934379515921),(1041,436899747228794902),(1042,16107708528),(1043,12953526324),(1050,9150431838455087546420),(1051,307042076661112988414421516332),(1055,196271214600228),(1058,59152694578462176571797440854736879652),(1065,101166815035444),(1069,104465953792135),(1072,68725315641375),(1080,138555176222816),(1081,495449291633688638),(1083,119995037618713352267636777),(1095,136904298897601),(1097,1026937271662444597),(1103,15385147569556372815908),(1106,279807395833728110513388732462),(1110,508962287592579113),(1131,2150098845719447346883892655210500),(1136,1117010918040305694),(1137,13134536697925339521029),(1142,37480832969660160073408558),(1149,1819512527936544812),(1158,106115623993396),(1159,210015110283326),(1161,210013029818430),(1162,3416421),(1163,196820165517379),(1164,463922444504473607),(1166,3383639),(1167,3416445),(1168,4612235510914550038588),(1169,139101174136884),(1170,4612235513113774637133),(1172,1819512527936528430),(1175,188022998622275),(1177,3383679),(1180,123709488226454),(1181,153937332322312),(1182,972894631594336308),(1183,13134644792563942072388),(1184,563017030879060050),(1185,139101174267956),(1191,238047019040785),(1192,1157562001754161216),(1193,1612349146651205702),(1195,119309897203776),(1196,4612194981814492184624),(1197,9445602263833278537780),(1198,1116981224716894238),(1200,14227914836),(1202,549490835948290108),(1204,226505905651792),(1205,563017030878896190),(1206,3416405),(1207,53332153114644),(1208,3514721),(1209,9187455935386055524416),(1211,53332421566486),(1212,32040223973969267557703684),(1219,4169428086951623770150),(1226,549499632041312304),(1232,309519165997544756919495245870),(1235,68917036422390967108542505),(1236,262470492037476332793191841836),(1238,959370087072161844),(1240,262472608211112520201905078313),(1241,262474421489161483201370275844),(1243,1139543211977121997),(1245,1720437186975481918),(1246,106115489890356),(1247,3416373),(1250,9445602263833278406708),(1252,4612194981816908103740),(1254,4612194981816908365884),(1256,495447640419844144),(1257,124830114099726113311481878),(1259,3514709),(1261,7121289985949594542132),(1262,3383655),(1264,210013231210558),(1270,4612194985664729186352),(1271,4612194981816908103728),(1272,9445872508950931677236),(1273,140754200231988),(1274,10478313637150787272716),(1280,37783433282875301464145940),(1281,34155880939183128199897108),(1282,208915598680117),(1286,208915598639164),(1289,108210888641608759284252750),(1292,292768063391170577),(1294,1139528367697281054),(1296,175926222913567),(1298,2150190453584585897409895756611588),(1301,4612235510914415722556),(1303,6308945939),(1304,9798992004),(1305,193520556744784),(1307,7748189984737403504464144032432159),(1312,16107044928),(1313,5192923331156999191128809966010528),(1315,2535581006945672002919285360599106),(1318,3579091739246523301948),(1319,563009333559541845),(1320,262472608211071987804788867116),(1321,4612235516959917588540),(1323,1135043452049481781),(1324,14020088513050473668653),(1326,226507784724574),(1327,115154353777909426801123369),(1329,1585329197751713809),(1334,193522435891280),(1336,153934379532305),(1341,7748358370276404903083675552161841),(1342,53332622876734),(1347,5839167519),(1351,250466599549441634000837836016213566169129),(1360,4612235519711112765522),(1368,2629913),(1369,292766964349321236),(1374,137454121820307),(1375,1711498158918041660),(1377,136903425654868),(1387,138551351550127),(1388,14093821435702678134815),(1389,1711436585126060123),(1390,1139547609218162872),(1393,175930249584688),(1394,1117016417612955807),(1404,64080189711547997661339780),(1411,1720442135448969310),(1419,1013430327178879174),(1421,118761685827731),(1422,3468379732013882720276),(1423,15385147566807594008612),(1424,68725181661244),(1425,193520556703775),(1427,423386197755600918),(1431,33551491928950896100589612),(1433,4612194981816907989030),(1434,116011228922022),(1435,1612350795918622790),(1436,1657386792527913008),(1453,139104932765889),(1456,1040432680938946695),(1458,14942340134597927993410),(1462,1612349146651205670),(1463,1261030437128667153),(1465,101167016493119),(1471,14228299911),(1472,1126026365982359730),(1479,1135033556780195901),(1480,562997786539589663),(1482,1720443782971244575),(1484,118761685926023),(1485,9445746394416597434527),(1488,23623114843),(1490,123314603042287727034376258),(1491,123323420617485105863835714),(1496,15938495839774628634672),(1497,1441214007528095785),(1498,202317723689008),(1508,563003285909766175),(1509,53332421550142),(1515,140754200232129),(1522,68725986828350),(1525,47833453682696),(1534,13208985767694482415717),(1536,1585329197751640141),(1539,139103723774005),(1542,1711436585461653564),(1543,1842020080779714564),(1547,208915598639163),(1548,153937332477957),(1550,1035950524204638342),(1554,1603340847884836932),(1557,193521630584909),(1558,175926222905385),(1562,1720568579890094159),(1563,14905446628855839596585),(1564,108312969494662),(1566,1333121018260430853),(1569,1265537886321950728),(1571,216195324518236168),(1574,968378385436033183),(1575,972895730300797023),(1582,77380144655278989489987729),(1583,51681409089595),(1584,2398355979150169522184),(1585,1040435979876712583),(1586,136353871487006),(1590,3579091739246523285552),(1592,1585335794821480533),(1595,436900846270316552),(1596,495449289687171103),(1598,122060287959175),(1600,209461327659056),(1610,4169459609949858037808),(1613,37782510954696409709248534),(1614,9445818456959444811989),(1620,1720437186975457367),(1629,86441664509200697687007254),(1631,13577312605488510672941),(1632,1603340847884836900),(1635,1134986277444886544),(1641,68725181521982),(1645,1040435979473903751),(1661,1333127614860394513),(1665,13245325257006199382081),(1667,495449291633590334),(1674,9335065929974743187652),(1678,1927609368179474524),(1683,563010433071169621),(1685,68725181661206),(1687,139104932790465),(1694,14020088513049064382509),(1696,139104932864184),(1702,13577366650333441073200),(1703,262472003526792244406432153644),(1706,193520556818509),(1709,1139547610023649464),(1714,122060287959187),(1723,8117540287063663362181),(1726,1720443784716410942),(1737,1720443784716410974),(1738,68725181521973),(1755,1612345298024652847),(1766,1720513053948960862),(1772,1711473419906539573),(1773,11363649248705133223956),(1777,14610298719827592028177),(1788,855785095411523719),(1793,126035128804232467466305562),(1810,1008893737839919200),(1816,136350113390724),(1818,1878091761571389541),(1827,2535563671855448907461402672087084),(1828,1585329197751697425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb24473807700b1 0x32a43e3896d123e 0x23340258029088e 0xb432080210012) (w 0xba459340219202 0x34c20989688053 0x23346038a56805b 0x4b4010402f8012)) (q (w 0xb8447684c28097 0x53435c8419046e 0x1ac40f8c77188e 0x53202cc0c902fa) (w 0x317400e82d900c2 0x142c02c401d8872 0x17e4482801d0fba 0x2446683210042))) (q (q (w 0x27d200ec0c902fa 0x1ac660873b0172 0x3343bd86bf0d96 0xbdc3838709029a) (w 0x5f41d580c908e2 0x2414338801c80b3 0x2446688a700b2 0x12c47888890042)) (q (w 0xbc010859311ce 0x128c5cd873c803b 0x1e2017c6830f2a 0x23e445382f706ee) (w 0x34401589050042 0x1a0c1338009119a 0x8401788bd0642 0x7446d895d101a)))) (q (q (q (w 0x7644480210272 0x164c473850d04bd 0x233400e87ff0042 0x1ffa017c04b0012) (w 0x24466801d10c2 0xbc46d802b120a 0x17f40ed401d9112 0x145428d8a0d05fa)) (q (w 0x1adc499891f05d6 0x32417186bf0e3e 0x1bd2017c6b9137e 0x1e5c19c846903de) (w 0x1c7c506864706ea 0x1adc35f891f1266 0x235a025c6310d72 0x19dc64e4059861e))) (q (q (w 0xb42032c71509e6 0xea450083d709ca 0x239c478806902fa 0x43c2c98589025a) (w 0x1944828631005e 0x142c28a851b11b6 0x2446688f9114e 0x7417485010042)) (q (w 0x6cc096402f8192 0x1c244df86bf0e32 0xc442c988e7083e 0x8447c88a700fe) (w 0x32458e80e901de 0x233400e82e9005e 0x45c701401d8012 0x13cc38a40218a2e))))) (q (q (q (q (w 0x24140158888805f 0x2040f9828e80ef 0x1aac08c800304e6 0x39246158ba50d8a) (w 0x144c26f82f714da 0x364c6be82cb096a 0x24cc4b889f50266 0x1ed43df86a30d9a)) (q (w 0x22444658a050f82 0xbdc2c688c5118e 0x2400d88cf09be 0x332001c0c9003a) (w 0x6f4148407982f6 0x1b04351846f021e 0x303c5d387710eca 0x1fe0648b1d00f2))) (q (q (w 0x1f5407682131439 0x19d428583e90152 0x129c4ab88b50576 0x184c11740818b1a) (w 0x9c29e834d0ee2 0x142c01685df0192 0x1e7c41b835a804f 0x1f2c20b84cd14a2)) (q (w 0x177c4dd8d0710e6 0x1d942648ba6812f 0x684237809d8d6e 0xbcc013809704d2) (w 0x1fc01680ed05c2 0x2204441850b0152 0x34ba03fc0c910ea 0x16540fb40818102)))) (q (q (q (w 0x23cc47e870d004e 0xa5403f80811156 0xfc2c680091482 0x72013c0c9003a) (w 0x1a440f8407f852a 0x30ac07780e9181e 0x1e7c4b88bb5125e 0x1c5c38e871f123a)) (q (w 0x3241248bb31566 0x162040c2e900f2 0x28bc5268c6d01de 0x23d428589b10052) (w 0x1fc03c80811146 0x16ac001802705d2 0x2d6c45840038006 0x269a013c03f10e2))) (q (q (w 0x21f401382950b2a 0x3a40778330804f 0x225414a82491566 0xba42c688d311aa) (w 0x2446080c9004e 0xe00188d9003a 0x2c1a013c51b1341 0x7dc44082550f8e)) (q (w 0x2dc40a862f0056 0xa0460e8d770402 0x5bc142854d0a02 0xdb405e8595052a) (w 0x1634520830109e6 0x2400d80010952 0x7429a88710ce6 0x373455e40298006)))))) (q (q (q (q (q (w 0x1c5c46f82011266 0x30745d98a031aee 0xa04142854d0a02 0x13cc1b6816f017a) (w 0x19cc2ca855d0012 0x7425482950b1a 0x22b43a940598006 0x242ca829500b2)) (q (w 0xc00e853510e2 0x80202cc02905d2 0x345460e844f1aee 0xa141b7854d0502) (w 0xa54472816f0752 0x13cc1b680bd0b2a 0xba402c88ef1176 0x6c00086730052))) (q (q (w 0x14d42c6800910e2 0x6001801d0952 0xa60be883f0395 0x1634440859510fe) (w 0x16603f801d111e 0x163445a84e50261 0x165444940798192 0x1fc02c80790052)) (q (w 0x4001801d1482 0x1666ca88ba8053 0x1ecc00e8009044d 0x16342ca88de80f3) (w 0x26cc59b40818f66 0x1e446ec861704e6 0x139c4ee89bf123e 0x1ee438b871909a6)))) (q (q (q (w 0xbdc0648ae30702 0x1e404082490656 0x1fc0008029003a 0x1c643cb8b2e80f3) (w 0xd0c34684d309ce 0x5f46ed873f1402 0x12a4318859511ca 0x228c2c688ef05ee)) (q (w 0x232c02c80c911ea 0x4014807f00f2 0x6001801d0012 0x2ce2001c01b119d) (w 0x1e7c6c98ca9004e 0x263da87bd1266 0x600e859b0001 0x76467802b10f5))) (q (q (w 0x124a013c4f70735 0x7b4626402981fa 0x231400b88b480b3 0x1e607e800c802f) (w 0x8203fc02d151d 0xb32010c44709a6 0x13ac02e408187a6 0x1ffa02ec0010932)) (q (w 0x4413825717d6 0x27e14487f0812f 0x1222002c5950009 0x25641868313013e) (w 0x27e000858d118a 0x2dca053c2491721 0x1bec12740a9833a 0x150c28280808157))))) (q (q (q (q (w 0x2063228c350a7a 0x108c4eb83d31a39 0xa056c81f02d6 0x1c451840af807e) (w 0x414b406d80da 0x2d6000829a8167 0x209a05bc0010531 0x414e40b98002)) (q (w 0x316000829e8183 0xa4a064c00101b1 0x406d40cd8002 0x34e000818681a3) (w 0x9e206ac00104ed 0x40c540d78002 0x36e00081f881b3 0x1b62070c0010d51))) (q (q (w 0x424440e38002 0x3be000873481d3 0x156a078c0010ec5 0x401d40f58002) (w 0x10600080408077 0x10a081c0010f39 0x441a40438002 0x4260008852820f)) (q (w 0x1ac2085c00111c1 0x4486410d8002 0x4660008922821f 0x256a08ec0011285) (w 0x44de41238002 0x4c600089c48253 0x276a09bc0011279 0x4024413d8002)))) (q (q (q (w 0x51600083648093 0xcea0a3c0010859 0x434d414d8002 0x59600089f082a7) (w 0x8220b3c001039d 0x40e841698002 0x5b6000816c82d7 0x8520b7c00103bd)) (q (w 0x44f941718002 0x5ee000854882e7 0x6520bec0011359 0x440541818002) (w 0x61600083828307 0x1fa20c3c0010785 0x40ec41898002 0x63e00082208317))) (q (q (w 0x67a0c9c001056d 0x412b41958002 0x66e00081fe832f 0x642029c00100a5) (w 0x415a41918002 0x23e000808e833f 0x6320d0c00106bd 0x4005418d8002)) (q (w 0x600080348017 0x241201ac2bd1ab5 0x45c25c41a590e2 0x18dc28c84d10886) (w 0x21e41f988bc834f 0x22041f988f08353 0xc6c05787148367 0x6f613d88cc8373))))))) (q (q (q (q (q (q (w 0x23342208d2b0371 0x7261248a20838b 0x24643e780c3129d 0x16f44d08d4f1952) (w 0x296447d8e470c8a 0x2564188830f0012 0x110431880470492 0x72e12489588187)) (q (w 0x16f46a7842113d9 0x23ec723872f0c8a 0xc44187800914b2 0x2602380c30396) (w 0x11e00285951179 0xc34155831318c9 0x72e00288bc8187 0x420e6c5d911b5))) (q (q (w 0x310c40f401182ae 0x164c48041cf80d6 0x188c0c2826c83a3 0x123c2498d650ba6) (w 0x149c07e849d00f2 0x28cc29b85d4830b 0x1844287896d12e2 0x27445e587190e3e)) (q (w 0x16a42af8337132a 0x177c124804708ea 0x236c185858511e2 0x1144bc80ce83a7) (w 0x71c60c8c010a6e 0x2ec41a5857f0a0a 0x25b437286bb12e2 0x1c7c39089dd0e26)))) (q (q (q (w 0x157c38b87190e36 0x492022c5df0616 0x13644948c950256 0x11c23a85a90196) (w 0xc2c12488db114e 0xc442c288f10bbe 0x1145d981d103a6 0x74c1868c4d033a)) (q (w 0x11c23a85a901aa 0x92446d8c790ffe 0x161447885df0616 0xf4c1c7404583a2) (w 0x1e7c0d18b390c0e 0x18dc28f814f0b02 0x26544e887170e3a 0x177c12483131442))) (q (q (w 0x33c0c287fe819f 0x229c4788905008a 0x74423a85a90b0a 0x236c5f280458616) (w 0x141406580ac824b 0x2484515850f0096 0x229c23a85a9065a 0x135c092830b0c62)) (q (w 0x16144788047008a 0x25c4040404b91b6 0x1b84374891f1266 0x362040c6310dc6) (w 0x2040e181c7003e 0xc2c2af86f10daa 0xbbc6408d3c803f 0x674025801f0103))))) (q (q (q (q (w 0xc34188830f189a 0x135c2eb87ff024a 0x11d42d480d511b6 0x11431888a7008e) (w 0x11c6698044803f 0xc2c2c280108097 0x91c06581ce815b 0xaac0ce80ad0fba)) (q (w 0x1ffc07e8527189a 0x7c025830d0626 0x7e185804701aa 0x204287850500e5) (w 0x236c26b8d27192a 0x8a025c631114e 0x1f741e486e1093a 0x6740258527015a))) (q (q (w 0xc3c07e8c4d0556 0x25643ff830d0622 0x7c12485df019e 0x16a418580d50c62) (w 0x229c022804708ea 0x6da00fc58511e2 0x7a011c10916fe 0x116466801f8b2a)) (q (w 0x11e16c817501c5 0x12e05e82d9016d 0x8e156802301dd 0x7c46585910089) (w 0x135c0258920803f 0x18c406a850b12de 0x2b5c0db404b807e 0x72c40b801e80e7)))) (q (q (q (w 0x176401f401f8b2a 0x9242ef86310012 0x23e4453803f0882 0x161402281cb11e2) (w 0x262ca830b003e 0x36c48282411791 0x43c07f810705b2 0x1ffc46d81810172)) (q (w 0x240028889119a 0x4cc09d8d7c803f 0x1ed436689330e26 0x164c48086490f82) (w 0x41c16c80cb09ca 0x241407f819d0c62 0x2e4015810f0552 0x23c446687ff0302))) (q (q (w 0x3540e5801f1112 0x71200fc0090b0a 0x11d445e87ff01da 0x233200fc005003e) (w 0x4e400488890216 0x244444045803e 0x65c02588da8013 0x2405c8045003e)) (q (w 0x18d2025c005117a 0xcbc0948d4f14f6 0xbe42de86eb1266 0x1d443a382d905ca) (w 0x5641588b211282 0x18c40258901039a 0x2405c801f0616 0x23e42c288f1114e)))))) (q (q (q (q (q (w 0x22f422084750372 0x162ca8045000a 0x260be81471461 0x7e06480d11461) (w 0x11606881910169 0x3ec51880c90305 0x1240cf818d008a 0x12e00280d5117a)) (q (w 0x6ac0d680430011 0x35404781ed055e 0x12c4664081833e 0x32407b81828097) (w 0x67c0c680451462 0x17446040ad81aa 0x30a025c04b1162 0x264055405d81aa))) (q (q (w 0xf5419a837516ca 0x1a0451587190f8e 0x291c31882f106ce 0x7a404788f1120a) (w 0xaac0c381ed035e 0x29f428987ff01fa 0x67c06584d900ba 0x229c47388db0092)) (q (w 0x12c06a85a91112 0x312025c8cd000a 0x2c00440998322 0x2ae15c80d5031a) (w 0x26651880d10131 0x464047814715f1 0x30e06d82b901aa 0x23c204cc17d0131)))) (q (q (q (w 0xb9448083570646 0x16dc0d389dd1266 0x1d9c3b28bc90b86 0x249463884d7149e) (w 0x42c0558513117a 0x239c31888f9114e 0x12400288db120a 0x1402588cd11b6)) (q (w 0x233405580c2818b 0x236c024804b018a 0x30e14a804b800a 0xa1a062c5b709fd) (w 0x624d80d50002 0x30a064c1fb0331 0x36600280498092 0x12c06c859b11b1))) (q (q (w 0x1fcc25081a0820f 0x41c0618249019e 0x36446988d5112a 0x1db2092c04b0b1a) (w 0x1394458412b861a 0x297c16484c70496 0x21c40dd85b70a02 0x177c092887d0be6)) (q (w 0x41c06c88d111a6 0x14061804b0b1a 0x12c02488c08097 0xc9c1574049800a) (w 0x37e2025c19f0356 0x262061c19f035a 0x67c0d581ad0086 0xa54096890081b3))))) (q (q (q (q (w 0x4963bb8048820f 0x31b2099cd550589 0x142c11f82ed1362 0xc4418786f08277) (w 0x25c44f0813282b3 0x1c7c2f489330d76 0x1bc461687170e36 0x4ec2858a2f18be)) (q (w 0x21dc09d81590267 0x56647c88a70a16 0x5f608388890092 0x6620c0c1251111) (w 0x19640ca41838206 0x3c408180b70332 0x140b9819301aa 0x27846aa874081e3))) (q (q (w 0x1a4499877118ee 0x1a4435b86c10202 0xc340998a190e76 0x3c405e80d10336) (w 0x23bc4818919145e 0x129c2cd88a311ea 0x1242c6850b08ea 0x221a034c17d020e)) (q (w 0x5f403481018b36 0x1a60be8101024a 0x1ddc23a80af1585 0x404024817d00d2) (w 0x119c226406982fa 0x240af80270416 0x62c0c781190262 0x241406d867902c6)))) (q (q (q (w 0x1a441280d50172 0xbe41fd4027800a 0x1da41a6847f058e 0x137c4bb8c9b124a) (w 0x52080c6310a16 0x1da407682c705f2 0x137c080856d069a 0x18c445388f911ce)) (q (w 0x1a4195850b004e 0x52a00ac0050092 0x142c00a88bd0196 0x5603480670092) (w 0x18a2013c00511cd 0x1be4263816b041e 0x1c5c3b28ba10a7a 0x49c1978025082e))) (q (q (w 0x96047819f0a16 0x88c11580750149 0x1f74263841102d6 0x298c29e854102c2) (w 0x28c154876503da 0x229c47c802511e2 0x67c48280d9011e 0x542fc86890a16)) (q (w 0x124444802701aa 0x22f4024888902b2 0x960c08049007e 0x19e343870d02e5) (w 0x66a034c2950049 0x3c44e880d1061a 0x142fc887f0492 0x294412289a880eb)))))))) (q (q (q (q (q (q (q (w 0xc44187850b0276 0x11dc36f89d1082e 0x272051c50b0492 0x64c078832f017a) (w 0x1bc1b080a31106 0x11d42ef802d00ea 0x2ac439d402d8a16 0x66c1868133066e)) (q (w 0x9240788a2f01a2 0xb444088eb113a 0x17e42c6850b08ea 0x1240338069094e) (w 0xb601280150bf2 0x190434384a702e5 0x9400a85f9005a 0x1a40c9807e805b))) (q (q (w 0x21e445b888d12c2 0x1242858475015e 0xb60168025002a 0x49443f81bb1101) (w 0x942c6802d00d2 0x1400a80490a16 0x23c0ee82a8804b 0xae448280d501b2)) (q (w 0xc72016c295004a 0x1a600280678bf2 0x2c8c0b68345040d 0x208c3ff8765098e) (w 0x394028805513a6 0x2d840da830d0642 0x2e406a850b18c6 0x1a44784051823a)))) (q (q (q (w 0x6640ea81fb00a2 0x36c08e81470012 0x12406a80b9120a 0x140168025002a) (w 0x38c101804e805b 0x53419f81dd068a 0x35dc0bd8a31028a 0x14f46638411098e)) (q (w 0xe243b28a630a82 0x23cc037832f17ae 0x163428588e90e1a 0xaec56e80050576) (w 0x9400a8049005a 0x142c0628026805b 0x18c400a8049004f 0xcbc52e404f805a))) (q (q (w 0x314002850b11be 0x18c4027858d0576 0x54024850b005a 0x2c4049402d804a) (w 0x46407a8b7f01be 0x163415d829501aa 0xfc18d80db117a 0xb4012804908ea)) (q (w 0x943188026804b 0x237a013c049002a 0x31400288b30bb2 0x9431880270b1a) (w 0x1242858015005a 0x542cd88da802b 0x1c5a012c01511b2 0xab419b819d029e))))) (q (q (q (q (w 0x3440cd8e25061a 0x9240c980d50bf2 0x234c14a83030fe6 0x234444a88db0b1a) (w 0x54012804908ea 0x129c0784027800a 0x236c46e8295004e 0x129c0c44027802a)) (q (w 0x236c013887d12a2 0x111c4224027802a 0x4340bf8c3d0dfa 0x35f2016c9150d2e) (w 0x27744998b6d0152 0x163446985df004e 0x64c06a802511a2 0x13e002801511b6))) (q (q (w 0x1dd460680471981 0x1634469804f0f6a 0x9c01285b711b6 0x9e002801511a2) (w 0x11043188aa10049 0x234401388b1007e 0x560028049002a 0x14472859b11cd)) (q (w 0x196c21485ee804b 0x96c02186770026 0xfac03c40278086 0x59c0d78b80808f) (w 0x28c422980f7073a 0x67c0c6808f028e 0x10a024c00501aa 0x14c02480590356)))) (q (q (q (w 0x262027c0d5011e 0x7c03140518076 0x18e0cc80b280b3 0x9b2034c59b1111) (w 0x33405d81410106 0x47c0848121090a 0xfac2e6817102de 0x24e40068013018e)) (q (w 0x35433b849d0142 0xe401b80c08027 0x10d406381bf075e 0xe633b849d0142) (w 0x9c09781fd0221 0x4c07d80710072 0x127421a8a4302ba 0x14d40d286770b36))) (q (q (w 0x149c023401381aa 0x14d40d2849d0026 0x1a2009c0150656 0x14d40d280130056) (w 0x6c4664013802a 0x5429a81a50026 0x19142e08a368027 0x1ae435b891f1266)) (q (w 0x86c4e8401b8c62 0x1a5c3788c3718c2 0x9e18980eb0d1e 0x1a3c5128de3038d) (w 0x4144718c1701ce 0x1b043758915123e 0x156427287cf0f8e 0x1fb400d403980d6)))))) (q (q (q (q (q (w 0x24c0728b6f0d72 0x354487850118fa 0x6e05c8015093a 0x183416c891f157d) (w 0x96409182290d72 0x39407f81b716de 0x6c186810f0552 0x162421a80d50072)) (q (w 0x193405c80150d06 0x156431884e5025a 0x22240b4815b0fba 0x23c406584e50b92) (w 0x542758589117a 0x4c01287ff114e 0x4200dc59b0b52 0x1c8439b87dd0b12))) (q (q (w 0x1743e08c4d033e 0x13942068a0d061a 0x14a444488bd05e2 0x149c09c810b01aa) (w 0x4c00d859b002a 0x442cd88cc8023 0x4e33981728023 0xe6465801b893e)) (q (w 0x1394280824b1175 0xbc42e48965098e 0xc4c01c80570c62 0x541f988870ffa) (w 0xe600889011196 0x3bc21f874b1175 0x15c3d5852901fa 0xfcc4438035057a)))) (q (q (q (w 0xe448088cb002a 0x3f401140358022 0xd406a81930a52 0x54480858d0072) (w 0x202008c0111196 0x46c0a940239c62 0x26400f8a310206 0x2e40cb4035808a)) (q (w 0x35c0ca80628073 0x5541318349069e 0x1b40464047800a 0x1c0ae825b010a) (w 0x155c0b8816502f6 0x19dc01789b700b2 0xbc43ad4007886a 0x542518007120a))) (q (q (w 0x1e44487ff08ea 0x222400381511179 0x60c05a40078ffe 0xed44a9402f800a) (w 0x30942ee85c10af6 0x11ac02a836f0462 0x1f448a802113ba 0x1ae435b8b35055e)) (q (w 0x23c45b781b10ab2 0xd5463180bd0076 0x6540238a31005e 0x3b406a88f902f6) (w 0x1bca010c0410172 0x21c03e86f1005a 0x4fc0a181150112 0x241431888a711f2))))) (q (q (q (q (w 0x1ae451780250056 0x185435e86e70d9e 0x4dc017801f007a 0x247423d843f0946) (w 0x56c3ee8a710d6e 0x3b428e86830082 0x1c54388bd0172 0x1ffc00a812d01aa)) (q (w 0x1ec010402d8022 0xb4186831510b6 0x128c09b802f003e 0x241405c8025086a) (w 0xe2454388bd0056 0x11ec21f806b012e 0x1f7453886b7123a 0x54341804102b6))) (q (q (w 0x147409680d5000e 0x1400887ff01da 0x26dc5728064800f 0xfdc200809a8043) (w 0x139c1db8d4f0cce 0x247c356864909a6 0x1c5c38c871d1266 0x18c403582470e6e)) (q (w 0x7a015c6f505e2 0xf8c1bc83af00b6 0x3540bd808b00da 0x1c8411984bc803f) (w 0x24423e87c11c62 0x7c263873d141a 0xc3c01587dd02ae 0x1ce200fc30d0622)))) (q (q (q (w 0x170438d8469017e 0x1034199851b0a2a 0x18c4008896514a6 0x7c015c2f1004a) (w 0x241431882f10e7e 0x9421a84a30042 0x23e4096801108ea 0x1c01c8889114e)) (q (w 0x205c45e401f802a 0x1c01c8889003e 0x1e2cd8011002a 0x1294009401f9202) (w 0x22010c015003e 0x16340a282a900e6 0xaa012c19301aa 0x23d44518025061a))) (q (q (w 0x5401080570656 0x29040838007003e 0x205c45d401f800e 0x29040088007003e) (w 0x1e940274007800e 0xe5c13540118092 0x1c2fc849d0926 0x1407e80150a4e)) (q (w 0x1c00881c90ffe 0x4600a8535034a 0x24ec0c880610129 0x42415480e501f6) (w 0x12445e80430356 0x354195819f015a 0x6d449c822c803f 0x1c2fc80ff1732))))))) (q (q (q (q (q (q (w 0x8600a849d01aa 0x3940738c4f004d 0x124a013c06b16de 0x5e407280270ca2) (w 0x92461e8cfb16de 0xa842f84027800e 0x30405a86230086 0x1d3c61c8037091a)) (q (w 0x10bc1d78111001a 0x35400385f900e2 0x845188b17050a 0x3600a849d1636) (w 0x32c00680270fb9 0x229c2d480cf11e2 0x13ac45e86e51266 0x1c5c4ee88e717fa))) (q (q (w 0x4438d86bb003e 0x12740038535034a 0xa2006c005002a 0x2ff400687ff0a4e) (w 0x1c5c4ee88e7093a 0x1400380150022 0x67c02e896a801b 0x1c47385b70c62)) (q (w 0x37445e4011800a 0x16dc008801509d6 0x34002800711ce 0x127c0098056801b) (w 0x6843fa4011802a 0x163444c88df019e 0xa541248015093e 0x14003800d0b52)))) (q (q (q (w 0xb240bb8d4c8027 0x227445a891f0f3e 0x7244f787190e3a 0x9242db85ed0626) (w 0x391c3f7401f800e 0x6840f585e307f2 0x1fec68181bb122e 0x17b400a849f0ab2)) (q (w 0x1cfc00f82490b6e 0x40098631000e 0x16a414a8193001e 0x86006858d0022) (w 0x7c01080dd002d 0x400985b70e7e 0x64c2d48295001e 0x342c680110c62))) (q (q (w 0x600380150a6a 0xe00080031199 0x27bc16f82ef03c9 0x674154830d14a6) (w 0x177c2ac8d0316da 0xc31885b7037a 0x231c4618007033e 0x3600280d50002)) (q (w 0x27c0f182d901e9 0x92400188cd037a 0x1c00088c3001a 0x1b4c0694001800a) (w 0x51c00c40038d2a 0x5424e83971636 0x3606a80070bf2 0x1da008c31f0076))))) (q (q (q (q (w 0x14d400e81a50036 0x21fa009c001002a 0x5e00288e707e6 0xa00cc2951111) (w 0xc546db83730a46 0x24fc66085df0ab2 0x1de43cf88f11afa 0x1ef400689dd1266)) (q (w 0x139416487b50f76 0x42c055800b0352 0x16a40cf801907e6 0x5400080170b6e) (w 0x3d45184003800e 0x14046068c7d05b2 0xcc2ef81bb14be 0x22244b98193001e))) (q (q (w 0x400b85b70a6a 0x2e0018007002a 0x148c09a82511c8d 0x1e1c48a87990f96) (w 0x284c0d4878313ba 0x177c2db863109d6 0x400b8559000e 0xc439c8723002a)) (q (w 0x2b6c28f8c0d0592 0x177c2ac81bb14be 0x1c00185b70b52 0x229c0858001002e) (w 0x54009800b07e6 0xc00881b28007 0x5406a800b0172 0x2332001c0130002)))) (q (q (q (w 0x54001887b0afa 0x32409e40018002 0x2e406a81470166 0x11044a04003800a) (w 0x32fc026400b917a 0x45c08a8219114a 0x1b443cf813f0286 0x261c3e787cb0716)) (q (w 0x23c42ef8ad90cfe 0x239c45388f9000e 0x3b403b83130a3a 0x35402280230ffe) (w 0x69401f88bd033e 0x1400080150a6a 0x17e4135400d867a 0x3e0028007001a))) (q (q (w 0x30f408984f90901 0x24cc372813f1226 0x1c5c38d86cf123a 0x3b438281c90bca) (w 0x924000851d0626 0x19940604011800e 0x1b9435d8cfb02ea 0x10c19b806b0e36)) (q (w 0x17c13a830d0fba 0x4402980f919b6 0x16401e800f0aea 0x14d40d288e701aa) (w 0x924000803f117a 0x1c006801500ee 0xc344e4400d800a 0xcf401a88f10186)))))) (q (q (q (q (w 0xbc40e087ff1c62 0x239c00080070656 0x354022800d0c82 0x382007c005033e) (w 0x2c1c16c87c71c6a 0x342db8631139a 0x4600288e7000e 0x38c4061804b00a1)) (q (w 0x4428e87ff0642 0x3c444833d11e2 0x67c06a80450002 0x16dc3188940801f) (w 0x11044738007001a 0x14000800f117a 0x140038067001f 0x405380068023))) (q (q (w 0x227a009c00f001a 0x1f1c3688b1f1976 0x318c1868b950f9e 0xec094800902ea) (w 0x4c44480b9063e 0x16dc06a851d01da 0x4006800711ce 0x26002801111e2)) (q (w 0x1c00681f511cd 0xa009c005001e 0x257405c831f0076 0x35400a85351112) (w 0x1ffc00888f1001e 0x16dc00580130012 0x1c473800d0c62 0x692001c0050002)))) (q (q (q (w 0x64c00a85351a82 0xa5400140098006 0x28c456b80f48017 0x6dc59987f501e6) (w 0x3a40a282a9033a 0x163406a8959061a 0xcac32080030326 0x2c00382491722)) (q (w 0x3600280090002 0x945c7830d14a5 0xcac00586310c82 0x163400688df0b6e) (w 0x1400480070006 0x3c0a488b4801f 0x1634000800d11be 0x1400580070006))) (q (q (w 0xc2be8014801b 0x5d4095819a801f 0xb6407180f5016e 0x17e42ef8a5f181a) (w 0x64c06a800108ea 0x21fc2db800b0006 0x24003800d001e 0x340078881000a)) (w 0x30b1a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h116 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3979,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u37 Z1974 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,(R Z2196 u59 59),Z3309⟩,⟨⟨(R Z560 u76 76),(R Z4162 u60 60),(R Z560 u76 76),(R Z560 u76 76)⟩,Z1537,Z2382,Z3563⟩,⟨Z900,Z1755,(R u116 Z2623 116),Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,(R u91 Z1375 91),(R u100 Z2257 100),Z3337⟩,⟨(R (R Z668 u69 69) u78 78),(R u91 Z1585 91),Z2409,Z3619⟩,⟨Z943,(R u100 Z1846 100),(R u116 (R u100 Z2693 100) 116),Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,(R u57 Z2067 57),Z3158⟩,⟨⟨(R u12 Z462 12),Z4124,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1433,(R u101 Z2316 101),Z3439⟩,⟨(R Z748 u16 16),Z1637,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3689⟩,⟨Z1001,(R u101 Z1894 101),Z2770,Z3879⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z1222,(R (R Z2143 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4142,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u14 Z1506 14),Z2346,Z3508⟩,⟨(R (R Z826 u76 76) u78 78),(R u37 (R u1 Z1672 1) 37),Z2551,Z3746⟩,⟨(R u85 Z1068 85),(R u101 Z1933 101),Z2812,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z309,(R Z4076 u60 60),Z309,Z309⟩,(R (R Z1310 u28 28) u58 58),Z2211,(R Z3315 u127 127)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z1547 u78 78),Z2387,Z3569⟩,⟨Z906,Z1765,(R u116 (R u100 Z2679 100) 116),Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),Z2045,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z406,(R Z4098 u60 60),Z406,Z406⟩,(R (R u91 Z1389 91) u123 123),(R u100 Z2266 100),Z3378⟩,⟨(R u14 Z688 14),(R Z1603 u127 127),Z2417,Z3639⟩,⟨(R Z962 u27 27),(R u116 (R u100 Z1854 100) 116),(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1200,(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4128,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R u21 Z1456 21),Z2330,Z3454⟩,⟨Z760,Z1646,Z2471,Z3708⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1901 101),Z2778,Z3883⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4043,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1228,Z2161,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z516 12),Z4146,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u14 Z1512 14),Z2350,Z3514⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58),Z3760⟩,⟨Z1076,(R u101 Z1939 101),(R u63 Z2823 63),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z335,Z4083,Z335,Z335⟩,(R (R Z1314 u28 28) u58 58),(R Z2220 u123 123),Z3321⟩,⟨Z618,(R u63 Z1562 63),Z2391,Z3611⟩,⟨Z923,(R Z1788 u36 36),(R u116 Z2684 116),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2051,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u91 Z1393 91) u123 123),(R u37 Z2284 37),Z3410⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z1628 u28 28) u64 64),(R Z2432 u127 127),Z3649⟩,⟨(R u91 Z979 91),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R u121 Z2102 121),Z3187⟩,⟨⟨(R u12 Z475 12),Z4133,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1478 85),(R u14 Z2336 14),Z3467⟩,⟨Z773,Z1651,Z2484,Z3715⟩,⟨(R u21 Z1057 21),(R u37 Z1907 37),Z2795,Z3900⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4047 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 Z1242 57),(R Z2168 u122 122),Z3301⟩,⟨⟨(R Z538 u27 27),(R Z4151 u60 60),(R Z538 u27 27),(R Z538 u27 27)⟩,(R u14 Z1516 14),Z2366,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),Z1729,Z2586,Z3764⟩,⟨(R u21 Z1081 21),Z1958,Z2851,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2026,(R u57 Z2928 57)⟩,⟨⟨Z369,Z4087,Z369,Z369⟩,(R Z1337 u122 122),(R u100 Z2251 100),Z3327⟩,⟨(R Z644 u5 5),(R Z1574 u27 27),(R u63 Z2398 63),Z3615⟩,⟨Z932,(R u100 Z1800 100),(R u116 (R u100 Z2689 100) 116),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,(R u100 Z2056 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1425 91),Z2299,Z3433⟩,⟨Z724,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z989,(R u101 Z1889 101),Z2765,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,(R (R Z2138 u44 44) u58 58),Z3200⟩,⟨⟨Z495,Z4137,Z495,Z495⟩,Z1500,(R u14 Z2342 14),Z3496⟩,⟨Z813,Z1656,(R u57 Z2490 57),Z3721⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),Z2802,Z3909⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),Z3305⟩,⟨⟨(R u91 Z555 91),(R Z4156 u60 60),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u14 Z1520 14),(R Z2377 u78 78),Z3543⟩,⟨Z896,(R u100 Z1749 100),(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨Z1102,(R u37 Z1969 37),Z2859,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3981,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z286,Z4073,Z286,Z286⟩,Z1293,Z2197,Z3310⟩,⟨⟨(R u12 Z567 12),Z4163,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1539,Z2383,Z3564⟩,⟨Z901,Z1757,(R Z2646 u123 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4001,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1157 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4095,Z403,Z403⟩,(R u91 Z1379 91),(R u100 Z2260 100),Z3339⟩,⟨(R (R Z669 u69 69) u78 78),Z1587,Z2412,Z3620⟩,⟨Z946,(R u116 (R u100 Z1847 100) 116),(R u116 Z2695 116),Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R u57 Z2070 57),Z3166⟩,⟨⟨(R u12 Z463 12),Z4125,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1435,(R u101 Z2317 101),Z3446⟩,⟨(R Z749 u16 16),Z1640,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3690⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1895 101),Z2771,Z3880⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4040,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1223,Z2147,(R Z3210 u122 122)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4143,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1507,(R u14 Z2347 14),Z3509⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),Z2560,Z3756⟩,⟨(R u85 Z1069 85),(R u101 Z1934 101),Z2813,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u116 Z2892 116)⟩,⟨⟨Z331,Z4077,Z331,Z331⟩,(R (R Z1311 u28 28) u58 58),Z2214,Z3317⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1550 u78 78),(R u63 Z2388 63),Z3570⟩,⟨Z908,Z1782,(R u116 Z2680 116),Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1169 85),Z2046,(R u116 Z3096 116)⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R u91 Z1390 91) u123 123),Z2276,Z3380⟩,⟨(R u14 Z689 14),Z1606,Z2421,Z3641⟩,⟨(R u91 Z967 91),(R u116 (R u100 Z1858 100) 116),(R u37 (R u21 Z2720 21) 37),Z3837⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,(R u121 Z2093 121),(R Z3182 u64 64)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4129,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,(R u21 Z1461 21),Z2332,Z3456⟩,⟨Z763,Z1647,Z2474,Z3710⟩,⟨(R u116 Z1019 116),(R u101 (R Z1904 u69 69) 101),Z2790,Z3884⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4044,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1229,(R Z2164 u122 122),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z517 12),Z4148,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1513,Z2356,Z3515⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3761⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),(R u63 Z2824 63),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),Z2019,(R u57 Z2925 57)⟩,⟨⟨(R Z348 u69 69),Z4084,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1326,(R Z2221 u123 123),Z3322⟩,⟨(R u14 Z619 14),(R u63 Z1563 63),(R u63 Z2392 63),Z3612⟩,⟨Z924,(R u100 Z1796 100),(R u116 (R u100 Z2685 100) 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,Z2052,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1421 91),(R u37 Z2287 37),Z3424⟩,⟨(R (R u14 Z694 14) u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2433 u127 127),Z3651⟩,⟨(R u91 Z980 91),(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4029,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u121 Z2106 121),Z3188⟩,⟨⟨(R u14 Z476 14),Z4134,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u85 Z1481 85),(R u14 Z2339 14),Z3488⟩,⟨Z775,Z1653,Z2485,Z3716⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2796,Z3901⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4048,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1245 57),(R Z2169 u122 122),Z3302⟩,⟨⟨(R u91 Z550 91),Z4152,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u14 Z1517 14),Z2367,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,(R Z2592 u122 122),Z3769⟩,⟨(R u21 Z1082 21),(R u37 Z1959 37),(R Z2853 u127 127),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R u21 Z1142 21),Z2027,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1338 u122 122),Z2252,Z3328⟩,⟨Z656,(R u91 Z1580 91),(R u63 Z2399 63),Z3616⟩,⟨Z933,(R u100 Z1801 100),(R u116 (R u100 Z2690 100) 116),Z3827⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,Z1190,Z2057,(R u121 Z3137 121)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,(R u91 Z1427 91),(R u101 Z2304 101),Z3434⟩,⟨Z740,Z1634,(R (R Z2457 u16 16) u44 44),Z3666⟩,⟨Z990,(R u101 Z1890 101),Z2766,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R (R Z2140 u44 44) u58 58),Z3204⟩,⟨⟨Z505,(R Z4138 u60 60),Z505,Z505⟩,Z1501,Z2343,Z3500⟩,⟨Z823,Z1657,Z2511,Z3722⟩,⟨(R u85 Z1064 85),(R u37 Z1912 37),Z2803,Z3910⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4069,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),Z3306⟩,⟨⟨Z556,(R Z4157 u60 60),Z556,Z556⟩,Z1527,(R Z2378 u78 78),Z3550⟩,⟨Z897,(R u100 Z1751 100),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),Z2863,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R Z2883 u64 64)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4074,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1305,Z2207,(R Z3312 u127 127)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4165 u60 60),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1541,(R u63 Z2385 63),Z3566⟩,⟨Z903,Z1758,(R u116 (R u100 Z2676 100) 116),Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,(R u91 Z1381 91),Z2261,Z3341⟩,⟨(R u14 Z678 14),(R u91 Z1591 91),Z2413,Z3632⟩,⟨(R Z957 u27 27),(R u116 (R u100 Z1850 100) 116),(R u37 (R u21 Z2710 21) 37),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u14 Z465 14),Z4126,(R u14 Z465 14),(R u14 Z465 14)⟩,(R Z1446 u76 76),Z2325,Z3449⟩,⟨Z751,Z1642,Z2462,Z3694⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1896 101),Z2776,Z3881⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4041,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1224,Z2150,(R u63 Z3231 63)⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R u14 Z1510 14),(R u14 Z2348 14),Z3510⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨(R u85 Z1073 85),(R u101 Z1936 101),(R u63 Z2814 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,(R u101 Z1999 101),Z2909⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,(R (R Z1312 u28 28) u58 58),(R Z2217 u123 123),Z3318⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1553,Z2389,Z3608⟩,⟨Z920,Z1785,(R u116 (R u100 Z2681 100) 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),(R u100 Z2048 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u91 Z1391 91) u123 123),(R u37 Z2278 37),Z3395⟩,⟨(R u14 Z690 14),Z1608,Z2426,Z3644⟩,⟨(R u91 Z970 91),(R u100 Z1862 100),(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,(R u121 Z2096 121),(R Z3183 u58 58)⟩,⟨⟨(R u12 Z473 12),(R Z4130 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1467 21),(R u14 Z2333 14),Z3458⟩,⟨Z771,Z1648,Z2482,Z3712⟩,⟨Z1036,Z1905,Z2793,Z3885⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4045,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1231,(R Z2166 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z519 12),Z4149,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u14 Z1514 14),Z2358,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R u116 Z2579 116),Z3762⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),Z2829,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2020,(R u57 Z2926 57)⟩,⟨⟨(R Z352 u69 69),Z4085,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1328,(R Z2222 u123 123),Z3323⟩,⟨(R u14 Z621 14),(R u63 Z1569 63),(R u63 Z2394 63),Z3613⟩,⟨Z927,(R u100 Z1798 100),(R u116 (R u100 Z2687 100) 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1187,(R u100 Z2054 100),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z440 65),Z4117,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 Z1422 91),(R u37 Z2291 37),Z3427⟩,⟨(R (R u14 Z695 14) u16 16),(R (R Z1630 u16 16) u64 64),Z2435,Z3661⟩,⟨(R u91 Z982 91),(R u37 Z1879 37),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,(R u121 Z2109 121),Z3192⟩,⟨⟨(R u14 Z477 14),Z4135,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u85 Z1482 85),Z2340,Z3491⟩,⟨Z811,Z1654,Z2486,Z3718⟩,⟨(R u85 Z1060 85),(R u37 Z1909 37),Z2797,Z3907⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4065,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1256 u27 27),Z2170,Z3303⟩,⟨⟨Z551,Z4154,Z551,Z551⟩,Z1518,Z2369,Z3525⟩,⟨Z883,(R Z1734 u36 36),Z2594,Z3775⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R Z2856 u127 127),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1144 21),Z2031,(R u121 Z2939 121)⟩,⟨⟨(R Z379 u16 16),Z4089,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1339 u122 122),(R u100 Z2254 100),Z3331⟩,⟨(R (R Z665 u69 69) u78 78),Z1582,(R u63 Z2401 63),Z3617⟩,⟨Z936,Z1811,(R u116 Z2691 116),Z3828⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z1191,Z2061,(R u121 Z3138 121)⟩,⟨⟨Z459,(R Z4121 u60 60),Z459,Z459⟩,(R u91 Z1429 91),(R u101 Z2310 101),Z3436⟩,⟨(R Z746 u16 16),Z1635,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3668⟩,⟨Z992,(R u101 Z1891 101),Z2767,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1219,(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4139,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u14 Z1503 14),(R u14 Z2344 14),Z3501⟩,⟨(R (R Z824 u76 76) u78 78),Z1658,Z2537,Z3724⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),Z2806,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4070,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2194 u44 44) u59 59),Z3307⟩,⟨⟨(R u91 Z557 91),Z4158,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1530,(R Z2379 u78 78),Z3557⟩,⟨Z898,(R u100 Z1752 100),(R (R Z2618 u52 52) u59 59),Z3782⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),Z2869,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z308,Z4075,Z308,Z308⟩,(R Z1309 u28 28),Z2209,(R Z3314 u127 127)⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1544,Z2386,Z3568⟩,⟨Z904,Z1763,(R u116 Z2677 116),Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1167 85),(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨⟨Z405,(R Z4097 u60 60),Z405,Z405⟩,(R u91 Z1384 91),(R u100 Z2263 100),Z3375⟩,⟨(R u14 Z681 14),(R u91 Z1596 91),Z2415,Z3635⟩,⟨(R Z960 u27 27),(R u116 (R u100 Z1852 100) 116),(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1199,(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4127,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u21 Z1449 21),Z2329,Z3452⟩,⟨Z757,Z1643,Z2465,Z3707⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1898 101),Z2777,Z3882⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4042,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1226,Z2156,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z513 12),(R Z4145 u60 60),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1511,(R u14 Z2349 14),Z3512⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u63 Z2815 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2009,(R u57 Z2923 57)⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,(R Z1313 u58 58),(R Z2219 u123 123),Z3319⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u63 Z1557 63),(R u63 Z2390 63),Z3610⟩,⟨Z921,(R Z1787 u36 36),(R u116 (R u100 Z2683 100) 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),(R u100 Z2050 100),Z3105⟩,⟨⟨Z429,Z4114,Z429,Z429⟩,(R (R u91 Z1392 91) u123 123),(R u37 Z2281 37),Z3399⟩,⟨(R u14 Z691 14),(R (R Z1627 u16 16) u28 28),(R Z2431 u127 127),Z3645⟩,⟨(R u91 Z971 91),(R u100 Z1866 100),(R u101 (R u85 Z2742 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1205,(R u121 Z2100 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4131,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1475 85),Z2335,Z3460⟩,⟨Z772,Z1649,Z2483,Z3713⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),Z2794,Z3886⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4046,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1235,(R Z2167 u122 122),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z521 12),Z4150,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1515,Z2361,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u116 Z2580 116),Z3763⟩,⟨(R u21 Z1080 21),Z1957,Z2842,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2025,(R u57 Z2927 57)⟩,⟨⟨Z365,Z4086,Z365,Z365⟩,(R Z1336 u122 122),Z2250,Z3325⟩,⟨(R u14 Z622 14),(R u63 Z1573 63),Z2395,Z3614⟩,⟨Z929,(R u100 Z1799 100),(R u116 Z2688 116),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1188,(R u100 Z2055 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1424 91),(R u37 Z2296 37),Z3432⟩,⟨(R (R u14 Z697 14) u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2437,Z3663⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z2764,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,Z2117,Z3194⟩,⟨⟨(R u14 Z478 14),Z4136,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1496,Z2341,Z3495⟩,⟨Z812,Z1655,Z2487,Z3719⟩,⟨(R u85 Z1061 85),(R u37 Z1910 37),Z2799,Z3908⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4066,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 (R u91 Z1265 91) 121),Z2188,Z3304⟩,⟨⟨(R u91 Z554 91),Z4155,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u14 Z1519 14),Z2372,Z3528⟩,⟨Z894,(R Z1735 u36 36),Z2606,Z3776⟩,⟨(R u21 Z1086 21),(R u37 Z1961 37),(R Z2858 u127 127),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1154,(R Z2032 u36 36),(R u121 Z2940 121)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R Z1340 u122 122),Z2255,Z3333⟩,⟨(R (R Z666 u69 69) u78 78),(R u91 Z1584 91),(R u63 Z2402 63),Z3618⟩,⟨Z942,Z1817,(R u116 (R u100 Z2692 100) 116),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1193,Z2064,(R Z3155 u127 127)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4122,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,Z1431,(R u101 Z2311 101),Z3437⟩,⟨(R Z747 u16 16),Z1636,(R (R Z2459 u16 16) u64 64),Z3670⟩,⟨Z995,(R u101 Z1892 101),Z2768,Z3878⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,Z1221,(R Z2142 u58 58),(R Z3206 u122 122)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4141,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1504,(R u14 Z2345 14),Z3505⟩,⟨(R (R Z825 u76 76) u78 78),(R u37 (R u1 Z1666 1) 37),Z2541,Z3735⟩,⟨(R u85 Z1066 85),(R u37 Z1915 37),(R u63 Z2811 63),Z3916⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4071,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2195 u44 44) u59 59),Z3308⟩,⟨⟨(R u91 Z558 91),Z4159,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1533,(R Z2381 u78 78),Z3559⟩,⟨Z899,(R u100 Z1753 100),(R (R Z2619 u52 52) u59 59),Z3783⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),Z2875,(R Z3978 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
