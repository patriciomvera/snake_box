import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2730722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 16040714383) (lf 140753327751344)) (node (node (lf 92919001325701) (lf 139649252048936) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 136904298930391) (lf 17249067257)) (node (node (lf 117108257235091) (lf 15772467302) (lf 117108257235091) (lf 117108257235091)) (lf 8389107741) (lf 53332690034719) (lf 3375413)) (node (lf 119859250946194) (lf 118211393151111) (lf 130857387704518) (lf 3359091))) (node (node (node (lf 1409359877) (lf 14362001438) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 6107603027) (lf 17181909208)) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 6376087579) (lf 3326211)) (node (lf 7822230218758660702340) (lf 8523341883) (lf 140202833862875) (lf 3547567)) (node (lf 10551960965571011592206) (lf 647235) (lf 909419) (lf 3441021))) (node (node (node (lf 1006706695) (lf 14227767331) (lf 1006706695) (lf 1006706695)) (lf 4094042157) (lf 1531270608053633044) (lf 9372081034554964132026)) (node (node (lf 3422740499) (lf 17047249022) (lf 3422740499) (lf 3422740499)) (lf 846776247694688404) (lf 68725987057749) (lf 3375385)) (node (lf 14429642899) (lf 21475328048) (lf 123710025212121) (lf 3539285)) (node (lf 1351843) (lf 6241755205) (lf 16980484269) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 16912449571) (lf 13745036271623) (lf 13745036271623)) (lf 4228243471) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 12685107379) (lf 123709890928845) (lf 3309861)) (node (lf 119307817394313) (lf 125908377247941) (lf 1876069) (lf 3490145)) (node (lf 125905424130181) (lf 6376005711) (lf 16040714415) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 10469859356) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 53331750412305) (lf 1666398938913718322)) (node (node (lf 15944059559941) (lf 117659824472116) (lf 15944059559941) (lf 15944059559941)) (lf 11879702673) (lf 123709622493337) (lf 141304224751841)) (node (node (lf 86321931657349) (lf 16643981419) (lf 86321931657349) (lf 86321931657349)) (lf 103916399665309) (lf 69825498701903) (lf 3522869)) (node (lf 10478164998020038557708) (lf 1035941177349128326) (lf 1071983720075411622) (lf 3375481))) (node (node (node (lf 2483200005) (lf 876574) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 14430150867) (lf 8523849851)) (node (node (lf 44533509398543) (lf 15302418532) (lf 44533509398543) (lf 44533509398543)) (lf 1482805) (lf 14832853147) (lf 3514795)) (node (lf 17044108140551) (lf 69823216705567) (lf 140202699612375) (lf 3457353)) (node (lf 88521223381137) (lf 1794253) (lf 1958123) (lf 3383707))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 117112149942421) (lf 1711436586065559612)) (node (node (lf 12013707411) (lf 126458065109076) (lf 12013707411) (lf 12013707411)) (lf 12752142502) (lf 68725987057693) (lf 3490073)) (node (lf 13745439023113) (lf 680003) (lf 141302345441489) (lf 3490135)) (node (lf 1351717) (lf 7315496973) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 1140924421) (lf 98967321215016) (lf 1140924421) (lf 1140924421)) (lf 12819243183) (lf 122610110881991) (lf 141304358985951)) (node (node (lf 46731190542357) (lf 15033262176) (lf 46731190542357) (lf 46731190542357)) (lf 16845889723) (lf 123709890863261) (lf 3522857)) (node (lf 972861642219094152) (lf 954875284410613892) (lf 130307497435301) (lf 3342691)) (node (lf 6641602578041397330052) (lf 5302181903) (lf 17248936173) (lf 15771828248)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 15101206735) (lf 1859795)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 11879653521) (lf 1008925627905638552) (lf 3162371)) (node (node (lf 117108257235077) (lf 17046683755) (lf 117108257235077) (lf 117108257235077)) (lf 139100905971885) (lf 52232909938719) (lf 3277119)) (node (lf 88521223348365) (lf 663623) (lf 991335) (lf 3506553))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 14430134419) (lf 8523833403)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3211535)) (node (lf 47830836371463) (lf 17114325167) (lf 1144036915530088654) (lf 3260747)) (node (lf 88521156264080) (lf 1925327) (lf 68726792429645) (lf 3539327))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 121510330671253) (lf 141304224522429)) (node (node (lf 14161207443) (lf 138552693194836) (lf 14161207443) (lf 14161207443)) (lf 104465551376534) (lf 105180088500219139439820828) (lf 3326235)) (node (lf 1261021641035644936) (lf 1728707) (lf 9445746397716005191840) (lf 3277149)) (node (lf 55528894341157) (lf 14027432077) (lf 61029808201775) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 999917878962176198) (lf 1153061709118554334)) (node (node (lf 29139004465157) (lf 139653010145376) (lf 29139004465157) (lf 29139004465157)) (lf 8389107771) (lf 139103053717661) (lf 3260715)) (node (lf 17044376608787) (lf 5839118407) (lf 1062975421309026468) (lf 3244397)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 17248936113) (lf 10469228572)))) (node (node (node (node (lf 1597587) (lf 12080021534) (lf 1597587) (lf 1597587)) (lf 96768366002312) (lf 15101206673) (lf 2039929)) (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (lf 3557187603) (lf 1794139) (lf 3227907)) (node (node (lf 117110136348821) (lf 139654889193596) (lf 117110136348821) (lf 117110136348821)) (lf 1135011022429913260) (lf 69825364418591) (lf 3408193)) (node (lf 8117414155484147122316) (lf 565257) (lf 8120999977) (lf 3309947))) (node (node (node (lf 11074183301) (lf 548899) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 51132995624981) (lf 16980598971)) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 53332555816989) (lf 3227925)) (node (lf 118207768879251) (lf 175926021685296) (lf 193520556818524) (lf 3375445)) (node (lf 303139) (lf 5436448837) (lf 16980484325) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 1335403) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 990909030104334484) (lf 1153060609606779068)) (node (node (lf 15944596496403) (lf 126458199326806) (lf 15944596496403) (lf 15944596496403)) (lf 4228341811) (lf 123709890977949) (lf 3359007)) (node (lf 119307280507029) (lf 6778691653) (lf 6913040483) (lf 3318163)) (node (lf 95119098552453) (lf 15906611405) (lf 16040911055) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 999917328870719638) (lf 1148555359906676926)) (node (node (lf 83418980732527781374738436) (lf 136354743648356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4094074909) (lf 9298154428528259072156) (lf 3211569)) (node (lf 102814874558611) (lf 56630687948871) (lf 61029808365639) (lf 3244399)) (node (lf 96218610196615) (lf 14966972615) (lf 140753462198448) (lf 98966515908636))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 15503581351) (lf 1712209) (lf 1007699)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 11215841098488869093392) (lf 123709622509721) (lf 141304358969569)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810925) (lf 53332690001999) (lf 3391797)) (node (lf 1286173) (lf 127007486173319) (lf 130857387704486) (lf 3391859))) (node (node (node (lf 2483101701) (lf 15033171998) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 5704933395) (lf 2040024)) (node (node (lf 43432789811215) (lf 15033172035) (lf 43432789811215) (lf 43432789811215)) (lf 1532083) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 1237015) (lf 4228243487) (lf 123710025162959) (lf 3342661)) (node (lf 10551960982613777399830) (lf 12175328519692063703106) (lf 876643) (lf 3506557))) (node (node (node (lf 1543577607) (lf 14228414548) (lf 1543577607) (lf 1543577607)) (lf 3288702989) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 103366241058964) (lf 53332555767837) (lf 3408153)) (node (lf 14429642887) (lf 1597507) (lf 123710025179345) (lf 3359063)) (node (lf 1368227) (lf 7315497029) (lf 15906480301) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 16912769148) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 12685107355) (lf 139103322218709) (lf 3326245)) (node (lf 720660063086346376) (lf 117111747289221) (lf 7315693637) (lf 3514795)) (node (lf 99517413499013) (lf 7449747535) (lf 140203773452495) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 6510223437) (lf 2056419)) (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 136903762026649) (lf 17249050849)) (node (node (lf 99516339658901) (lf 16644923512) (lf 99516339658901) (lf 99516339658901)) (lf 139100906021045) (lf 53332689936415) (lf 3391803)) (node (lf 88521223397525) (lf 1035945575395639430) (lf 8121016421) (lf 3408249))) (node (node (node (lf 4630814725) (lf 16643981342) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 14698586323) (lf 8389615707)) (node (node (lf 10035389073414974177288) (lf 15435874371) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 33538661834773) (lf 16846151899) (lf 3547567)) (node (lf 47830836387863) (lf 69823216607263) (lf 140202699579599) (lf 3162443)) (node (lf 123705863938201) (lf 1925325) (lf 1925347) (lf 3408255))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 14161191059) (lf 14227955796) (lf 14161191059) (lf 14161191059)) (lf 12752142486) (lf 68725718556749) (lf 3522841)) (node (lf 1261021641035644936) (lf 811075) (lf 123709622460577) (lf 3539287)) (node (lf 29140078370853) (lf 14027432133) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 11274838056) (lf 22541666164741) (lf 22541666164741)) (lf 11879702671) (lf 122610110881943) (lf 141304358756543)) (node (node (lf 29138736029701) (lf 15772418144) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 139103322218653) (lf 3162411)) (node (lf 972865490711134344) (lf 1026932878448541828) (lf 129757741859012) (lf 3391845)) (node (lf 8412526040113757855906) (lf 7449862223) (lf 16040960209) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 286750) (lf 1335431) (lf 1335431)) (lf 96768366002340) (lf 14027448465) (lf 1859763)) (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 1117012018962530456) (lf 3187075)) (node (node (lf 117110136316053) (lf 17047576702) (lf 117110136316053) (lf 117110136316053)) (lf 139100905971869) (lf 69825364451359) (lf 3326271)) (node (lf 103914654638229) (lf 5436399625) (lf 8121016361) (lf 3539321))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 14698569875) (lf 114248139091603012690067514)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 1810525) (lf 3326223)) (node (lf 10256524826167014998022) (lf 139650796044462) (lf 1843297) (lf 3293515)) (node (lf 123156108116120) (lf 1794243) (lf 68726792429613) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 990910679573217476) (lf 139104127525053)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 105181121517887267174711324) (lf 3440925)) (node (lf 153933305790472) (lf 1859779) (lf 9445746397716005126304) (lf 3293533)) (node (lf 55528894275589) (lf 14832738501) (lf 69826438094895) (lf 10939990040))) (node (node (node (lf 1677860873) (lf 123156577386536) (lf 1677860873) (lf 1677860873)) (lf 12819226767) (lf 999917878962176150) (lf 1153061709118554302)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860085) (lf 139103053652125) (lf 3309867)) (node (lf 32437673631771) (lf 6912860231) (lf 129757741613220) (lf 3309933)) (node (lf 1368103) (lf 14966989007) (lf 17248919729) (lf 10469269532)))) (node (node (node (node (lf 873787397950718084) (lf 548894) (lf 873787397950718084) (lf 873787397950718084)) (lf 96768365985928) (lf 1008921229322190992) (lf 3080313)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 11289668610479358230546) (lf 6376104027) (lf 3252619)) (node (lf 117110136283269) (lf 1135011022429847708) (lf 69825364353055) (lf 3440961)) (node (lf 8117414157133615890572) (lf 663561) (lf 827433) (lf 3375485))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 51132995510293) (lf 17114816731)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 103366241173668) (lf 68725718605909) (lf 3326229)) (node (lf 10268893319) (lf 21475344444) (lf 1585320401457348688) (lf 3391829)) (node (lf 319523) (lf 6241787981) (lf 15906676941) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 1925283) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 990910679573102740) (lf 1139548160517701820)) (node (node (lf 29138736029715) (lf 14362173526) (lf 29138736029715) (lf 29138736029715)) (lf 4228341787) (lf 139103053766869) (lf 3522847)) (node (lf 88520954929289) (lf 5704818693) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 16040911023) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 15771959336) (lf 92919001325703) (lf 92919001325703)) (lf 3288719377) (lf 123709622509781) (lf 141304359002361)) (node (node (lf 83418980840616371454885892) (lf 138553766936676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8389107765) (lf 1826911) (lf 3244337)) (node (lf 120407060603027) (lf 47834057990151) (lf 13208364209366475784230) (lf 3285391)) (node (lf 127005338443943) (lf 16040714439) (lf 130857723101360) (lf 10469531676))))) (node (node (node (node (node (lf 286739) (lf 125354795368476) (lf 286739) (lf 286739)) (lf 15503515783) (lf 6510223439) (lf 1007667)) (node (node (lf 684626317392527492) (lf 13087703092) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318524493969) (lf 136903762043033) (lf 17249067233)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 69825498701911) (lf 3424565)) (node (lf 51129237069845) (lf 127008023044231) (lf 127008761233574) (lf 3506547))) (node (node (node (lf 4630585349) (lf 15301640222) (lf 4630585349) (lf 4630585349)) (lf 483363) (lf 6107619411) (lf 17181909208)) (node (node (lf 9961593105863934074886) (lf 15033983072) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466515) (lf 14967087323) (lf 3416479)) (node (lf 17044108140563) (lf 8523341871) (lf 140202833862871) (lf 3408201)) (node (lf 10551960982613777399822) (lf 1695949) (lf 1007723) (lf 3539325))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 119311307530437) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (lf 12819259559) (lf 68725987057741) (lf 3424537)) (node (lf 963853893275631750) (lf 565315) (lf 123710025179297) (lf 3408215)) (node (lf 1466531) (lf 5167947789) (lf 139104127590605) (lf 125353990062096))) (node (node (node (lf 1677795335) (lf 17046683683) (lf 1677795335) (lf 1677795335)) (lf 7449468943) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 16845873339) (lf 123709890928797) (lf 3326247)) (node (lf 7969714099905612644488) (lf 125907840311429) (lf 13134568224772871192612) (lf 3539297)) (node (lf 125906229502117) (lf 5436465167) (lf 140203773452463) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 53331750395921) (lf 2056403)) (node (node (lf 42333143965709) (lf 125356405981236) (lf 42333143965709) (lf 42333143965709)) (lf 11879686313) (lf 136904298930329) (lf 17249018081)) (node (node (lf 117108525703317) (lf 16912449643) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021021) (lf 69825498701855) (lf 3277117)) (node (lf 88521223397517) (lf 581701) (lf 843877) (lf 3424633))) (node (node (node (lf 9463472261) (lf 16912449566) (lf 9463472261) (lf 9463472261)) (lf 1532077) (lf 14295916691) (lf 8389615675)) (node (node (lf 6493974569610265067656) (lf 15436636262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136125476) (lf 14698569883) (lf 3383707)) (node (lf 47830433718279) (lf 11732696719070832476190) (lf 1008928926708973774) (lf 3195211)) (node (lf 123705863938193) (lf 1695939) (lf 2056427) (lf 3441023))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 121510599237781) (lf 139105067049149)) (node (node (lf 10403111059) (lf 15772319828) (lf 10403111059) (lf 10403111059)) (lf 11946737814) (lf 68725718556701) (lf 3244315)) (node (lf 1261021641035644936) (lf 1614019) (lf 9445746397716005191888) (lf 3490139)) (node (lf 29139809902597) (lf 14832771277) (lf 69826438291535) (lf 85772107743256))) (node (node (node (lf 1677795333) (lf 13087604776) (lf 1677795333) (lf 1677795333)) (lf 12819226791) (lf 119311441649815) (lf 140204578693311)) (node (node (lf 46730922074117) (lf 136354475212896) (lf 46730922074117) (lf 46730922074117)) (lf 4094124085) (lf 139103053717709) (lf 3195179)) (node (lf 972865490711117960) (lf 1026937276495052932) (lf 129757741858980) (lf 3408231)) (node (lf 8412490009117514285188) (lf 7449731087) (lf 16040960177) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 1335326) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 15101206733) (lf 1728691)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1117015867454570648) (lf 3195139)) (node (node (lf 99516339626117) (lf 138555109113976) (lf 99516339626117) (lf 99516339626117)) (lf 139100905906333) (lf 69825364418639) (lf 3350935)) (node (lf 8117288054694580748428) (lf 581641) (lf 843817) (lf 3187075))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 8043744303020015894674) (lf 17114833147)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136010772) (lf 53332555817045) (lf 3522833)) (node (lf 10256777031044682629126) (lf 4228358193) (lf 1585320401457348688) (lf 3342667)) (node (lf 123156108116112) (lf 1053962173398220994) (lf 68726792233005) (lf 9663922192))) (node (node (node (lf 13355835527) (lf 876579) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 990910679573217428) (lf 1153060609606910172)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 123709890978005) (lf 3490077)) (node (lf 153933305774088) (lf 1613893) (lf 9445746397715736690848) (lf 3342685)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 13503516619794991923246) (lf 92369177608216))) (node (node (node (lf 2751668233) (lf 125355600674856) (lf 2751668233) (lf 2751668233)) (lf 16040583343) (lf 972895731106496662) (lf 1153061709118423230)) (node (node (lf 46732801187861) (lf 15301697636) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3326251)) (node (lf 50029859676187) (lf 6912925767) (lf 1892455) (lf 3342701)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 15906513073) (lf 10940022812)))) (node (node (node (node (lf 1089541) (lf 1597470) (lf 1089541) (lf 1089541)) (lf 385069) (lf 1728595) (lf 17181909208)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482931) (lf 6241869907) (lf 3260675)) (node (lf 6641530511650192507012) (lf 1564735) (lf 105785658223678075989245982) (lf 3506497)) (node (lf 52228882915351) (lf 1477224662940811272) (lf 991273) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 1531274456545771588) (lf 17114816699)) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (lf 103366241173652) (lf 68725718605853) (lf 3211543)) (node (lf 118207768879239) (lf 175926021685296) (lf 193520556818512) (lf 3424597)) (node (lf 417827) (lf 7315529805) (lf 15906676909) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719375) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 46730922074131) (lf 15772336214) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665754) (lf 121510733455517) (lf 3195173)) (node (lf 119307817394327) (lf 55531042086981) (lf 15504023779) (lf 3408225)) (node (lf 99517145063557) (lf 1695823) (lf 17114718415) (lf 116558433779736))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 3288703017) (lf 136903762043093) (lf 17249067261)) (node (node (lf 86321931657363) (lf 139653278580836) (lf 86321931657363) (lf 86321931657363)) (lf 4094009373) (lf 53332690034775) (lf 3326257)) (node (lf 102265051635858) (lf 56630687883271) (lf 127008828350631) (lf 3342703)) (node (lf 11342766215) (lf 13893165199) (lf 1153052362329948336) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 5436465169) (lf 679987)) (node (node (lf 756688309476966532) (lf 116560312827956) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702697) (lf 136904298930389) (lf 17249050873)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 95509714816837451367415836) (lf 53332690001951) (lf 3506485)) (node (lf 10478164998020038606868) (lf 963883583311200390) (lf 130857387475110) (lf 3252619))) (node (node (node (lf 2483134469) (lf 15435874334) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 5839151123) (lf 2056315)) (node (node (lf 113261375774854) (lf 15301640259) (lf 113261375774854) (lf 113261375774854)) (lf 12550824083) (lf 16846135515) (lf 3449251)) (node (lf 47830433718291) (lf 8523341855) (lf 140202833862863) (lf 3424585)) (node (lf 10551960982613777367054) (lf 1679555) (lf 1941739) (lf 3359103))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 7315234853) (lf 119311307530389) (lf 1711436586065690684)) (node (node (lf 10403094675) (lf 125358553464916) (lf 10403094675) (lf 10403094675)) (lf 12819161239) (lf 53332555702301) (lf 3473689)) (node (lf 1253401) (lf 581699) (lf 123710025113761) (lf 3424599)) (node (lf 1859747) (lf 7315628109) (lf 139104127590573) (lf 136349106503696))) (node (node (node (lf 2751537159) (lf 17046986878) (lf 2751537159) (lf 2751537159)) (lf 11879702695) (lf 119311441748167) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 12819325083) (lf 139103322218701) (lf 3424553)) (node (lf 972865490711134356) (lf 125908377182341) (lf 125909316706469) (lf 3309923)) (node (lf 125906229436549) (lf 7449731143) (lf 9372022478413690945710) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 6510223377) (lf 2056371)) (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 1117015867454570708) (lf 1157564759124410592)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 103915996946589) (lf 69825364451415) (lf 3211583)) (node (lf 103914654638235) (lf 4765294601) (lf 6913040425) (lf 3449251))) (node (node (node (lf 10000343173) (lf 17046683678) (lf 10000343173) (lf 10000343173)) (lf 1925293) (lf 14698602707) (lf 8523833435)) (node (node (lf 7674566190327676371080) (lf 876611) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125460) (lf 16846119067) (lf 3178765)) (node (lf 47830836371475) (lf 17114325179) (lf 1144037465621479630) (lf 3244363)) (node (lf 123705863905425) (lf 1794255) (lf 1941613) (lf 3506559))) (node (node (node (lf 13355786375) (lf 15302156388) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 119311307415701) (lf 141304224653501)) (node (node (lf 12013723795) (lf 136353669906516) (lf 12013723795) (lf 12013723795)) (lf 12752044182) (lf 68725718491165) (lf 3277083)) (node (lf 153933305790484) (lf 1630403) (lf 8302034753247350751392) (lf 3178845)) (node (lf 55528894308389) (lf 15906513101) (lf 69826438291503) (lf 10200793112))) (node (node (node (lf 2751537157) (lf 116559507521576) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 122609976533143) (lf 140203773386943)) (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 4094124061) (lf 121510330736797) (lf 3244331)) (node (lf 1269787) (lf 1630279) (lf 125909249589412) (lf 3178861)) (node (lf 8412526037914533249156) (lf 100949364644900102929432590) (lf 17248936145) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 11274616862) (lf 1335443) (lf 1335443)) (lf 92919873962120) (lf 14027432081) (lf 137454121795762)) (node (node (lf 112711552868493) (lf 138550545711156) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 1117015867454554264) (lf 3219847)) (node (node (lf 117108525670533) (lf 139654620758136) (lf 117108525670533) (lf 117108525670533)) (lf 851282596235411612) (lf 52232641437727) (lf 3375425)) (node (lf 8117414157133615939732) (lf 663621) (lf 991333) (lf 3219847))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 1744981) (lf 16980599003)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995749) (lf 68725987057755) (lf 3178773)) (node (lf 10268893331) (lf 175926021685296) (lf 1585320401457348688) (lf 3359055)) (node (lf 1335331) (lf 1679437) (lf 13429720636300764741676) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 1925155) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 972894631594852500) (lf 1153060609606910140)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 4094124059) (lf 139103322218715) (lf 3522845)) (node (lf 88520954929301) (lf 5704884293) (lf 9445746396616225063072) (lf 3211615)) (node (lf 99517413531813) (lf 13758931085) (lf 17114718439) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 126455112319016) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 999917878962077846) (lf 1153061708313116862)) (node (node (lf 46732801122309) (lf 15772450916) (lf 46732801122309) (lf 46732801122309)) (lf 4094074925) (lf 9298167940976811278492) (lf 3178801)) (node (lf 10404369013426366930962) (lf 5839052807) (lf 7449927751) (lf 3211631)) (node (lf 11745435815) (lf 14027448463) (lf 140753462198480) (lf 92369446043676)))) (node (node (node (node (lf 872488965) (lf 14227767326) (lf 872488965) (lf 872488965)) (lf 368675) (lf 5839167571) (lf 2097401)) (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 6241869851) (lf 3293443)) (node (lf 7822122132367603810436) (lf 4228341791) (lf 123710025195735) (lf 3522881)) (node (lf 52231030431767) (lf 647245) (lf 893035) (lf 3416479))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1531274456545771540) (lf 16846119099)) (node (node (lf 1812127763) (lf 17046683715) (lf 1812127763) (lf 1812127763)) (lf 99517749035156) (lf 53332555767885) (lf 3277079)) (node (lf 14429659287) (lf 21475344432) (lf 193520556802128) (lf 3490133)) (node (lf 811043) (lf 5436448781) (lf 16980484301) (lf 9664225296))) (node (node (node (lf 1122313) (lf 16644333688) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 29139004465171) (lf 136353804124246) (lf 29139004465171) (lf 29139004465171)) (lf 12819341499) (lf 139103053766813) (lf 3227941)) (node (lf 119307280490633) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3440993)) (node (lf 125906229469349) (lf 5436465223) (lf 17114718383) (lf 117657945423896))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 3288702993) (lf 119311441764505) (lf 141304359002337)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 8389107757) (lf 69825498701915) (lf 3227955)) (node (lf 119859250954395) (lf 127008023109831) (lf 131407143297191) (lf 3482023)) (node (lf 15503532199) (lf 16040845519) (lf 140753461969072) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117a319c5a50c65 0x140c22f491b86ea 0x13c4406491d86f2 0x247e17582f90cb6) (w 0x2486362878f0ebd 0xc3c16149238a72 0xb2a0f1c11503c6 0x7741614925853a)) (q (w 0x18a43324927822a 0x24ae20f84609253 0x24b632286030879 0x1daa497c6030cc9) (w 0x1d0c232476b8f3e 0x54c498c6c10d5a 0x119249ac5071267 0x3bc15749378a0e))) (q (q (w 0x24ee29584709273 0x1e7249ec7a90e85 0x25063ae893f8f3e 0x13144a1c5390c8a) (w 0xf4c0cc49458b62 0x1ac003494787ae 0x184c2c1494980c6 0x253630686709297)) (q (w 0x11542dc803b06d5 0x10ac31b865508a6 0x62c063817c929f 0x66c1718180818f) (w 0x24f4360418b832a 0x11824a9c46112a3 0x183422a49558c0e 0x19524acc65512af)))) (q (q (q (w 0x107c21f495b8c6a 0x3fc087801a92bb 0x25863d487a692bf 0x192433289638f36) (w 0xaba4b2c6290a32 0x181c17c896781ce 0x24de095893692d3 0x231a4b5c67b12b5)) (q (w 0x1e224b6c8d10b72 0x25be30d87a70f52 0x1ce24b8c11308a9 0x1b4a4b9c7430f52) (w 0x1c624bac7050f1e 0x1e5c39649778f3e 0x21bc244887292f3 0x25f631a865892f7))) (q (q (w 0x1e9c4bfc7a90eb5 0x18224c1c53d1303 0x18923c0c6ad0f02 0x1e3c38249858d06) (w 0x26263cf873a930f 0x16e42b5498b8eba 0x1a9c3c6861a931b 0x25fe4bf8742931f)) (q (w 0x1d8c3b049918a6e 0x1c0a4cac71d1327 0x1c0c158499792ee 0x1e3c39e49998d4a) (w 0x267630186609337 0x1e7c3ae499f88be 0x268e31a86569343 0x75c0ef88f70475))))) (q (q (q (q (w 0x1ea438b49a58382 0x26a633f897c934f 0x4ca4d5c58b11c9 0x75c11d41338d7a) (w 0x1fe408987fe8d7b 0xa5c330832c8ff3 0x44c43449ad8c0a 0x44c46749af90de)) (q (w 0x16e432e49b1912a 0x1b5635486d49367 0x1d8430d86a90f21 0x26de3ad853c936b) (w 0xe8c37987590e65 0x177c11d49b9844e 0x7f416649bb8b52 0x26fe15082bc937b))) (q (q (w 0x41c00d49c1820e 0xfa41f6899e9387 0x89c35186f487d3 0x1c0c3cf878a8deb) (w 0x11524e2c61b133f 0x7f416749c78852 0x272e18986589393 0x221a4e6c31d067d)) (q (w 0x1fe63fc810b021a 0xaf24e7c4f108a9 0x92c11d49d1853a 0x27563cf870293a7) (w 0x22e642f88b90035 0x13cc4ebc5bf0cb9 0x276e3b1870693b3 0x110415889dd8e7e)))) (q (q (q (w 0x27864c5853e93bf 0xaf24f1c1ff0b0d 0xcbc11d49e58626 0x27a64d387a693cf) (w 0x265c1a049eb867e 0x27864f0844293db 0x187a4f7c7630e7d 0x6ac41149f18cf6)) (q (w 0x7040e1821693e7 0x27de3c7878c93eb 0x26243c549f98e36 0x27f630d844113f7) (w 0x18bc33249ff883e 0x280e2dc85f69403 0x12c2502c6150599 0x139c2a64a078c6e))) (q (q (w 0x282e30384409413 0x12c2379c6f3044d 0x1802506c43302f6 0x1182507c5c1051a) (w 0x207400d4a11925e 0x13240c4481d902a 0x279614e89e49427 0x230409d81370035)) (q (w 0x261e4c387a0942b 0x270a50bc78f0f41 0x1a0447149c38236 0xd0250cc6490c52) (w 0xa043da4a1b84ee 0x28762b688c68f6b 0x1fba4b1c9630c8d 0x1c5c19d4a1f8d02)))))) (q (q (q (q (q (w 0x25de4bb879c9443 0x4240b64a238676 0x289e34088d2944b 0xaba514c63f0c2d) (w 0x1a1c30e4a2b8c0e 0x28be2828538945b 0x17541d189790eed 0xd02519c3251463)) (q (w 0x1a0430e4a358602 0x28e63c78746946f 0xc9c19f4a3b8f5a 0x28fe19387ce947b) (w 0x19c2520c78f0e4d 0x1e1c34c4a438c6a 0x1f8a522c0070dde 0xc4411d4a478ad6))) (q (q (w 0x292e25984589493 0x24a2524c30b1491 0x28fe28287ad147e 0x24a433083250ba9) (w 0x4c43e74a4d8c52 0x293e3ec87d1000e 0xf0c356879b0c89 0x29341d187a70782)) (q (w 0x1a5c34d87770e5e 0x30c52786950d32 0x18a43ec87e7084a 0x1a9c51f43c18fda) (w 0x1b9c1054a518e8e 0xa0429e875f0d4e 0x2740c680d494a7 0x2d405881070542)))) (q (q (q (w 0x7400d808703d2 0x48c52987b30782 0x16f42f981c9083a 0x15ac2b7845f08ca) (w 0xd3c1aa839914a2 0x16c0f981c306de 0x166c3f187ed0a0a 0x260c526409d8faa)) (q (w 0x1c34a86970eee 0x634061845e831b 0xe74232806700de 0x28fc35387270e8e) (w 0x1f9c3e8836f013a 0x1f543f685050fb2 0xb2c174864080cf 0x6c037c2a50c2e))) (q (q (w 0x1a6c34c8a4f003a 0x109c09183a30e5e 0x117c232841d084a 0x102c51f86a70e8e) (w 0x1fa40e1836f00ce 0xebc1d287d90fce 0xe1c1f883fd07ba 0x141432f805b069e)) (q (w 0x1a1c0ff87ed0fbe 0x188c23e861f0aea 0x1e7432440678afa 0x2504324409d8d4a) (w 0xafa0c6c53f0187 0xa7415f43c18d7a 0x187c0338a1e8d7b 0x1c9e282845e80cf))))) (q (q (q (q (w 0xd541ac85af148d 0x1ce43cd843d0c8a 0x18a422f87430d5a 0x287c260841f0a0a) (w 0x1a1c1b787dd0fda 0x1f3a3d9c0670afa 0x18e430b4a1f8a1a 0xc5411d4a3f854e)) (q (w 0x9bc0534a47861a 0x293e4c0866484df 0x2946193850d0a7a 0x352350c6a30d41) (w 0x17cc10d46a38542 0x2932529c1df0ada 0x1cb434b8777143e 0x15d421e84210746))) (q (q (w 0x1fbc26087d90fce 0x6a34bc7ab0d02 0x287e15e81150206 0xc043eb87cd053a) (w 0x185a526c2eb05f6 0x295e31f8a558546 0xed411d8a59885e 0x1f8c2b585bb0b7a)) (q (w 0x296e3f4835506b2 0x1a9420584050d2d 0x1e84353873d0f3a 0x1fbc3148a4d0c92) (w 0x296c29f84c10d02 0x19243ce86a50eba 0x16c0e1834f149a 0x13043ef837f0afa)))) (q (q (q (w 0x18a43d980670fba 0x1a1c3f686810fde 0xd542b540678406 0x1d8c3a44697887a) (w 0x29363ad85388f67 0x1d0c22f4a5b8982 0x296e20f8a5b0d5a 0x8ea4dfc103137d)) (q (w 0x4544f24a5d8546 0x1d0c3568a4c94bf 0x1912530c45f149b 0x18dc30b4a638c52) (w 0x130c07a843e94cb 0x26864d0870294cf 0x187a4a0c9410a7d 0x265419d406780ce))) (q (q (w 0x262c29c4a698a72 0x29b6511864894d7 0xabc4cbc9970675 0xfc42e183b494df) (w 0x29c61a785ff0bf2 0x17da061c0c30a71 0x24da127c5ff049e 0x11f430e4a73949a)) (q (w 0x17dc12785c894eb 0x29e631e823a94ef 0xd0453dc9770c8d 0xfc42ff4a7d85f6) (w 0x24d253fc34f070e 0x2a0603a89358256 0x2872541c8691032 0x1c0c15681c9039e))))))) (q (q (q (q (q (q (w 0xd042d787190d4a 0x1b2a53ec2fb14fa 0x2a160aa86cb8d56 0x10f2543c12302a5) (w 0x100c29f4a8986b2 0x2a364cd87a09517 0x2a3e3248603087d 0x1a9c35487a10e7e)) (q (w 0x1a382c7050e0e 0x10fa39fc69b0d32 0x1e8430386a70e7a 0x2a463828649055e) (w 0x1c9a549c6c302a9 0x2a5620f843f12e6 0x2a42491c92302a9 0x166c4464a9785f6))) (q (q (w 0x1d40aa4a9990d2 0x2a4e03a8a929537 0x1c9a54ec50d1031 0x296a54fc505149a) (w 0x14344104aa18a0a 0xf41e583689547 0x28a2552c56d0bf6 0x8ec1da8a29885e)) (q (w 0x2a9e2d385bd0b76 0x2232552caa50ad5 0x3bc54b4aa986b2 0x2aae37a877c952f) (w 0x2ab620185af0bf5 0x1e84557c53f0c8a 0x1cf435286a70eba 0x53a558c4c10e76)))) (q (q (q (w 0xf0c3224ab38246 0x2ade13b833e956b 0x1a4c3b785630b6d 0x13fc28483a30e56) (w 0x14e417f859f0786 0x1e743b086490c8a 0x1c6438e86a50d52 0xd142608629067e)) (q (w 0x2ae620185fa8ac7 0x1aa43ce8761155d 0x130438c871d0d4a 0x2abe03a87f68d53) (w 0xe40aa801b0206 0xa7415e82bb01ae 0x1b142b58aa903fe 0x100c29f875f0d4e))) (q (q (w 0x2aee1aa81c30bf6 0x1d7455ec3970a7d 0x16bc322879d0d4a 0xcec17583011576) (w 0x2a5c2b182770d52 0xb2a2b1c6290982 0x1aa60e1820314ba 0x16f431185a708da)) (q (w 0x2aee1aa857d0ad6 0x2aa4492846d0c45 0x2a5c2b1831d1576 0x15f42bf805b069e) (w 0x2a9a2b1c4c10c52 0x70c10186a9058a 0x1ba162c5a70b7a 0x6c1b483a90756))))) (q (q (q (q (w 0x1be2b5856d007a 0x11b42338aa7858a 0x16c0e1834f0c46 0x190c21b837f0afa) (w 0x166c4344aa98cbe 0xbac4e88a989577 0x1d74352879d0c92 0x110c20180ef0a7e)) (q (w 0x2afe2608ab10bf6 0x24942d682e90475 0x2b060f5829d0c2e 0x2afc561c0d70885) (w 0x2b0255fc4c11562 0xa7415d4ac18496 0xbec20787bc958b 0x1cf435387a10c92))) (q (q (w 0x2b1e26089e10886 0x2b1456380ef1531 0x185a563c28f049a 0x1aa41518ac985d2) (w 0x2b2e10181c30476 0x185c54b829d1125 0x2b045638acb0b5a 0x70c2368467157e)) (q (w 0x7fc260857d0afe 0x1aac3744abf8406 0x2b06150801a8dd3 0x158c3148abf0c45) (w 0x7ec11d4abf9552 0x185c1748332958f 0x11b4101829d124a 0x2aea566c57d0c46)))) (q (q (q (w 0x1074566888d03fe 0x2afc2f98ab1087a 0x15fc2b18aa9152e 0x18a432f861f00ce) (w 0x119c03745638982 0x1be1a7862308da 0x89a355c6ab0e11 0x16bc3224709948a)) (q (w 0x2aa60f28ac4948b 0x15bc01983d506d1 0x294e0ef8a530ada 0x1a0402d81c300dd) (w 0x35c09180d480df 0xed4257815502a6 0x1a0444080750b76 0x19143ce86a50d86))) (q (q (w 0x10c415086170c4e 0x70c1a781e70036 0x12be2d785a700b6 0xf541b4803b0d79) (w 0x1bc52984af0ade 0xaba037c643069e 0x294e30284af8e0a 0x2a5e54b82fb01de)) (q (w 0xa9c30b4ab190d2 0x130454b4abb8c7a 0x2b363408898957f 0x15f42b1806f157e) (w 0x13041bf843700ce 0x2a5c033406f8c3e 0x1bbc1134acf8982 0x1b0c1cd815495a3)))))) (q (q (q (q (q (w 0x110c4f0873b0d4a 0x2a3421f4ad386b2 0x10fc301864495ab 0x1a0456988fc95af) (w 0x1cbc1d14ad38982 0x19c2b18ad28e5f 0x8ea569c06f0c3e 0x2b02184c30f0612)) (q (w 0x2b0616182bd03ba 0x204256cc6811225 0x2b6656c83090d02 0x16b430782e50781) (w 0x7ec56c8ac08783 0x2b0602d81c3069e 0x10f456cc6030c91 0x2b6e352873b0f3a))) (q (q (w 0x2b7647e859b1101 0x3a406b8ac10d02 0x2b3c5698563159a 0x1be033861f00de) (w 0x158e34086871231 0x17c0aa4ac18c3e 0x2b3e2dc856c959b 0x2b4e381879f0d85)) (q (w 0x1c0c39d8a0b0561 0xe415e4adf8d4a 0x2b8e286881695c3 0xaf2043c031010d) (w 0x3bc1584ae584a2 0x2ba634385fe95cf 0x1ca2575c02f0435 0x2440cd47298efe)))) (q (q (q (w 0x2bb6490853e8eff 0x187a577c5c70ad9 0x18143324af18d0e 0x2bd64c486c295e7) (w 0x1a57bc4bf0879 0x2a9a348c6930d22 0x166c47d46938386 0x11b42338693154f)) (q (w 0xd3c0ff887f0c46 0xdfc21b857d00b6 0x1bc5788ac10cbe 0xa741848a1e80df) (w 0x1a4e068861688cf 0x14cc50fc4910c45 0x1be03784371583 0x119257cc4c30a71))) (q (q (w 0x141c40c4afb8246 0x48c18e892495fb 0x29ce2838a7295ff 0x53a53cc5ad14f1) (w 0x2b9a580c43f15ea 0x119a581c1b9037a 0x2862233c1c30406 0x24dc4174a198f3a)) (q (w 0x2c1e3c786c4960b 0x2c2e0a78b098e36 0xc9c4104b0d867e 0x2c461938818961f) (w 0x299a589c6350ce5 0x1c9a535c4c314d6 0x2c144714b15883e 0x2c5e1a78386960b))))) (q (q (q (q (w 0x98c2ea83211555 0x55258cc6610cca 0x269c3a14b1b80da 0x207a58ec341134f) (w 0x2bfc4974b1f8a1a 0x35c259845495ff 0x2c8e1aa839c9643 0x2202565c23d1595)) (q (w 0x185c33c841d153e 0x132411d82e505be 0x1af415e87f704a2 0xdbc1a7829d08ce) (w 0x15f42bf805b0386 0xe1c1fc820310f6 0x270c311847d10e2 0x21fc1a781c300b6))) (q (q (w 0x15ba592caf103fe 0x2c240a94b2786ce 0x2cae03a83411653 0x79c2e485fb04ee) (w 0x249421681230036 0x8ec17282df0c2e 0xe1c1d283b107e2 0xaf4128847d05d6)) (q (w 0x80c14e86bd0c46 0x70c1a789c3164a 0x19c2be857f00b6 0x29cc40f49c395e2) (w 0xc745364a738992 0x18a4311846d124a 0x230c34088d111a6 0x19c30f836f14e6)))) (q (q (q (w 0x270c46883010992 0x1ffa539caf100de 0x16c4668a7308ce 0x119e4e1806f069e) (w 0x270e352879d0c89 0x191a50ec1c91439 0x3ac0aa4a7385f6 0x1c4a486c5164b)) (q (w 0x1a6c3af86990d4e 0x89c1f186ef0a7a 0xc9453e827d1632 0x15d449486610642) (w 0x18a4465889b1082 0x2ab234cc68111a6 0xd0429e864704ee 0x1a6e38b875b0f36))) (q (q (w 0x181c213812d0d31 0x1d0c3d3845f08ca 0x18a4282869b0d5a 0x21bc34088d305f6) (w 0x15f42bf836f03fe 0x187c233888700ce 0x1a66578806f11a2 0xd3c552859b118d)) (q (w 0x166c16288c68d8b 0x1a9436181530246 0x1d42d786470f3a 0x1a04469862905f6) (w 0x166c50e820a858b 0xd0438d86a70dce 0xbec16286c504ee 0x15fc0f9834f00ea)))))))) (q (q (q (q (q (q (q (w 0x119c44380670afa 0xdfc57888d10c3e 0x7ce03786991186 0x1bc0f981ff10dd) (w 0x7ce27d847280df 0x1922059c0930165 0x1e74162c2af0c0a 0x1d7434cc6a50e06)) (q (w 0x1b244ed82ae8d4b 0x141c41646a7829e 0x1b9e4bf853c8d8b 0xa5416546ef88ca) (w 0x1d449a882c8e07 0x7fc43f806706de 0x188a3cecaf111c2 0x1bc3ce894988fa))) (q (q (w 0x276e0cc87f08f3b 0x2084193850d1251 0x48c5658b18943b 0x119420e88291026) (w 0x28742828727126e 0x1d0c3d38b050c52 0xec42be857506de 0x2a0447147a787ba)) (q (w 0x191c314882f1102 0xd0413b85fb0b5e 0x1e9c35687170f36 0xbec0ff857f06de) (w 0x1e74033837f07e2 0x1e762cd88d68d5b 0x2202356c6810d59 0x23f23d3c8710a0a)))) (q (q (q (w 0xa9430b4a1d8b36 0x1ebc58c4a7d885a 0x1d84061876305fe 0x2a0628286290a72) (w 0xdbc3568a831111 0x7fc1bf846700ce 0x25241c340678c3e 0x16c0378067069e)) (q (w 0x1e8c38382c480cf 0xb16245862280df 0x1a1c44b446780ce 0x185c09b84348d5b) (w 0x8ec16f82e5124a 0x80c35e82bd04a2 0xebc356895f053a 0x188c24283870762))) (q (q (w 0x15f402d834f0386 0x119e30f846700ce 0x19c356c4850c45 0x2c5428286e69507) (w 0x2a96470836f0ac6 0x16f405a807d03d1 0x2ab62b5856f0be6 0xdc565c07d015d)) (q (w 0x166c47d8aad06d2 0x1ce4533880f0352 0x158c58a87430f52 0x107c552840f0f92) (w 0xaa40e188e110fe 0xe1c1fe83f1074a 0x15f4541805b069e 0x119c1b7806703fe))))) (q (q (q (q (w 0x15f60bc833288cf 0x2342233c68708cd 0x187c2338aa58d0e 0x12ba233c067058a) (w 0xab2257c30501ea 0xaca556c2fb132e 0x29342324b058e0a 0x1992596c507149b)) (q (w 0x12144104b2f864e 0x1414598c0670c46 0x17540df8aaa9667 0xaac1f182630c12) (w 0x24a42cf824905e6 0x191432485350cc2 0x1e6c3ad87ad0f0a 0x1d243d4878f0ec6))) (q (q (w 0x2c5454a87430e8e 0x2cc42608629083e 0x119c1b785751666 0x19c162881e8e87) (w 0x10a423947438e86 0x19944b0869a8e8f 0x143431482fb064e 0x1a6e3a184670afe)) (q (w 0x1d8c20787610a7d 0x1d2651c845e8e87 0x1d86417850714c1 0x121426088e3083e) (w 0x1a6c162862311a6 0x1a6e233806706de 0x14741d189790ead 0x1d5e0488aca8a3b)))) (q (q (q (w 0x1a6a4bcc2810681 0x2bf452d469b8d02 0xb14443846706de 0x1a6c541888900ce) (w 0x296e128831a8d37 0x1ffc2648a81144d 0x15d40e182030612 0xe1c1ee83b108ce)) (q (w 0x2a0c461805b069e 0x1a6c16288411196 0x2a8c29c438780ce 0x238c50c879f0eba) (w 0x1d8250cc6810982 0x1a0450c841f1542 0x274417583870982 0x70c541869b12be))) (q (q (w 0x19c02d834f06de 0x166c437406788ce 0x19c30f4387918e 0x119e242861c80cf) (w 0x1a6e2b783d50ad9 0x23c23b0c48d0c45 0x1a0430f80670d1a 0x10a422b495f8c3e)) (q (w 0x12be26684ae9433 0x1922513c519165d 0x3d4266895d151a 0xf3c2fc4a81860a) (w 0x4c0a24a838bfe 0x13344ae4aa3802e 0x184c2b84aab81d2 0x2bf6266843e9597)))))) (q (q (q (q (q (w 0x5d60b981751371 0x187a597c4870c41 0x8b41994b318d1a 0x161259ac2291667) (w 0x240a24b378aba 0x148c2384b398016 0x2b865708ac49677 0x10c423a4b3d853a)) (q (w 0x50445c4b3f8282 0x24ac4b9843e9683 0x2b5656a86489687 0x2d160748629099a) (w 0x2d1e02c805b0599 0x2d262e685cf1371 0x118a5a5c55d0b05 0x107c1ba895d12e6))) (q (q (w 0x5b401882be92e7 0x148c2aa4b4d821e 0x2840ba4b4f8822 0x27c050870896a3) (w 0x68c0d3817302e2 0x172c1b78588813f 0x5ac017816696a7 0x2d5e346862496ab)) (q (w 0xafc15e82df14b5 0x196430782bc94b7 0x10f422084b301ae 0x2d6e10182c896b3) (w 0x19243c6ca170f19 0x2d7649e8788942f 0x16025afc47b0e8d 0x16e432b4b618b96)))) (q (q (q (w 0x274e13489d296c7 0x19ca5b2c11308ad 0x184c15d4b678c16 0x2dae30982be96d3) (w 0x155a5b6c42916c9 0x1a840034b6f879e 0x2dc610282cc8d43 0x61a5b9c2df0665)) (q (w 0x1d14369845f033a 0x1cec39e879f0f1e 0x1cee19389648da7 0xc6a39ec33113cd) (w 0x79c15f478f8466 0x2dd613882c893cf 0x2dde31a83310ce6 0xa74492826d0599))) (q (q (w 0x2dee4f4866696f3 0x2df631c8b790475 0x2dfe4928b7916e5 0x185a572cae5057d) (w 0x133439d4b8185ca 0x1c8438f4b838602 0x2e163d8833d0e3f 0x2da5c3c73d1249)) (q (w 0x28ec2304b898832 0x18a45c5c519144e 0xa745bf82bc971b 0x2e3e314864896ff) (w 0x2dde14e8b771491 0x185a5a2c41f1689 0x2408f4b918196 0x15c1644b938022))))) (q (q (q (q (w 0x2e5e2718454972b 0x2bf25b0c36f16c1 0x183c3394b9981ea 0x2e762ae85809737) (w 0x16225a1c41f1685 0x14643a44b9f8b96 0x2e1451347498f5a 0x1b6a5d0c3270c52)) (q (w 0x258c49446db8e42 0x2e8e3148a2692c7 0x2e9630d89f9067d 0x177c53c4ba7864e) (w 0x201a5d4c6770cea 0xcfa5d5c9050602 0xc9c4f54bad8e3e 0x182c2b849eb9746))) (q (q (w 0x14644944baf8caa 0xd412981ec9763 0x9be029826e9767 0x19025d9c1c11765) (w 0x16a42f346418b5a 0xe261a783888bcf 0x10d22afc3530abd 0xd341b4443586a2)) (q (w 0xdae1a6836a86d3 0x81a1b6c34d06d9 0xd3c1c542078386 0x17262d385c88717) (w 0x7a20f6c1c103d9 0x7040f741e98382 0x7c60e081f083df 0x2db20f5c1c103d5)))) (q (q (q (w 0x7044e94b6d88fe 0x16de2cf85b693a7 0xa6a0fac1bb03e9 0xd141af429b837a) (w 0x17562d085d486bf 0x7522adc5a30ab5 0x219c50a41d58372 0x1d5e0d48756942b)) (q (w 0x253a538c22f14e1 0x14541f4494f8766 0x2d262d08b4887d3 0x1a34fc69f000d) (w 0x1a7400346958d2a 0x1a763758226800f 0x89a375c6ed044d 0x1bfc14d42278de2))) (q (q (w 0xb7638582dc8537 0xe8a376c72b0745 0x1cc41d146f18e5a 0x1c2e39983a28dff) (w 0xfba1d1c7350745 0x1d3425143ef8e6e 0x1cae3b4855a8947 0x18222adc7670ab5)) (q (w 0x1e14304472d8f06 0x18ce3cc86328c13 0xfba36cc7a90db1 0x1e7c16e43ef8f52) (w 0x1cb63cf872c85bb 0x128a364c7630d91 0x1c8436b44a38ec6 0x1ad639086b48daf))))))) (q (q (q (q (q (q (w 0x1bb234ec7950d39 0x1e5c36e46ed8f2a 0x1a563cb86948dbb 0x1bc2375c7970dd5) (w 0x1e1c35c46f18f2e 0x1b7e3c386de8d73 0x1a14dc7870535 0x1dec11340078ef6)) (q (w 0x1bfe3bd86fe844f 0x1a7a390c7590ea5 0x1d64385469f8eb2 0x1c4e38a87128e17) (w 0x1b8a359c7150d65 0x1c5436846e38e2a 0x1b9638a86e48da3 0x1bf235dc7150d75))) (q (q (w 0x22d400d46fd8e2a 0xeb61d6801a8e2b 0x6a1a8c3510035 0x20ec00d434d869a) (w 0x1cce459801a8e63 0x6a1a1c3430035 0xd4c00d434f869e 0xe9e1d3801a86a7)) (q (w 0x6a1d9c3b30035 0x22a400d473590da 0x1d3644e801a8e6f 0x6a3a9c8bd0035) (w 0x228400d47599182 0x1d9e456801a8ec7 0x6a3b4c7db0035 0x221400d477b914a)))) (q (q (q (w 0x1e163e0801a8f07 0xed200dc7fd0035 0x20fc1da40198032 0x3e00783b48f0f) (w 0x1e1a00ac0150769 0x216c38a43b590b6 0x157e0e3855e8e2b 0x1cca398c1b70e61)) (q (w 0x20f41a1473390b2 0xd4e0e383528687 0x156a395c1bf0e55 0x20cc39a455b837e) (w 0x1cde42787368e6b 0x1d4a3a6c8430e99 0x219c3ac475390c6 0x1d8e42387628eb3))) (q (q (w 0x1da23b3c8530ecd 0x212c3bd47698fa6 0x1e0e41b87828ef7 0x6a3c2c7b90f09) (w 0x1aa4167401b8fea 0x1e1e1d4894e8d53 0x1e5614c82970e11 0x3c00a80191171)) (q (w 0x4dc1a647979216 0x4dc45c47998276 0x7fc2c2479f8276 0x18e414683168f53) (w 0x16e432e86550c02 0xa7c2de831a8f73 0x2dac16182bf0ada 0x1b4c4b947c183be))))) (q (q (q (q (w 0x107c07a83051732 0x17da369c4cd06ea 0x19623edc5bb082a 0xc6c15e47f584ae) (w 0x1ff6307863d15ca 0x20ee0ef82a1057d 0xcea41fc73d0595 0xc9c42cc61b13f2)) (q (w 0x404088873490b7 0x221617c885a90db 0x17e244ec375111d 0xddc39f48a18bae) (w 0x22962308465084e 0x22a628b85110e15 0xa74456c1dd057d 0x22d62cb88fc9167))) (q (q (w 0x231a45ec5971049 0x7f41a848c18b2e 0x10442a6494f940a 0xd325dac52716d7) (w 0x165c4464bb7885a 0x2eee2cb88fa9773 0x85c164832f13a5 0x7fc2eb894b0432)) (q (w 0x68c5a881a6977b 0x1cd25a8c1a70146 0x186a5dfc13b026e 0x4dc3c149f993f2) (w 0x7fc2c14bc18276 0x15745e2c5d71787 0x2f26278865c978f 0x14e24f6c9ed0559)))) (q (q (q (w 0x100c05b4bcb8966 0x9a413980ac979b 0x2f3e074844284e7 0x55457acaf50885) (w 0x262450582ae97a3 0x294c5484a0b93aa 0x2a4631a867494a7 0x1d32500c4ff1401)) (q (w 0x3940aa4bd38206 0x2f5e280853897ab 0x4d609a80070d7d 0x280435fc9810a71) (w 0x14e25ecc4b509fe 0x2f7625a8bdb89fe 0x53a5efc4b517ad 0x10fa5f0c0dd024a))) (q (q (w 0x1d6c4c48961125e 0x1e5a5f1c5390eba 0x2a441ff8be58a52 0x18e432c4be79626) (w 0x2fae193882a97d3 0x1c325f6c50d1055 0x2f6a183c307044e 0x46422a470d8972)) (q (w 0xf6432c4bdb89e2 0x2fc65f5833e97df 0x28f25f9c11b08a9 0x143429e87650e3e) (w 0x2fde06c869e97eb 0x1d625fcc091016d 0x2fee489800f002a 0x54a194c3290cc9)))))) (q (q (q (q (q (w 0x54a5fec0630252 0x35c5254bff80ea 0x3006260853e9497 0x167c2d286471219) (w 0x301606b84549807 0x1922603c5a50c89 0xbd617a8c098c5a 0x198a5a0c1431681)) (q (w 0x10f2605c25b04be 0x199a606c349068a 0x1bda607c25b04be 0x19f45214c118d3a) (w 0x305633e8a909827 0xa6e16c829b15a1 0xb660a181410ea5 0x301a60bc6fd0745))) (q (q (w 0x9043254c078b3e 0x30261788c089833 0x306e03580ed02a9 0x1bea60ec6cb0f25) (w 0x175c2ff46fb8e7e 0x30860bb81a4983f 0x134a611c4050e5d 0x1cfc3a880dd01b2)) (q (w 0x1962612c72f0dfe 0x1982613c2c10c1e 0x1992614c5a50b42 0x69a615c3210c62) (w 0x1162616c25b04ba 0xbac19d4c2f8852 0x30ce1f186609863 0x191a61ac5090a7a)))) (q (q (q (w 0xcea61bc5b30482 0xf41a64c398642 0xbc418f833a9877 0x308612e8c20987b) (w 0x3c00c80150e6d 0x30661228c18987f 0x19e2620c3b90879 0x1b240a74c438bae)) (q (w 0x311e08d8752988b 0x3126214811908b1 0x30ea625c31d0cc9 0x1de42ea4c3b8382) (w 0x313e191833e989b 0x290a628c6310cc5 0x17044d14c538bba 0x25f262bc31118ab))) (q (q (w 0xef44964c598cfa 0x1dcc2db43b98772 0x1df42ea4c5b8e16 0x2ff45f0870898bb) (w 0x1c7c3658c3d1836 0x26e262fc27d04f2 0x2f7c60483b907c2 0x1d943d2853f0a72)) (q (w 0x9f413c8c5f0e82 0xbfc38443b98982 0x306c5fe8be10646 0x1b2c19f8341187a) (w 0x130429c87650e3e 0x317e49081528e13 0x30e2630c5d70b05 0x9f43794c3985e2))))) (q (q (q (q (w 0xc9419f4c6384f2 0x176c101858298cb 0x31a633e8c5698cf 0x6400780150ec5) (w 0x25843324c6b91ba 0x1c441964c6d8e2e 0x30244bb8c388e23 0x31c61758b8e98df)) (q (w 0x25845f883351251 0x30c3b2875b0e3e 0xcd63148bed0a72 0x23e25f8c60b0cf1) (w 0x31d62ce8c738b36 0x19d263bcb4108e5 0x18d433e8c570e7a 0x31e638f833a98af))) (q (q (w 0xcea63dc42908f1 0x31fe1778c7d98da 0x10f2640cc2b1371 0x1c6c19d4c838842) (w 0x2c240aa4c85960e 0x321e4b086669613 0x1e5a5bdcb7b067d 0x196a644c4f309be)) (q (w 0xee43844c8b8c72 0xf4c1b543b98a1a 0x41c384c45508ae 0x288c5c74c8d8016) (w 0x323e31c86569447 0x29d235fc6bf1251 0x1a0430f4c918d0e 0x20b428689189927)))) (q (q (q (w 0x325e2ed8586992b 0x23f2594c1231651 0x1a1c34088fb0772 0xee6453884d11ea) (w 0x187a584cb09067d 0x20944a488c70772 0x306c39f43b98b36 0x31d25fecbfd17c2)) (q (w 0x18a406143b98772 0x30ea64cc50d18eb 0x3c1b54c9b802a 0x327e3408a74993b) (w 0x19c4650c60b0b05 0x1602651c6810bae 0x175c03386710c16 0x29b2651c6811946))) (q (q (w 0xcea536c4c90602 0x13fc3854a7b94f6 0x3a45f14ca58a12 0x645fd4be38986) (w 0x321c3ad4bfb9226 0x10a423e8454990f 0x26564ca8538994f 0x2792654c67b1345)) (q (w 0xfec33c4cab81ae 0x52e583814a995b 0x14fa657c4c10a71 0x132429c440d881a) (w 0x7140e082ba9963 0x554490853c9967 0x46408d801a996b 0x32e6083834e996f))))))))) (q (q (q (q (q (q (q (q (w 0x32da4bbc9770681 0x16ac2af4cb7820e 0x32ee1938be28abf 0x14e465ec98b087d) (w 0x33064c98538997f 0x10c41a84cc38986 0x14e44c08660998b 0x331e31486609303)) (q (w 0x66a53bc5dd14ed 0x13b44ad4cc9812a 0xc2415e4ccb8b7e 0xee43ce4ccd8232) (w 0x14341938b7a8773 0x305e60b8282999f 0x2bf2668c27b189d 0x26d429c4cd381d2))) (q (q (w 0x335e4da853e99ab 0xdaa66ccc0d1135 0xd744964cdb87aa 0xd7649f89890b62) (w 0x852496cc110505 0xcc4164421580be 0x78c2e44c1183ee 0x14f20f1c3d506d6)) (q (w 0x14a42384cdd8a16 0x24fc56c8afc99bf 0x1e2c30d4ce19312 0x160a672c98919c7) (w 0x257e32f858112be 0x1354062800f069d 0x164229845709c2 0xfe42378b1699cf)))) (q (q (q (w 0x103c29e4ce980b2 0x33b6344862099d7 0x33b2677c68b0ca9 0x138c22d4cf1891a) (w 0x33d62dc865499e7 0x180267bc04f0711 0x2e7c3334cf98b76 0xb340268168973f)) (q (w 0x33f6301846099f7 0x33fe29c897f08c1 0x1bba680c37514c1 0x4fc2394d03881e) (w 0xf161e281889a0b 0xc14683c6030185 0x14e43ae89891732 0x281423a4b998982))) (q (q (w 0x141c67f4d09827e 0x34361fc83889a17 0x10c423a8d0f88e6 0x344e2c888769a23) (w 0x5b268ac4b319fd 0x33fa68bc1670096 0x192a68cc0c30c06 0x2b940f649419282)) (q (w 0x10ac22c4d1b857e 0x347e4a582c89a3b 0x34862de81e50ad9 0x1cd2691c93d1255) (w 0x160a692c0fd0212 0x14f2693c58100ce 0x15742b64d298a0e 0x34b649e84609a57))))) (q (q (q (q (w 0x14d2697c6bb0745 0x24f456d875b072e 0x130420f891b0e8a 0x34ce2ae856a9a63) (w 0x11d25bac27516e9 0x40c39a4d358852 0x46c08387349a6f 0x34ee1028b369a73)) (q (w 0x2e5614e8b951249 0x29443ad86031a59 0xd645e74d2d8a7a 0x34f61ba8464979f) (w 0x349a527ca4f0a71 0x4b43504d3f8aba 0x1cbc1d188a5024e 0xfa61f483ee9a83))) (q (q (w 0x19dc33a8b7514f1 0x138c32e4d438e7a 0x2aa61878aa89a8b 0x34d26a3c11513cd) (w 0x45469b4d498286 0x13f42128cfe9a6f 0x30641a04d4b896e 0x198a6a6c2ff1833)) (q (w 0x186a6a7c62912de 0x3bc4fe4d5196ba 0x185a4fec3450692 0x31143834d538aba) (w 0x114c01d8454988b 0x355e57a814e9aab 0x28926acc9890879 0x13046064a258102)))) (q (q (q (w 0xaf41508c3a981b 0x39c0a74d5b8586 0x357e6ad84589abb 0x110a6b0c4411135) (w 0x2be26b1c0e90986 0x1e2430d4d658a0a 0x25c624489709acf 0x154a6b4c597114d)) (q (w 0x35b63458d6b8832 0x118a6b7c5911155 0xd1c0918d719aa2 0x77c1614d738692) (w 0x35de2eb86709aeb 0x62a6bcc2fb0675 0x167443540998132 0x177429386769af7))) (q (q (w 0x6400783429afb 0x186c6ac878a9aff 0x360607a82ae9ab3 0x11626c1c25503d1) (w 0x13c432d4d858ad2 0x36261b38d689b0f 0x227c39c893d1629 0xd241a38485087a)) (q (w 0xb40b24d8b868a 0x53a016c1090336 0xfe423a4d8d92a2 0x11f42394d8f88e6) (w 0x36366c684629b23 0x25d61578975030d 0x364e22a83d308ad 0x86a6caca37117d)))))) (q (q (q (q (q (w 0x146440d4d9784ee 0x11c402c84729b33 0xe061c084769b37 0x3676214847d1b35) (w 0x2d5a6cfc9d906d1 0xda42b74da18902 0xd2407784409b47 0x175c69f4da5868a)) (q (w 0x36a6313872c9b4f 0x36ae2dc85bf06d5 0x273a6d6c07302a5 0x10a423f8daf821a) (w 0x36ce30686589b63 0x19626dac60d1b35 0x2dbc32e4db7831e 0xe141008b3696df))) (q (q (w 0x12cc2728cd89b73 0x36ee3c8861a99b3 0x3fc150843101a9 0x14942a64dbd8272) (w 0x370621684549b7f 0xd026bfc0151afd 0x16e464749f993f2 0x35fe4588d7e991f)) (q (w 0xe026e1c2690bf9 0x37162918381827a 0x281a6e3c55d0add 0x18ec2584a078a3e) (w 0xfd433b4dc98a42 0x183432a4dcb87e6 0x37361e583cf08a6 0x366a6e7c68d0a99)))) (q (q (q (w 0xbec3254dd1885e 0x375617d82ac9ba7 0x199a6ebc5071035 0x25405b4dd99306) (w 0xfd42fc4ddb882e 0x20e44964ddd8c02 0x7242b948af915e 0x377e2f085f8925b)) (q (w 0x35e26f0c31d0675 0x17742ff4de3863a 0x1ec04083429bcb 0x37a628385389bcf) (w 0x271a6f5c38908e1 0x11ca4e3c11308fe 0x44c6b04ded885e 0xb3c15189d29ac3))) (q (q (w 0x7fc10b8219059a 0x16442ce88ab10d6 0x22dc09f8def9162 0xc41a14df18c46) (w 0x184c152804d0ade 0xb326f9c2cb059e 0x7fc6f38df5854a 0x16442ce88ab10d6)) (q (w 0x22dc6f8813f1bef 0x360c2b54df18c46 0x117a6c1c6110ade 0x186c3c4893d1bae) (w 0x227c6ebc349068e 0xcea6fcc8a31be2 0x44c4418dfb85f2 0x1c7c4c484411136))))) (q (q (q (q (w 0x67c30d87930f16 0x359c49e846308be 0x6ac06b881b0ff6 0xd1c6b9816b02d2) (w 0x37c444f83450692 0x33644d44d739bf2 0xbec17c88bb0ff6 0x37cc18e833b05d6)) (q (w 0x33646cc88be99b3 0x26243c9871f1bf2 0x1e2449e845f0f16 0xd246f8889f068e) (w 0x35c6b04cd99ae6 0x1efa6b0c3450692 0x6bc1a0886b0502 0xafc0b382eb03be))) (q (q (w 0x220c14e8d61057a 0x1e4c38f8df919b2 0x1efe30d878b1312 0x1efc09b8de71af5) (w 0x7fc10b47bf9ae6 0x1efc31188b699b3 0x33ee09d8cfa8f7f 0x4fc44f83491ae1)) (q (w 0x22ea6b0c123068e 0x228c44d8c0d15e2 0x358445b848d0916 0xd1c23187451312) (w 0x227c3df81230692 0x1cf43544d61827e 0x22ea6b9c8b1107a 0x9542b74de78b72)))) (q (q (q (w 0x15746b08d331ae6 0x187c2f48d269ac3 0x1efc2468d331146 0x37dc6f74d738aba) (w 0xd1c6cc845e9bdf 0x186c3c4893d0692 0x226c6068de69b33 0x227c241847f1146)) (q (w 0x186c3c589891b32 0x22fc2ae87bf0ad6 0x30366b988b71ac2 0x19526b0c68b1365) (w 0x35ce31a85b90cfa 0x22ea606cc0d1add 0x2bc46ccc8bf1542 0x226c6f3c3471926))) (q (q (w 0x121424588a3113e 0x1efc60688b7091a 0x28b43408d988f7f 0xb1444d83470c4a) (w 0x362c64988be981b 0x303457888bb0982 0x375c45b82c51136 0x1efe3df8d68981b)) (q (w 0x227c3df86ad116d 0x1d844514c0d981a 0x1efc45b4c0d981a 0x138c22947bf981a) (w 0x138c33f895a981b 0x36660ff82cc9b17 0x5a26ebc113057d 0x34226f8c0330076))))))) (q (q (q (q (q (q (w 0x117a684c04d009e 0x37ce1a483470a0e 0xb146f7cdef116d 0x37dc6c487989bef) (w 0x22da3dfc7bf107a 0x228a3dfc7bf058a 0x121444f848d1bce 0x1efe3df889b0c46)) (q (w 0x118c44f4d899bde 0x24f46c48123027e 0xd241a3861b0f12 0xafa3dfc7bf116e) (w 0x314a6c4c1df01fe 0x5ec06a4c538a4e 0x4ac6b844338866 0xd241a3889f1036))) (q (q (w 0x29f26f3c7bf0fb2 0x30ec11d8d7f0c7e 0x15b42b581db06c2 0x35fa31fc8b1107a) (w 0x16f42dd823b14ae 0xdfc1c285db0c7e 0x20f42ae8b370b06 0x35a40ff84291162)) (q (w 0x379c6b7859d10d6 0x20f60ef86bc8c7f 0x35c2cb88a71af6 0x220c3c589890882) (w 0x18fc44d89fd0c36 0x1efc3ec83450692 0xe942088a768c7f 0x643a64a578d0a)))) (q (q (q (w 0x29de4668015001e 0x35a607f810f0e99 0x11dc23983851989 0x77c14f82ba998b) (w 0x176c14385f89adf 0x8626bdc65d148e 0x35c26bfc1fb050e 0x126c1d14d71883e)) (q (w 0x175c2c34de7878e 0x130431489429bdf 0x37de01e81e89287 0x15b46fcc56b04a2) (w 0x26cc32a860b1bfb 0x1ea26ffc6870b72 0x46415f4e018aba 0x18a44c04e03853a))) (q (q (w 0x291c6454e058982 0x3dc3504c8b8476 0x130456d4e0781c6 0x5400c87689c13) (w 0x1a8a705c7e9001e 0x281a351c42d020e 0x2c4a503c4d7085e 0xb7c11d4e0d8e7a)) (q (w 0x383e32c865504ae 0x337a3cac795055d 0xc0c3244cdf885e 0x4fc24184769c23) (w 0xab4123864a9c27 0x385649f89d50606 0x37560dc81bd1ba9 0x141430487b31255))))) (q (q (q (q (w 0x385e0df81bd083e 0x20d417d89971ba9 0x197c1938b7f132f 0x1a1c4304e199026) (w 0x386606b8e191c37 0x386670c868110c9 0x37542608cc10e0d 0x212442085071c36)) (q (w 0x1214246848b108a 0xaf2660c8130c46 0x1ec414e871f1862 0x1a0443283271746) (w 0x20d4409813f108a 0x386434388611982 0x1ddc2ea4c3181ae 0x199c50086f11236))) (q (q (w 0x102c2028327125e 0x264c33e8d2910ca 0x1e243c8893d12c2 0x215441c82210c36) (w 0x2a40d246f18a0e 0x1edc5d3832702ee 0x1bfc0d486330d9e 0xf7c1dd87f30e16)) (q (w 0x34a429c8af917be 0x1cb449e899308be 0x1e2c3c487910db6 0x6f420f861b0f26) (w 0x20e411281bf000a 0x24ba054c50710aa 0xc9c6a8846112de 0x20f442642258a32)))) (q (q (q (w 0x18ce2c9858b1062 0x35940a78cab0fe5 0x24f43ad874b0d96 0x18a443085051256) (w 0x48c5bf47779c2e 0x33060aa815301ae 0xe442328aff08bd 0x24f44b087650a7a)) (q (w 0x1d466086c10d96 0x3ea57fc5050cbe 0x1ebc0a78c351a5e 0x24f43d986cb0eb6) (w 0x118426284c90e96 0x20e4002800319fe 0x352c314850510aa 0xdac1e585fa8007))) (q (q (w 0x20f414381e3000b 0x116401e8aff1062 0xaf417580c30966 0x333408c8e0316ea) (w 0x141414e8857036e 0x30a07dc8610c52 0x1fcc0f1c4c90602 0x18a4001841d01f6)) (q (w 0x210428282a910c2 0x33343f940038eee 0xcec65783011082 0x1ec43d7871f1326) (w 0x24945bc831d1252 0x2bc443080030246 0x141414e8857036e 0x3ee08789e68007)))))) (q (q (q (q (q (w 0xa7409d81370e62 0xe00183b88eef 0x1cc42af82e91721 0x75c0fe81ff0476) (w 0x2bfe14e8857036e 0x26245c8c3590881 0x2aa4426814f0d86 0x107c5c688650e7a)) (q (w 0x2e540a18813108a 0x46408a88410e62 0x2bc44308857036e 0x2aa606280d70246) (w 0x48c642cc85029d 0x2aa43f9830101ae 0x2e5418e8af110c2 0x53c67086c29a5f))) (q (q (w 0x46c42084cd0602 0x2aa43f98d2f0e62 0x2bc443080d7018a 0xb9452a4aa98246) (w 0x80c398823b01a2 0x2e5416481e70aba 0x165418e884d10a2 0x1b2438e833b0b36)) (q (w 0x215c0db807502a6 0xa7415e82eb15ca 0x33860918aa90d7a 0x864583805f1981) (w 0x1cf419d89d30e36 0x6dc164831d05be 0x3306175829d10ae 0xf04349c55f0d25)))) (q (q (q (w 0x15c0fb81ff0e62 0x20c441e81dd1982 0x2b9415e81b719c2 0x2aa614e8aa90d7a) (w 0x330603a83751269 0x12044328b451089 0x2af46b14b458d06 0x1e843d1899b1326)) (q (w 0x21243408865171e 0x1334311861f168a 0xbac43081071082 0x24941848a5b0fe6) (w 0x2bc40db8b7910ae 0x1cc255ec29d1552 0xb340fe8abd15d6 0x2bc414e830914b6))) (q (q (w 0xb7c11d8251049a 0x2aa45bc81b7124a 0xd542b94abd90ae 0x1d42cd8bd1109a) (w 0x94412b8861099a 0x35c3f982df0476 0x249414e830914b6 0x215c55e883115e2)) (q (w 0x2bae0db8aa916f2 0x1cc4102859510a1 0x2bac42081070236 0xc2452d8abd1062) (w 0x2de45788857036e 0x2aa4492829d059a 0x2bae0ef8afe957b 0x100c2a48a511091))))) (q (q (q (q (w 0x1c41408b088a93 0x2d40c880b080e3 0x258428686648323 0xcfc34687171092) (w 0x14c2a4819104ee 0x1edc0818731009a 0x20c4311861f00e2 0x2cf415d82cd15d6)) (q (w 0xa7455e82bd01ae 0x2e1c4328629063a 0x6dc4098af110c2 0x2aa4492885716f2) (w 0x1526286853880e3 0x1c7442489930992 0x1fcc180833b0d1a 0x2e1c432881300e2))) (q (q (w 0x187c42b81b703ca 0xaec5788861063a 0x2aa4492829d157a 0x2124001886480e3) (w 0x187c038868d0d02 0xaec1668aeb1062 0xa7455e82bd167a 0xe554892516f2)) (q (w 0x1c600187610fa1 0x2572554c50d1025 0x1e045bf873901ae 0x130470b841f0246) (w 0xb142428841108a 0x1f440df81bd0c46 0x324c43286290006 0x1c44248af110c2)))) (q (q (q (w 0x1c608d88ac8007 0x384a456c1431379 0x7f43984abd8a4a 0x20f46c482cd021e) (w 0x204a3bbc29d0eee 0x4dc3984aeb864e 0x162c4284aff8276 0x7740408cd91613)) (q (w 0x21743bb884d15fe 0x7fc5844b458006 0x213414e8b45059a 0x1dde001885d0eee) (w 0x77c11d855f1591 0x2c2642b81b703ae 0x2d1614e82df0575 0x307630d8c1d02a9))) (q (q (w 0xaec126821b00be 0x32c5848b450476 0x1ddc3e88857036e 0x7fc4928b7901ae) (w 0xc42e829d059a 0x8ec1268ae09613 0x774017821b168a 0x24940fe8b090e62)) (q (w 0x215c0db82cd16f2 0xbc10b4b09853a 0x1b246dd4b4583ba 0x48c697c14f19c3) (w 0x1f44001885d1612 0x892584c0d70eee 0x1a4c0a242258256 0xb2c164805703fe)))))))) (q (q (q (q (q (q (q (w 0x1e4c38f833b063a 0x6dc17583c10c36 0x1174584883d053a 0xaf43bb800310ba) (w 0x21946088b09053a 0x217414e8813044a 0xf063bb87d10006 0xb340a088b30e61)) (q (w 0x1a4e14e88ad1612 0x1a4c0ff863310a1 0xc42e83c1108a 0x258449743c19612) (w 0x1a4e1018b4a8c67 0xf043bbc59d1061 0x1182001c00310ba 0x16e469543c1933a))) (q (q (w 0xafa584c1df133b 0x643984b4b8c2a 0x35460078c11802a 0x2c4a6b1c1e515dd) (w 0x100c29e4dbb8bae 0x386630d885c9c2f 0x187a70dc3d506d1 0x14143304e1d8d06)) (q (w 0x13044ae4e1f8c52 0x3886207853e92bb 0x2c5a64bc1fb192d 0x58a711c58307f6) (w 0x1cc2712c13b00f6 0x58c1668081054a 0x340a713c1ff1c4a 0x1d5c40987b70a0e)))) (q (q (q (w 0xfc4713812315fe 0xdbc1c58b1707fa 0x37521c5ce2508ba 0x1d5e001883513aa) (w 0x2bfe0018dd51069 0x175c69f859b1099 0x2cbc424859510a2 0x30cc1ce4d038d02)) (q (w 0x1bb41aa83710a2a 0x16dc428876f1a66 0x1d42cd8595109a 0x16bc42a8839043e) (w 0x1e04323849d078e 0x340c4328629171e 0x1eac39281bf037a 0x1aac3d2870105f6))) (q (q (w 0x1e2c30d885d1baa 0x210400188350eae 0x1c963ab8ce2893b 0x172c0ff831d1a3d) (w 0x219417d8e1f0676 0x1c6400188350d02 0x127441887570f56 0x188c24388490c3e)) (q (w 0x30ce420872510ba 0x10941a084c5182d 0x1c9c17d853919d6 0x219442485cd0a0a) (w 0x87c3118c93090e 0x20d442a88390442 0xdd42bd83750006 0x6ec24e8c3310a2))))) (q (q (q (q (w 0x1d1438c8841037e 0x21743ab876d0eba 0xb143e841bb8e4a 0x2104392885d0376) (w 0x87e2eb895e8377 0x2172110c6ab15fd 0xa8c164449d8e4a 0x6e40de8b048af7)) (q (w 0x21723abc003106a 0x1d5a3b6c7250c3e 0x123442484c11862 0x6ec001883505f6) (w 0x188c392885d0eda 0x2122392c72510ba 0x27bc21f84c11c3a 0x20d4077841f0e0e))) (q (q (w 0x1d5e3e88aff0006 0x21923b6c70115fd 0x1db43c086290eae 0x1c9420f81bf037a) (w 0x271458147578376 0x1d5c41cc85d0edb 0x20d40dd87250fa2 0x1db441a41bb8006)) (q (w 0x165c42647258006 0x1fca3abc68b19ea 0x12cc275843f01ea 0xac242ac003106a) (w 0x1d5a4afc61b133e 0x189c0dd886110aa 0x107c0df81bd0f02 0x2144700884c8eaf)))) (q (q (q (w 0xe2e2c885970716 0x217242ac48f02cd 0x21743bb88490716 0x1dde2ce885c8717) (w 0x1fcc392838b0fa1 0x21743ab884914ce 0xe2e20f8003106a 0x257a054c0a91025)) (q (w 0xc41a81b9037a 0xe2c582c0d712bf 0x1f443ab88490152 0x359c42e81bb0e4a) (w 0x2a642e8ce510ba 0x218405486870c3e 0x13ac32c40a98376 0x3d417587f30717))) (q (q (w 0x6e40de82b1055a 0x1fca392c003106a 0xbac17c865909e2 0x305e2258d328eaf) (w 0x30c60dd8af110c1 0x20d2619c4f10cb1 0xab23abc0030eae 0x30c470c49c5938a)) (q (w 0x138c6d98b9699cb 0x15944264d038912 0x19744d983550b5e 0x1fcc30684f108b2) (w 0x6fc0dc82f90eae 0x21041758003106a 0x35c0dd88610152 0x1aac3b582ad0562)))))) (q (q (q (q (q (w 0x6f467287930f16 0x2a600188350372 0x1fca3abc3f30aad 0xbac681810d05f2) (w 0xcea672c003106a 0x1a2c4304d03864e 0x204a68fc0a90376 0x2a468f88490de2)) (q (w 0x6ec4308c3110ba 0x6ee1dd84d28153 0x30d41ef86030e4d 0x88611087a48de3) (w 0xe224cbc003132d 0x1922618c3f903fe 0xbec26086290442 0x1a1c340886110ca))) (q (q (w 0x36844248003106a 0x88630f80a9108a 0x211411089491081 0x2bfc43042218152) (w 0x147c0168c109a3f 0x211442b84eb0356 0x215c6a8402d8152 0x35461108e189823)) (q (w 0x21126b3c9d50f16 0xb26d9c0a9027e 0x13ac0d5852316de 0x3d430687f308e6) (w 0x211467288410e4a 0xab417582b10152 0x6f400188350372 0x1c961108776805b)))) (q (q (q (w 0x21744af80d702cd 0x10c40f947778442 0x3424040873119d6 0x1edc140883102d2) (w 0x1fcc3bb81a9067e 0xab401682f91092 0x1e4438f86ab1326 0x257c30d80d70f26)) (q (w 0x88442e81b9037a 0x2a44228003106a 0x21046618706805b 0x291c27682ad0fe6) (w 0x16fc4d1865505d6 0x14a42ef88491822 0x18d458985250a56 0x6e442b81b7037a))) (q (q (w 0xc41a80a9108a 0x2bac43241f389f6 0xb418e81f30eef 0xc7460a877683e7) (w 0xb66d981f3005a 0x13cc0f9c03d06d1 0x182c32e856d0ad6 0x1aac15682eb16c6)) (q (w 0x186c07a87930fe6 0x165c42685b912be 0x6f4016847f1082 0x217405488450372) (w 0xb600188350442 0x2174278876d1081 0x1db600188350442 0x18042f083cb1821))))) (q (q (q (q (w 0xf40f482870bf2 0xc54523856d0ad6 0x33d44d9860b0c6e 0xc42b81b70b72) (w 0x6f417589c48eef 0x20d4110885d0372 0x1db43bb47b78006 0x15923bbc02d0fa2)) (q (w 0x1dac214845906aa 0x35c077878b1082 0x6fc0dc895f0c36 0x88442e80a9108a) (w 0x19742d78003106a 0x1db43bb884d0f6e 0x19722b2c02d0fa2 0x1054300476b8b82))) (q (q (w 0x39c4af47778b7e 0xb43e885650fe6 0xc41a822110ba 0x6bc20c8554805b) (w 0x10a423d8b968acb 0xb601688608f6f 0xb601682210939 0xb457f867d10c1)) (q (w 0x30441bf8e00893b 0x196c617863706c2 0x2a4422876d0b72 0x2144426849d0d1e) (w 0xab417585910b2e 0x2c0c420847b01ae 0x39c3f980a9108a 0x35443c986ab0562)))) (q (q (q (w 0x2174016859d1062 0x20d40dc81bd0442 0x172c55c476d8006 0x10e46d4865a90a3) (w 0x6fe0df81bd0966 0x264c4248aa90a71 0xab417581bf0f22 0x6f40dc87930d56)) (q (w 0x1e2c2cb884d0b72 0xc41a895f0c36 0xb4241867d10ca 0x11fc420822110ba) (w 0x2a4422876d0fa2 0x88432f868e8373 0x359c24e41bd805a 0x120c0dc81bd10ca))) (q (q (w 0x2a4422876d0fa2 0x20d411088388373 0x30c416641bd8006 0x10c459f82a508e6) (w 0x5a468480810e62 0x6e405488451b66 0x265c4e78860837f 0x1fcc2148813064e)) (q (w 0x1f440de80e71082 0x2a442280d7037e 0x257c00188350372 0x5a20dfc22110ba) (w 0x253c21cc081160a 0x88442e81b7027e 0x2a442284310372 0x12740de87d0893b))))))) (q (q (q (q (q (q (w 0x2a442284291082 0x1fcc4e78d1e893b 0x1e4c06b80e70d56 0x12740dc861b12be) (w 0xc41a822110ba 0xe9a001c1bd1082 0x304415281fd0872 0x14a429582cb059e)) (q (w 0x1f4409f84730cd6 0x21140db849d0006 0xb4110885d0152 0xe0df88650372) (w 0xe00187251061 0x156a016c7bf0fb1 0xd2c39540a98696 0x6e62148d90836f))) (q (q (w 0x36ea0decda50059 0x44c6b441bf8cfa 0xd2e3428bb48443 0x373221cc9fd0059) (w 0x167c6f3449d879a 0x1c9626d87868ab7 0xd72395c6350ff9 0x44688435d8996)) (q (w 0xec61d88a568e63 0x36223b6c5051a59 0x10b464647878542 0x164c2cc88f28f7f) (w 0x12d425f83a28fa3 0xc0728bf68fb3 0x309c3068d8481cb 0xc4c27886590cba)))) (q (q (q (w 0x6464d47f38232 0x116401e8cda8ffb 0x272c613865d0c1a 0x204e27881190626) (w 0x290a418c59d1a25 0x1a146b548358cfe 0x21064ee82b49073 0x195c25982eb087e)) (q (w 0x157c30b48458caa 0x21361ea865c9093 0x15b442bc3d303e5 0x109c093846290bb) (w 0x2544495486186ea 0x2a3457e4865829e 0x253e30286070c92 0xc14188af0df5))) (q (q (w 0x22be47b8c3e8df7 0x25462e083110cb9 0x85a4afc12708c1 0x22024cbc07b03fa) (w 0xdd423149cb8b32 0x27f608d8cb893bb 0x10f252bc42f08f1 0x24fc4c484cb156a)) (q (w 0x2ad61b584589553 0x2ae6286850711c5 0x2ae44108505105d 0x1d5e3ab85509573) (w 0x186a575c47b1819 0xbfc3244a17942e 0x41c41d87be95fb 0x15c02d84769077))))) (q (q (q (q (w 0x18bc287866095ff 0x4ac28c83c09607 0x4ac2888460960b 0x2ed614b893896df) (w 0x54a5fbc61108b1 0xeec29c4c118256 0xc58c4c278a7a 0x27e001809e9633)) (q (w 0x2d220bac00302e9 0xc3484b498006 0x1e00180068d23 0x1a8234ac0030d29) (w 0xc39f46a18006 0x1a7e001869e8e7f 0x2d42379c0030de5 0xc37a4b518006))) (q (q (w 0x2b460018ad08deb 0x1baa34ec0030d39 0xc11346eb8006 0x229600188a4844f) (w 0x320209ac0030269 0xc4dc4c318006 0xa6e001829a9373 0xc1a61fc00318c5)) (q (w 0xc5fe43078006 0x30960018c2497fb 0x1e52631c0031a81 0xc70347958006) (w 0x9dc20186008007 0x323620289b89903 0x326e3f5847f11bd 0x326c23e848b0fbd)))) (q (q (q (w 0x1ec0fe82189937 0x230c24287dc9973 0x3f408488b89987 0x2043cf82cc99cb) (w 0x34460ff8cd91296 0xc9c2868af314dd 0x1bfe37f87509a3f 0x11c35047518376)) (q (w 0x61406f81a3034a 0x11c0d24d2d81e2 0xc0bb80478346 0x1d3c69681bb01c6) (w 0xf8c1d186ed0da2 0x168429c853d184e 0x1c744c987170db2 0x27dc30d88b70377))) (q (q (w 0x24a4333833b0e36 0x143433286311402 0x1de2696cd1f064e 0xf9c1bb85d50e7e) (w 0x11823bcc91b0e4e 0x326c6614d418262 0x12cc6534cc38c32 0x6f429c889f1136)) (q (w 0x24f44c489931be6 0x1c5c38c871d0376 0x347c06b8d2d0676 0x24a450086650c62) (w 0x6ee28683270cce 0x2f0a0dec94b0599 0x103c3e44d1f8aba 0x35462f385fa9a5b)))))) (q (q (q (q (q (w 0xc9c0dd8c790f61 0xb340fb823a8377 0x66263cc60f0c72 0x92c2fd4d678302) (w 0x1b346104d6984aa 0x308634f873f0de6 0x5aa6b5c48119d9 0x28943cf88b900f6)) (q (w 0x3c00a877a944b 0xe8a6c2c8eb0032 0x5042394d898d42 0xf4c4264d918862) (w 0x197431b84f4909b 0xc410944f58cae 0x183c32a4da58432 0x2a0430284ae9b53))) (q (q (w 0x2b1e0e18ac69503 0x4fc3a34db38b0e 0x1bb43a784d08e8f 0x4ce34a81328e9f) (w 0xc5a6ddc12b10c9 0x16126e6c2290466 0x1cba6eac201070a 0x29726f3c50309fa)) (q (w 0xb3c1658a5d83ee 0xb3c52e883e9be7 0x19e639e867894bb 0x36226c0c2f91b01) (w 0x4ac2304e0786ae 0x15b270ec5191c33 0x169c1d5856b03e6 0x13c58b43ab8b56)))) (q (q (q (w 0x185c06587149c4f 0x16ac2d68ae1057a 0x38a609f82cc8e2b 0x38ae0b580c502d9) (w 0x2d22716cb490cc5 0x38be33189290a26 0x38c66ce84291bd5 0xad2719c11102d9)) (q (w 0xdbc57d402b8056 0x361c4054e3585a2 0x7242b6480b921e 0x15b46fb856a9c6f) (w 0x38e6213872c9bef 0x17da71dc10902c5 0x349c475868d0832 0x38f62d585a70b52))) (q (q (w 0x21ea71fc13f02d5 0xa4c71e890b0b3a 0x154a117c235045e 0x26942b64e3d89ca) (w 0x169c11c823511ee 0x16a45e142358b56 0x10a457542398b56 0x138c2148d54934b)) (q (w 0x2816502847295d7 0x202a117c239045d 0x16b417582f905f6 0x286c1d5880b8b4e) (w 0x286e30d87930e3e 0x240450d858b11ed 0xa741644a1b845e 0x224c2c582349787))))) (q (q (q (q (w 0x286e11789011436 0x390601b803b0315 0x242a721c2631371 0x36ea722ca1b1926) (w 0x2cc44854e4781de 0x16344804e499436 0x23da726c22f1c97 0x1bd2726ce4d0756)) (q (w 0x1f64727c2ed05ee 0x11944058b1c9ca3 0xb3c14e81231126 0x246a405c2770592) (w 0x2c7649e8961125e 0x202c18e833f0e2e 0x11f446e850506ea 0x9dc72488eb1c9a))) (q (q (w 0x286c485822f1202 0x23aa405ce451226 0x202c3114e458d1a 0x2402405ca1b1216) (w 0x21ec1178a1b8b2a 0x734156480b9016 0x393617f89b89c93 0x394e18e812305a1)) (q (w 0x24ca4e6c2771399 0x33dc0b24e558256 0x8342b64cf788ea 0x202e40585ab0b4e) (w 0x27e272bc05b0711 0x7241564e5985f6 0x202c2c688f69cb7 0x21ea405c22f1202)))) (q (q (q (w 0x8be117880b1436 0x202e2d585a70ad9 0x169c2d4822f0bf1 0x397e31486469cbb) (w 0x3972730c1130579 0x1a0472e4e638d0e 0x23341ba8aa09ccb 0x349c480890f058a)) (q (w 0x23742d48e630b56 0x391473289130d5a 0x24f44ee4e679cba 0x23ac6938e4a9cd3) (w 0x392e2d585a9090e 0x1c52716cbd91c59 0x38b418e829d172a 0x25845c78d4d05d6))) (q (q (w 0x1d6c38f893f06ba 0x100c29f87650eba 0x13044808c6f0bf6 0x16ac2d385a91a4e) (w 0x244c314822f1162 0x392c4668e63121e 0x39747228e650c46 0x23ac6938a1a8e2b)) (q (w 0xeac2d585a9090e 0x1c5447b823510f6 0x2afc72242358c46 0x1fa472e8e4b119a) (w 0x1c56731890f1cce 0x100c29e89a10559 0x185c2fd8505052a 0x252422288eb11ba)))))))))) (q (q (q (q (w 0x8bc2d485ad090e 0x398c48782fb1226 0x7242d385ab0ad6 0x224c38a88f71016) (w 0xeac7328623046a 0x8d4449871511ee 0x72415a422f8c46 0xeae0778a0a846b)) (q (w 0x114c22b810d09ed 0x13de4ca8340888b 0x169e3228a8d1511 0xe222d4c1cf0559) (w 0xa5c15645ab80aa 0x14242e686608b5b 0x3bc1ac8a0a8e2b 0xd6425d8c828fd3))) (q (q (w 0x1094287845e9017 0x1a743b7489386ea 0x233661f83409163 0x21ec117859d1215) (w 0x19434a86f890f7 0x314246ec28300da 0xbfc4fc48eb8642 0x49c09686a091ef)) (q (w 0x244e02c8b16921f 0xb724cac35513fd 0x12fc29f42dd852e 0xc9419086f29437) (w 0x2aa2637cca518a3 0xf8c4dc4aa9883e 0x2b4435c80f89907 0x38b60408e3a8d73)))) (q (w 0x103271dc4b3032d 0xcc1b4440d898a 0x392e20489b89c8b 0x39766c0860714cd) (w 0x2402731c6ab1312 0x8bc48582390b22 0x22f90f6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,8781713153955353460868),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,11363505130768278126597),(22,548888),(35,10551960982613777399815),(51,1121523314164293729),(55,15790975927630359339028),(56,959366238378991749),(67,756695457309204614),(76,544759511306622050728527675525),(78,1878069772278267964),(79,389300641935207681905832873525591345864708),(84,222108194734179),(89,62870636653085369849487502),(97,4612235510914550038588),(99,102265387180181),(114,14942159953224739758086),(125,1031423832416788613),(153,19948382936384840604368900),(154,25994340227052891329839108),(165,1896029188494884872),(186,2150128559605231334346751075393563),(197,66498963579883003948712076),(198,4612235510914415722556),(200,62870636581021727692275848),(219,224307217989731),(220,1121518367436087446),(221,572010483016966175),(222,130857387212950),(223,140204712976574),(234,10773348923201055662084),(241,563017030140936221),(244,810742502202318980),(245,1026919682631073957),(246,1026915284316102788),(247,1026919682362613892),(248,1026919682631049348),(249,116561924366501),(250,1324114368627269638),(259,1035923583082487942),(266,792726454291169289),(271,140204444541154),(272,815235655193903188),(274,572023678968258585),(275,1806001728584532012),(279,235),(282,1387199398966370324),(295,140753461969069),(311,13825794191),(313,7047444454062500708488),(333,32038858743756181790359570),(354,16711852185),(364,1135025313731870844),(366,126035017979635242799374362),(378,1711436584052023325),(387,307041168527758110209454997532),(388,8633927506343123763357),(404,14093884496543291498527),(410,9150157086440144248924),(417,80273342496835),(421,1148541614803321039),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(430,1878069770868924493),(431,11953940565911115702276),(436,116561924366468),(437,125358017388676),(438,125358554259588),(448,8191327264457945718919),(451,125358554021972),(452,126457663250566),(453,9445872513899069669533),(465,15053020595190753755202),(467,923326993851793540),(469,15384967400829514850329),(470,932334193106534532),(472,1148556458747240655),(473,986377388634980484),(474,119860593524899),(476,1026874047126118425),(480,115465033918161135642271766),(482,85837127740363342447091732),(500,68629144009654251201440942259461283910),(503,124825649582289029129879566),(518,1585335794821341201),(537,8080475631340185878675),(538,981902380739747986),(540,66526158282805),(546,5111721883152247919017177722159257),(563,140754200223897),(590,9445872495206566863053),(593,129661795582611912733114394),(599,562996686222671901),(634,633901773380077451713015414940),(635,436900847075950640),(654,2555846082063747991168796903096350),(676,1585336894333091871),(685,15053034108739421585474),(687,15436906723),(689,141303955308668),(690,9445746397715736240273),(701,12752216230),(702,9371806272641328963731),(723,37783433354955438108090450),(724,11363649245956354228265),(725,126457663250575),(726,1387141674538803236),(731,1639370194458083372),(740,1135037413527748780),(746,1648378493358686254),(755,1144045712428351662),(772,1927607717301207090),(793,1860056471401291838),(799,991299),(800,1144052860663316666),(828,77078245444454833737531554),(840,1751936540138848260),(841,130857387729071),(842,1769950938648330244),(843,102767402561894836414881874),(844,15385147558008749203476),(845,125909249663140),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,959366236768223379),(850,13023964316573926596628),(851,2213848007114865426452),(852,1053969319149797526),(853,3547445),(854,16711868569),(857,3350799),(858,3547409),(860,17613974810171790883760327713186004996),(861,3350805),(862,12148048020),(863,4686035998008270356542),(866,1134975282328625239),(868,3514649),(869,3547417),(872,3350811),(873,37782732284096246259638301),(874,3514653),(875,3547421),(876,3383583),(877,3547423),(878,3219749),(879,3252517),(881,3350821),(882,3350823),(883,188572754493520),(884,3547433),(885,1769972931565568044),(886,14352044320389790793794),(887,3579091736498750930966),(888,945892588104301574292467490895),(889,1819512527466643500),(890,1842030525603495980),(893,1176501089039917271056484411686916),(894,3350833),(895,12876304794493026664514),(897,12751913011),(898,11400650838089163833364),(900,8412688192243149996164),(901,14942340130748496445506),(902,1585336894333083677),(904,14757962747159198941214),(905,3350847),(906,14093884496543895789647),(911,3547457),(912,3318109),(914,1153060607526371541),(915,12618144956902162448454),(916,3481929),(917,1148555905836744852),(918,1878068121400131634),(919,14610298737421724516418),(920,1035946675980648595),(921,80273342496875),(922,756685010740740136),(923,1026900988382969956),(925,4686035995259021262879),(926,1148546560659128482),(927,1787965337157812228),(929,235851754471441),(931,999917878962200729),(932,14130777965448451899423),(934,954843394345042004),(935,2150173130585465956269840052797468),(936,20605184100368234344513846969725632540),(937,1134987379439861884),(939,9445746396616225054880),(940,1143994578694602878),(944,16711950489),(945,963850593599782998),(947,1035908187637710950),(948,684627416702812184),(949,1153060607593250989),(950,4685909891720205819926),(955,1153060607928934576),(956,465527381693864558343302455479283669417988),(957,1008886589873487968),(959,66497856775238581375606917),(960,1860053722890649650),(961,810728206269186100),(962,657604719426961424),(963,1031423831812808851),(966,3121529),(967,1135011021691650204),(970,51177427936563469212387987540404125700),(971,1117012568181407864),(972,887298197302730884),(974,125358687567913),(975,1116976830361927800),(979,9371909852130196578344),(980,127008761233577),(985,3514711),(986,79168125870110),(987,1139534415213011092),(988,633901773121805018081938186396),(991,1026939476591943827),(992,9298190436981426847892),(1000,126459139006505),(1004,123314344747336099095494722),(1005,1153052361860325581),(1012,15385039467769401614361),(1017,9445872502353392214173),(1018,9445872513899875238061),(1020,689132662241525788),(1022,8634058124478226407589),(1029,1531292599561445461),(1033,9445872501803636400285),(1038,80273342496798),(1048,15436415097),(1050,1148557009174143198),(1052,9408852909568585629841),(1053,972894629648474259),(1054,125906229469332),(1055,9408893417772754944150),(1056,1535760461839237140),(1058,5192923331761277002917761473871892),(1060,1126026365982359730),(1062,1153060606586691772),(1064,129754184147025),(1066,614085967227608350223638904980),(1067,121510263562405),(1068,8120680508),(1069,69827109027871),(1070,8707894651365222940869),(1072,1540287703248216083),(1074,3468379745755899019284),(1078,7859069664260307075112),(1090,572023676686557213),(1097,1540300898462031959),(1102,1035926876180766772),(1104,1153061708178972848),(1106,119998505593084561080893444),(1108,122407650373614628820762655),(1110,118209446748295),(1111,1026940575633997924),(1112,1643872141999194156),(1113,99517144924293),(1114,139653278580857),(1116,1116972980930379896),(1118,15301812254),(1120,125358553636948),(1126,14906410421716219543593),(1134,1338760365869130634451910846971913),(1141,210015244632123),(1147,68727597301805),(1159,15089828501747556081668),(1161,117661570228375),(1165,1540287703718486098),(1166,12618036870511105556559),(1167,626473226892776360600414953525),(1168,2892057),(1169,3579091739243838603272),(1170,12752167062),(1171,846776247090651269),(1172,1720444885033271358),(1173,1540282755446382614),(1174,129757741613093),(1175,1720444882952806462),(1176,1265563178176659478),(1177,3468379737509561810952),(1178,3579060201952221798408),(1179,12618009843414641926169),(1180,11363577188362316300313),(1181,9408812373322977894598),(1182,3383639),(1183,3416445),(1184,4612172460519632535612),(1185,4686036004055785652309),(1186,4612235513113774637133),(1187,7564052382712138514580),(1188,16711868629),(1189,130857387319462),(1190,1153061708313116883),(1191,37782326446705681365180436),(1192,1153060607593193645),(1193,1265563178176757782),(1194,1540282755446104086),(1195,1130524467246309524),(1196,77380587570808037050065044),(1197,1153061709319864540),(1198,12544348973408069525524),(1199,12617996332616565071891),(1200,3383679),(1201,38388007008281438160666684),(1202,38388006873161902319960095),(1203,11363464594523139842073),(1204,1387154318519672857),(1205,1148557009912430812),(1206,1067469668241670228),(1207,3137657),(1208,8302025742199402438809),(1209,3800443658184345960468),(1210,27807507699143586152136724),(1211,25568968752),(1212,175925887311889),(1213,8006643616846426308648),(1214,1153061709319733436),(1215,2892119),(1216,4686022494356415168604),(1217,210562987049040),(1218,140204444491992),(1219,3121461),(1220,3416405),(1221,2892117),(1222,139103590695108),(1223,3448953),(1224,1544788004811014224),(1225,3514721),(1226,887275652884635668),(1227,92919739654279),(1228,1878030185027371028),(1229,3449173),(1230,139103724937380),(1231,3088693),(1232,2892085),(1233,1153061709319864508),(1234,1139534415213011140),(1235,2810177),(1236,1148557008301686972),(1237,1026943868463800416),(1238,7748667831708851914846762539794462),(1239,6198795141428650868776),(1240,9150274193224595308596),(1241,1153060608197492924),(1242,2891897),(1243,226505905651792),(1244,262470492037476332793191841836),(1245,1148549309102653602),(1246,97867877499015),(1247,103366241001619),(1248,117110606307475),(1249,1878069772278399068),(1250,544968543817842724),(1251,990910129817165977),(1252,104464947265671),(1253,1144006672785547365),(1254,21476401329),(1255,9335025395928627650708),(1256,12617949332),(1257,1053947328648847525),(1258,3416373),(1259,1153060607593390268),(1260,1153060606586618013),(1261,66497856748212035271245852),(1262,1540287703248683030),(1263,25692699239112873404039188),(1264,3579082728199984545812),(1265,130857387475113),(1266,139100368904340),(1267,1031423832416747653),(1268,3137857),(1269,572025877991653407),(1270,270245118056202276),(1271,3514709),(1272,17114833145),(1273,725165861937872926),(1274,11342733448),(1275,3449209),(1276,8120664112),(1277,3088725),(1278,7859209291242790887558),(1279,544983389372448788),(1280,1720444883154198590),(1281,1153060608801546448),(1282,999917878961815702),(1283,1139534415481462938),(1284,77380587521269540660576461),(1285,15384967400829514850324),(1286,9224371956933029240979),(1287,1153060606787821737),(1288,115465033918152339079282710),(1289,85838345315539249942134796),(1290,1143998428126150782),(1291,563017031751532604),(1292,972895731307806868),(1293,1585320400853270605),(1294,139653278580777),(1295,1121519466880598168),(1296,27649359932),(1297,572025878327312444),(1298,614083547715527965501539106936),(1299,1720444884831887391),(1300,1017933926738911410),(1301,1387154318989631508),(1302,16980582616),(1303,1585336894333091927),(1304,274854729019115366590001463342),(1305,2576140874392781259207890914787391),(1306,175930249445405),(1307,17114800344),(1308,3449175),(1309,3137879),(1310,175930383663135),(1311,1139534964633067667),(1312,3449161),(1313,1153061709319880926),(1314,1711498158918287452),(1315,9335106447525364908189),(1316,9335106447525834768546),(1317,959382182504931349),(1318,3579091739247999762454),(1319,4686022487209388245054),(1320,572024229395562527),(1321,4612100396326377136148),(1322,137454121795771),(1323,999919528229519510),(1324,124259512541371),(1325,9298019300196190748820),(1326,77077654932437604500783254),(1327,139100368904325),(1328,3579091739247999860806),(1329,1711437685778645084),(1330,1139534965237235890),(1331,12544222866021097578525),(1332,436900847075967036),(1333,3579091735399373381661),(1334,563017030140674077),(1335,279256165802983444),(1336,9445804942310728138925),(1337,1711436586065690677),(1338,140754200223957),(1339,981901280825409620),(1340,1148555905367113890),(1341,563017030878871612),(1342,137454121820307),(1343,9445804940111704883334),(1344,562997787881807901),(1345,140753461944496),(1346,238045945298952),(1347,153941761531912),(1348,1531279404817883218),(1349,193528073035868),(1350,3121493),(1351,114860497212360430753120276),(1352,1153061709319749822),(1353,228701170245652),(1354,38386973855493776128655380),(1355,563000536660877337),(1356,125356406538292),(1357,153934379556884),(1358,810717758425391156),(1359,4685909894469455069254),(1360,4686035998007800537158),(1361,117658684162199),(1362,1157562007659970644),(1363,138553766936617),(1364,15385147574503235821645),(1365,12544348967910376710169),(1366,562984041838952484),(1367,756690501184462857),(1368,54407860551667615931891737),(1369,153941761531924),(1370,68916889244808478203216004),(1371,21476286526),(1372,139652338819167),(1373,1148542163887808659),(1374,1148541614467629209),(1375,563003285439946777),(1376,1121513969187749985),(1377,1531305793096949828),(1378,12617949348),(1379,8634116660276118233255),(1380,1017928977325973682),(1381,1062975419295621284),(1382,153940822007828),(1383,139103590695076),(1384,1783483730447679532),(1385,2531609),(1386,37783433282889047305846804),(1387,114860497212369227316109332),(1388,1711436584052219964),(1389,15385147558010427047996),(1390,139653278924926),(1391,15384967400829044949012),(1392,103366241173637),(1393,756674562896945192),(1394,99517749108884),(1395,11363577184513824161817),(1396,1139547610896007344),(1397,9335065929974877429893),(1398,154487894016080),(1399,1139536614974136484),(1400,2072825),(1401,1720444882952634419),(1402,1265562078530797588),(1403,12544222866021097775172),(1404,1585320401457291293),(1405,1540314091997552710),(1406,1711436586065559597),(1407,999917878961823879),(1408,3394583760612538630164),(1409,1720444884026613847),(1410,115465033918161135172050969),(1411,3449113),(1412,1139537714687156393),(1413,176473294159892),(1414,279249566853939220),(1415,117656267702335),(1416,98964569841716),(1417,1153061709319880894),(1418,12618144956902162473030),(1419,117661570228358),(1420,945824577910286286126261583916),(1421,153933305774085),(1422,15237582618667923464254),(1423,954832946501247060),(1424,972894631594008597),(1425,1477288985042141192),(1426,1261037034399662085),(1427,1031448573777313925),(1428,176481749901320),(1429,270242368672964630),(1430,3579082729298824781846),(1431,140754200305877),(1432,2040033),(1433,139650795946157),(1434,17047216301),(1435,127008962560166),(1436,117657945956485),(1437,8302007728900404797638),(1438,12617949317),(1439,118761685827731),(1440,1117010915222388856),(1441,3468402264857574031380),(1442,815244452427899013),(1443,13356122247),(1444,314470321470415540720478142508),(1445,116010624778388),(1446,7969808689242353901701),(1447,9445746394417134690464),(1448,389300641935232441916208542080267184160785),(1449,1040455769877504071),(1450,972865490711134341),(1451,16711950552),(1452,841876607301413200737071677508),(1453,127006345150639),(1454,3088727),(1455,1013431976379195542),(1456,127008760520775),(1457,1153060609606852796),(1458,7969952822025031950489),(1459,1153061708313157822),(1460,124807187701924),(1461,9445746397716005191887),(1462,968391031027835033),(1463,12617982821817683009561),(1464,127005539614855),(1465,139650796069038),(1466,16040476847),(1467,77380661434353220322762914),(1468,12148138134),(1469,572017632124321840),(1470,76473819410092127646138518),(1471,139650124660884),(1472,1017928977191755954),(1473,4686035992510107738141),(1474,210560637960240),(1475,9408893419422022385814),(1476,8301827554674377588872),(1477,4686022481711024300054),(1478,4686035992509906411542),(1479,1711437685778513980),(1480,1531279404348096532),(1481,954848893111279751),(1482,12752167047),(1483,9335065929974743187604),(1484,4612122919273994035229),(1485,1153061708312854707),(1486,130857387729094),(1487,945856013818933400168695578686),(1488,4686035992508430155807),(1489,1720444885033213983),(1490,8120680496),(1491,69827108929567),(1492,9445881505702812680354),(1493,1135033560404377661),(1494,29058646064),(1495,77380587570812985120686244),(1496,14093884498192089202719),(1497,125355601207437),(1498,11363577188362718978073),(1499,7859263343234412232836),(1500,125356406153268),(1501,138553766936697),(1502,1148546563343458440),(1503,756688860172288040),(1504,810732055700734004),(1505,12752167078),(1506,140203236540585),(1507,140203236565161),(1508,9445872506201682968733),(1509,193528878342238),(1510,6493974569610130817105),(1511,12544240884268098887705),(1512,3394583752915957219336),(1513,64079746868077093224218708),(1514,1261023840260128773),(1515,1585320401323122719),(1516,572010485097603134),(1517,9335025395928627847325),(1518,1585336894333083733),(1519,1585320401255964703),(1520,1261054626988498963),(1521,38386973864499874327928857),(1522,77078171589914098054824056),(1523,633902378470284645574051872888),(1524,1153060607593251003),(1525,136347965653055),(1526,1116962534630105183),(1527,9445872513899875115196),(1528,1148548762098712766),(1529,8117540287063797440645),(1530,572010484359102495),(1531,1022438075987951764),(1532,62870636594536924620849285),(1533,1144034165945630846),(1534,119996218156275477900419097),(1535,153934379556886),(1536,1585335794821406800),(1537,208924121587772),(1538,990910679573217301),(1539,208915598762076),(1540,208915598639163),(1541,1720444884831576111),(1542,9335065929974743187652),(1543,1720444882952527919),(1544,1261055726500126728),(1545,140204713033950),(1546,140204712902846),(1547,8707903660213745164501),(1548,14020966716625669029933),(1549,1261054627659587589),(1550,66522131365896),(1551,1153061707843240112),(1552,214020291254243630300654520572190951052600703864324100),(1553,119687567288490562035482690),(1554,168797668150216573936684183442075429158916),(1555,193520556818509),(1556,210015244607582),(1557,210015244501051),(1558,10551960975468025602070),(1559,990910129817288852),(1560,63473212927221098099327446318045315116),(1561,9445872513898264363165),(1562,14094897809210108289103),(1563,14020088513049668231213),(1564,175930384293947),(1565,108312969494662),(1566,175930249535519),(1567,1819512527466668073),(1568,12544200348022960955469),(1569,1148555359436914878),(1570,169876224393236),(1571,76170185763930494244798588),(1572,8117535783463230546077),(1573,1720480069539807326),(1574,1783486482179801134),(1575,175925082054687),(1576,1819524075560099884),(1577,1153061709319774415),(1578,1153061709319471277),(1579,9408979016955356160162),(1580,140204712886460),(1581,269902968788186869195566759980),(1582,1837529677708247086),(1583,194065480204296),(1584,140203236540582),(1585,56826646987983072070380302455355416580),(1586,175930383663151),(1587,15503999151),(1588,140204712566957),(1589,981902380337037398),(1590,1445725307562344510),(1591,314468810091802611547632033836),(1592,1711471770773463132),(1593,136354743648297),(1594,4686035998008270356540),(1595,74961592143371466978656376),(1596,76473819410087179642486934),(1597,999917329072046230),(1598,572024229194088508),(1599,4686022485557973049373),(1600,140753326710833),(1601,2251609936497483573855380341899308),(1602,279256163923705876),(1603,1589840494832894014),(1604,9335169515514481582200),(1605,626468995135826796303411855517),(1606,2150175605558518084890695901233196),(1607,1153060608197230779),(1608,139104932782293),(1609,2089209),(1610,1144052852139499615),(1611,127006881996969),(1612,4686035998008135876639),(1613,977398225181523992),(1614,8634103167071704154309),(1615,140204444410069),(1616,138004683088038),(1617,1148554809681100897),(1618,122408425186410819356295234),(1619,1121517267924459668),(1620,1148557009912430780),(1621,139100368904213),(1622,9408965499558397796542),(1623,1585335794821480533),(1624,1585335794821480477),(1625,12617949347),(1626,3579091732646768836616),(1627,959366236432547868),(1628,96768365895815),(1629,38386973864499872247554073),(1630,1589821251701587988),(1631,3579091739247865643028),(1632,3800466176179530096665),(1633,1121515609998917656),(1634,69823657410009289765077124),(1635,1720444885033402462),(1636,66498484090639526938181777),(1637,1153061709319676109),(1638,70730019575680607756501149),(1639,572017632325533727),(1640,175925014814737),(1641,12544348966810663755801),(1642,66526963810396),(1643,66526963794000),(1644,127004935749768),(1645,130307430326404),(1646,1585320400517718047),(1647,1148538315999994054),(1648,2302073),(1649,3407993),(1650,9150292209824074612856),(1651,38884482953724090928020864300525830295),(1652,14966907031),(1653,193520556818449),(1654,139104932864216),(1655,1139548160517742812),(1656,139104932864153),(1657,9335065929974743072916),(1658,1153060609606852828),(1659,4665489063924366846413394807013524),(1660,1153047412648550576),(1661,972875386315767943),(1662,1540298698834763798),(1663,3579091739247999860758),(1664,3800466180031243804754),(1665,175930383761439),(1666,999917878962176153),(1667,4612122919274464043068),(1668,972895727280791687),(1669,3579082729299630088214),(1670,126458804101254),(1671,69521204589670402033369222),(1672,74962182506710528240590968),(1673,126455112474664),(1674,8153897781426362400790),(1675,972865490711117959),(1676,37782510954696409709248534),(1677,8412530547011919970436),(1678,990912328840544404),(1679,130857387729065),(1680,125909249466541),(1681,1860038328989687830),(1682,6198813158030546354216),(1683,1121527164602957921),(1684,1585320400987488287),(1685,129757876101284),(1686,1134986279256858705),(1687,66522131382292),(1688,37782732329137192617812028),(1689,129757876101316),(1690,972895731307823254),(1691,6678478045741919027240),(1692,7859128219301800099880),(1693,127008962560135),(1694,1540287703718486038),(1695,1121527164602982497),(1696,12617996332616565121031),(1697,77380661348778229594685602),(1698,9445872506202488479932),(1699,1031423832416821381),(1700,972895731307823239),(1701,563003285842878486),(1702,1711543788650594349),(1703,572025880273862718),(1704,76775497444674020832575662),(1705,1126026915805282482),(1706,990910679573217413),(1707,3394583752915957235732),(1708,544986138151632964),(1709,887312492832915590),(1710,1261037034668236822),(1711,66498779337639292866560134),(1712,1139536614907412668),(1713,1139536614974202029),(1714,12987079838376353505309),(1715,544759510679549845812714553484),(1716,130855843766437),(1717,139104932864215),(1718,9335065933273747423377),(1719,1031427681311695017),(1720,544983389372465174),(1721,140204712960220),(1722,1031427680908943508),(1723,1153061709118496990),(1724,175930249560117),(1725,5192923327529963504891684208263325),(1726,1153061707440578750),(1727,127005338443912),(1728,1387155418031472669),(1729,8449559153044570308740),(1730,1008926177124515936),(1731,9335178530960543547549),(1732,262470492037476332790507159556),(1733,1148557009039925461),(1734,3210102802479491235860),(1735,972895731106570390),(1736,122060287959187),(1737,972894631594926228),(1738,136903694204995),(1739,92919739514929),(1740,127005539770518),(1741,999917878962176135),(1742,1121518367436087431),(1743,77380587462708999729946756),(1744,16711950551),(1745,8449626715836684468356),(1746,96768366002309),(1747,1148554809681158241),(1748,1153060608667254963),(1749,139104127328388),(1750,153933305790481),(1751,9335025395928627650713),(1752,1139528917520195737),(1753,71939720383737310022566057),(1754,1130525566757953671),(1755,77380587633858428141805723),(1756,1040457422433755271),(1757,3468379745756301697044),(1758,968373436022988947),(1759,77380661308244735987212496),(1760,990910679572709523),(1761,9445804952206936891567),(1762,8302007728900203028615),(1763,127008962543780),(1764,9408852908469007302810),(1765,1153061706366836926),(1766,103915929854108),(1767,9187491980684071469264),(1768,999919528296767623),(1769,1711436585126035509),(1770,1040455773166313607),(1771,959366238378950809),(1772,4685968444013859700798),(1773,7563957791726800871560),(1774,140753327743152),(1775,1153051260871901359),(1776,21476401212),(1777,175934679261237),(1778,1153061706299728048),(1779,119687567288493311217205314),(1780,1585320401323089951),(1781,69521425955105635693084806),(1782,999919528296767638),(1783,140203236311206),(1784,972885831676248197),(1785,8633932004994613264534),(1786,11141300371),(1787,8707894651362471149736),(1788,71335072983966311997833381),(1789,175926021627933),(1790,8707894651363075195048),(1791,9335174023513095176360),(1792,127008962560169),(1793,117110136406173),(1794,4686036005155297280085),(1795,2150158272886700103058918511525892),(1796,15385147560759206117436),(1797,981897982155882520),(1798,77380661434355422365843618),(1799,633901773896631326170330546338),(1800,14020088513049064284205),(1801,1013431976379072665),(1802,15385147558008279416877),(1803,193528073035870),(1804,12617996332616565121049),(1805,130306356584580),(1806,12618144951404268347417),(1807,14093884498193632993367),(1808,193520556802065),(1809,8523413693230698774662),(1810,761196308224704647),(1811,117661570228361),(1812,118209446723737),(1813,972865490711109768),(1814,6235720159176139391109),(1815,519972560685230346670207241320874834755615),(1816,75264118773202451481403598),(1817,7969952794534355206277),(1818,103370500236973927715029079),(1819,129757741858853),(1820,15385134050510213890067),(1821,6936696433977169444957),(1822,77379554490085665703985309),(1823,972895727750684808),(1824,66498963746517840032841861),(1825,2251609936497372893390938420232236),(1826,116561924366473),(1827,3468379745757778141209),(1828,11363464594523139940357),(1829,17614238560735380151424580822902341649),(1830,2535563670948496279326199804018734),(1831,1842030525804879918),(1832,2150175606465360032561456914800686),(1833,97867675459607),(1834,3468379737509964488712),(1835,126457663250599),(1836,68727597342768),(1837,1387199398966370354),(1838,12545173132139743846429),(1839,1711437685778645052),(1840,959370086871089305),(1841,15976758422209103831069),(1844,1860043276791988246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730722,get4 s2730722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cda11cc0f70e7d 0x2a4243dc1150206 0xf9c66349018cfe 0x54a485c51508be) (w 0x205a732c12d00c6 0x89440b4e678256 0x39b62d986469cd7 0x39be32d86270cc1)) (q (w 0x54a620cc410a7d 0x29ca738c6a1008a 0x2062739c59f0b4a 0x74415a4e7581de) (w 0xbfc73641d185ee 0x39de61f83369cdb 0x33d273cc10b13c9 0xdc46c44e7b8c6a))) (q (q (w 0x1a843ec4e7d86b6 0x2df61178b7c9cff 0xb2a740c2050b09 0xb32625c6271896) (w 0x168c3c04e83853a 0xbdc15a45a38b4a 0x18c419447818396 0x3a1631783a28653)) (q (w 0x3a1e31882d50cc9 0x2a2744c5d71739 0x12ec39740a98e16 0x16e42b94e8b8996) (w 0x16b617985ac9d1b 0x3a3e18f832315a1 0x22644468d73112d 0xbac11a8bae9d23)))) (q (q (q (w 0x39f211ac5b91366 0xb2273ec35706ee 0x1a82749c1c50386 0x15746304e958532) (w 0x3a6609d87529d2f 0x8ea74dc60b0ad5 0x8bc354423b845e 0x291e1178a468d53)) (q (w 0x274a184c22f0611 0x8bc39e49d3845e 0x29261178a488e7b 0x2e1a5bbc22f16ed) (w 0x8bc41f4b87845e 0x2ef61178bbc907f 0x52007c22f001d 0x8bc00c4015845e))) (q (q (w 0x315e1178c568033 0x333264ec22f1939 0x8bc6734ccd845e 0x350e1178d4299cf) (w 0x3832707c22f1c1d 0x8bc6bd4e0d845e 0x322e1178c8a9af7 0x37ca3fec22f0ff9)) (q (w 0x8bc33c4df3845e 0x36ce1178db28cf3 0x2972563c22f158d 0x8bc63c4a5d845e) (w 0xb405d8132845f 0x219c74b885298f3 0x1e0a74ec1c3109e 0x643a94e9f801e))))) (q (q (q (q (w 0x6400a87669d43 0x26245444ea3801e 0x6400a8e9e9d4b 0x76c2de856c9d3f) (w 0x7140e082be9d4f 0x3aae2de85729d53 0x6439a4ead83b6 0x39d43e74eaf801e)) (q (w 0x3ac630282ac9ceb 0x3a8600780151d41 0x3ace17682f70de5 0x222a75ac3010fed) (w 0x192275bc7e101de 0x177c5244eb99d62 0x3af61bb84629d77 0x1fc275fc0ef0fc5))) (q (q (w 0xbdc4dc49f393e6 0x3b0e14882189d83 0xb32762c1df1b8d 0x25f2551c1c31546) (w 0x54a4bec67f148e 0xcc4707406180c2 0x3b26095814e9d8f 0x1dea4e4c13b1391)) (q (w 0x8ea765c0fd0212 0x3572766c287051a 0xc2204d5d8256 0x3af60988ebc9d9f) (w 0x241a768c1df1589 0x3dc63c4ed39c02 0x2c4c1ff852c9dab 0x1cf452e452d9522)))) (q (q (q (w 0x27ee4fd8a6694bb 0x3c00c80150035 0x7140e182cc9daf 0x40c08a87689db3) (w 0x1a146bb4edb8f9a 0x3b7e1528d989dbb 0x17e2770c23f0681 0x3aba771c5d7051a)) (q (w 0xa746cc4eaf802a 0x243c1ef83a29dcb 0x3b429e8bdd184e 0xb22773c3470a0a) (w 0xd6c7034ee983fe 0x3bae28c88169c0f 0x1a82776cba3102d 0x2062777c0dd01da))) (q (q (w 0x10442a94ef1844a 0xce277ac68b1de7 0x1cfc7454ef79816 0x10f477cc0e301ee) (w 0x36644294efb8882 0x16e474d4efd838a 0x388c2c24eff99ea 0x203407487ea9c47)) (q (w 0x3c0e283882a9e03 0x264c4958ee708bd 0x2e1a773c41f0f66 0x4ac5c64b878f3e) (w 0x3c1e28c882a9e0b 0x107c6b284c31979 0xaf45248a5a997b 0xe2e344838a9e13)))))) (q (q (q (q (q (w 0x8ec1468e270431 0x252c3d4827507f6 0xb341518613059e 0x1d263a48ba29e17) (w 0x2bba786c23d1371 0x176c2c14f0f83b6 0x3c4e26c87969e23 0x3c5614381f90431)) (q (w 0x35fc78bc58d1205 0x176c53f8db29e33 0x3c6403d858d1206 0x1174524830b050e) (w 0x17842fe4a7f90be 0x292432982871e33 0x3c7603d88b89e37 0x33d253fc68b14fd))) (q (q (w 0x171c11d4f1f8d16 0x2bbe577823a9e43 0x2bba791c3d306d1 0x99c5248d6f16d2) (w 0x15b2577c2170436 0x262c5444d6f9c36 0x3c962618d651317 0x3c9e4038cbd11cd)) (q (w 0x27d60ef89f515dd 0x15bc2b6803b1c35 0x386e192892895df 0xb0c14f81d70475) (w 0x3cae1848f29857a 0x62796c4c11601 0x20aa797c4d909d2 0x39a43604f318256)))) (q (q (q (w 0x3c6e2088f1a9e67 0x26245ac831114fd 0x20ac28c892b0e8a 0x1ec1a94a7f883e) (w 0x1e1c4fa8acf0102 0x178c41a49f583be 0x2d662748f12906b 0x3c4e29085270f2d)) (q (w 0x3bda79ac1ff1e15 0x2e8c3e74ef7864a 0x3ce61b7845e9e6f 0xaba79dc5cb0b0d) (w 0x7fc7114f3d92aa 0x3d066f082ca9e7f 0x208a7a1c1ff1e2d 0x2d1c1a74f459e0a))) (q (q (w 0x3d2607a8cbc9e8f 0x3d2e3628dbb1059 0x3d3626584bb1371 0x16da7a7c2a51171) (w 0x39f477d48b19162 0x262451c845f06e2 0x4c43d587ad0976 0x2e8c28c873b025e)) (q (w 0x1cfc7474efb971a 0x3d4e20a85569ea3 0x274a7aac5210f2d 0x3d2c4774f57865e) (w 0x7040e182129e97 0xdf41bc8d889eb3 0x38b47a78d9886fb 0x38b61b78f3a9b13))))) (q (q (q (q (w 0x1db40d4840f0f8d 0x3cd40918137144a 0x39ba79dc85f08ba 0x12cc25f87af1692) (w 0xdd448d8a610f66 0x2f642dc8f3b1206 0xc9c17582f705da 0x117424788b70376)) (q (w 0x1414535880d086e 0x30c2535c8ed083e 0x69c33383e504ca 0x1d2c3d986db0f5e) (w 0x1db4685892b0776 0xc9c5ec8505083e 0xa2c142823a87cb 0x21960778864850b))) (q (q (w 0x3cee26b84e70f2d 0x33a46d285ed0b0d 0x217c6c48d7b0f3e 0x36643098b9e9b13) (w 0xdd41678903063a 0x258422f8f4306de 0xd642208739127a 0xf925cfc917083e)) (q (w 0x20ac1f2c1bb05ee 0x4dc2478a249e87 0x123e299845d086e 0x5dc38b86d90349) (w 0x1b340508cd1144b 0x2f6434f873f0de6 0xc9c09882f705da 0x6a43e3882b0376)))) (q (q (q (w 0x245c7a4880d116e 0x25f2366c0f701c6 0x182c567497d89d6 0x76c1174f4f9e3e) (w 0x8be2dc8cef1e9e 0x377a366c6cd10a9 0x21561868a471d9a 0x21546478ecd1bb9)) (q (w 0x14646dd48558b72 0x104420a87fc991f 0x3d3c3dc8eff0c6e 0x141c43247b99e3e) (w 0x25fc48d47fd8256 0x25fe523865890cb 0x154a6ddc1c1159d 0x14d26eec3f907e2))) (q (q (w 0xffc548498b9316 0xad2548c6350ce6 0xd147034f5b85d6 0x3d762e58d269c0f) (w 0x19627afc6ab0569 0x12943cb4f618c6e 0x3d9610288b89ec7 0x2392507c403141d)) (q (w 0x213a7b3c8730b32 0x71c4198599159e 0x56c79a4f698382 0x3dae7ac81ff0432) (w 0x160a4e5c9cb11f9 0x16643f14f6d8bca 0x3dc62cc88689edf 0xf343004f73911a))))))) (q (q (q (q (q (q (w 0x13d62dc89b309ea 0x2d8c259860b0d2d 0x23e234bc5b91366 0x2d744954f758ae6) (w 0x2b4c15a4b5d8c36 0x8d6259823495a7 0x3b3417082df0591 0x3b8e2e08ee285c3)) (q (w 0x3db611d8ac71ed9 0x20aa7bbc5bf0c01 0x17645fd4f79991e 0x170411d4f7b8bae) (w 0x18e4633865d1efb 0x17e27bfc6590c16 0x20aa7c0c5c1049a 0x3e161758f838376))) (q (q (w 0x333c51e82651449 0x1c61f86f30d9e 0xbb45ec81310d3e 0xc9c0dd83e505ee) (w 0x38c07b8f490a0a 0x99c2fc40079056 0x2fea1f2cf1104cb 0x177c70646cf8b7e)) (q (w 0x992512ca47062a 0x6ec413426584e2 0x3e1e4f48af284e3 0x1cf42ee8f630ce9) (w 0x19642e085bf1c1a 0x19f431a885f1346 0x157442e8d329ec7 0x3e26128856c90bb)))) (q (q (q (w 0x39ee73d8c531e75 0x3e2e6fb824b0ad9 0x28947c6cf83122d 0x18dc26f865a9f1f) (w 0x19841908b489f23 0x3dec6934f938cca 0x3e5e633823a9f2b 0x205a7ccc60b0c72)) (q (w 0x3e763658f9b9d92 0x94401e8d9f09e9 0x37dc2b5856d1f16 0x2a5227ac5b90aba) (w 0x12cc48b8007800e 0x22dc48489b31346 0x23b42cd88f90b72 0x203254ac90306ea))) (q (q (w 0x1d144c48a671f1e 0x217c20f8f031236 0x2a54175890311da 0x10dc2cd88f909ea) (w 0x13d6578889510fa 0x38c1bb83711cfd 0x110421e872701ee 0x1eac3d689891472)) (q (w 0x13cc2fd85cb1cde 0xd5401e83690796 0x15ac2b68f8b062a 0x107c21b855d1bee) (w 0x1a54ac5050b72 0x1e45b89090966 0x196c3138a271055 0x1ebc1ba85b9000e))))) (q (q (q (q (w 0x2a54481891b0f66 0x166c47c8f49101a 0x242445b889510fa 0x13d433e89170a0a) (w 0x3e1420f8af111da 0x23b427a867d122e 0xad2003caf1112a 0x10fc3a086ab1c6e)) (q (w 0x13ac40680f505f2 0x2d8c4d9860b0966 0x166c47c85b9083e 0x182c6fb44f58d16) (w 0x16e4275831519ea 0x13d4345859b11f2 0x2bc444a887d000e 0x367e2ca8902952b))) (q (q (w 0x193442281c91a56 0x166c47c85b9083e 0xc5a326c4f50d16 0x33d430586391f12) (w 0x166c47c85b90c9a 0x203407a84f50d16 0x21f40038a95112a 0x1794523400795e2)) (q (w 0x179470644f59c1a 0x211618a84f48c9b 0x3c8254ac507102d 0x107c65f4e378c72) (w 0x171427986549cff 0x3d263858c509e43 0x32d24d6c9ad0559 0xa5c4dc4f8580ea)))) (q (q (q (w 0x12340d585569f13 0x196471b865c9f1f 0xb7c18b4e37948e 0x3e862758e369f3f) (w 0xab22f2c5e50d25 0x4243bf4fa38396 0x3e1e7c38a6e8eff 0x383c33a8a911ea9)) (q (w 0x26a432a8dcd0b8a 0x3d5633f863510be 0x34e06984ad0869 0x1d1a256c52914ad) (w 0xa7407d474788fe 0x295e23d8aea81f7 0x1dda575c67f18a5 0x71c6dd47778d16))) (q (q (w 0x2dbe2128b6e98a7 0x4ca6ddc47d1c61 0x7145514133805a 0x38c60778ed49547) (w 0x3ca276acea91e55 0x19f45124cb39966 0x253e266894e944b 0xdf273ec3471cf9)) (q (w 0x183c625437d868e 0x3c267548f089897 0x2c6278dc68b1e35 0xc4c4df4b199852) (w 0x357c0048cda9e53 0x196c30a84590ad2 0xb0c27882bd0c1e 0x2cba2b4c3130232)))))) (q (q (q (q (q (w 0x1fcc4094d5f8d12 0x204e0958d0a8fe7 0x1f8a795cb471a75 0x16343f14fa58b36) (w 0x18e47be4fa78fca 0x3df652386590cba 0x187a7d4c3690ae5 0x1cc0aa4fab8d12)) (q (w 0x3ebe14386009f5b 0x2bc43f58f79122d 0x3ec630782d09ef3 0x1794476897d1ea9) (w 0x277447c89030ffa 0x262449e84b31722 0x245c36186c11602 0x20ac647812b1d92))) (q (q (w 0x22543f5885f083e 0x215464445e595e2 0x1ff642f8d730cfa 0x2e7c39c81231a45) (w 0x1c42ac41f1722 0x2bc441589170a32 0x1c53585e4973f 0x20ac48b8b9f11f2)) (q (w 0x244a535caf1112a 0x347c7008f3507f6 0x12cc1aa8efe9227 0x1d144c4843f0882) (w 0x1a2c48989031236 0x146442f841f08ba 0x245c5cf88f9000e 0x29ae5358af11056)))) (q (q (q (w 0x2e7e42f8a251ec5 0x1d7452e8a0f0a6d 0x299c5a189890246 0x107c5cf880d0986) (w 0x23b4283889510be 0x19f40038af11056 0x3d5c6884a0f94d6 0x175c0df879f1b4a)) (q (w 0x16344818f3503fe 0x19fc42f8e7b11f2 0x17945358a0f1687 0x1796578845d000e) (w 0x12cc1aa8e9b0cb5 0x39e465e880c941f 0x3de457889170bca 0x21f2535caf111da))) (q (q (w 0x3c1c42a4b9f9536 0x1faa42acaf1122e 0x3fc7b24c8f973e 0x29245bf82cd15c2) (w 0x246c091890316f2 0x3c1c14e885f08c2 0x1b2c49e8855191e 0x107c5c887410e72)) (q (w 0x215657889170bca 0x2d8c15d81e516f9 0x2de452442bb853a 0x3ec3cf82bb1723) (w 0x1a2c42a88f91ef2 0x29ac57885e510be 0x32cc78a88b88577 0x21561898927137e))))) (q (q (q (q (w 0x21342fb85db1491 0x15ac0f38369082a 0x16e4345855d1a56 0x3d8c75d8e0c937f) (w 0x29ae634867d10be 0xaee57885e50576 0xcea2f2cbef1345 0x2d843334bef9f0e)) (q (w 0x23f42c6890696c3 0x34462c688fc991f 0xc1a691c58d10e9 0xcec13c827d1d0e) (w 0x30fc1054e7b867e 0x1ebc5f58e7a8417 0x3bc0748ee70e3a 0x242415d86430fd6))) (q (q (w 0x39da73dc50510fa 0x4cc34f83270652 0x33fc38f89610092 0xbac3b2875b153e) (w 0x3cc0708d650986 0x39e414e880d057a 0x242415d80d7083e 0x1c0a38505116e)) (q (w 0x21f447689171cf6 0x163440340e195e2 0x23ca099c80501e7 0x14e41ba875d1d4a) (w 0x1a54fc41f14c2 0x107c6854d6594d6 0x39ee409882a9cef 0x3865788d6501c1)))) (q (q (q (w 0x35960df826d1d2d 0xa7407d8ae5170d 0x1f40b24b8790be 0x1f5407487f680fb) (w 0x3a6e13485fe9d0f 0x18742a085431c1e 0x1a246bb81bf0bae 0x3d440345418c6a)) (q (w 0x166c43e4ea5911e 0x3c1e5788ebb91f2 0x20ac5c5c12b1715 0x10dc4df8d9e9e2b) (w 0x3c1c43e885f01c2 0x2a7a003c00715e2 0x38628281330986 0x1b32099c58d11c9))) (q (q (w 0x35c21b845d0246 0x141407787eb1212 0x245c7a188ed122e 0x35c4f28f008d9b) (w 0x1b324dfcaf10576 0x1b3647688b71212 0x3cd45de815b091d 0x1fac476885f08ba)) (q (w 0x23e42c6890301de 0x3d440686cd0ffa 0x56e57880070576 0x215479489271e39) (w 0x3c94406448f8626 0x26fc4fa88f9091e 0x1c15d80d7083e 0x2bc40ad889511da)))))))) (q (q (q (q (q (q (q (w 0x123c5358916891f 0x56e578815b112a 0x36246d285f50aa5 0x35ec79a81ff0f3e) (w 0x1a2c27581ab10be 0x3d3c01e879e891f 0x163447c822f1dfe 0x217c712848f1206)) (q (w 0x117434581ab09d6 0x1c0ad80f5101a 0xaec07787eb01ae 0x123e578889515e2) (w 0x17d62478cab0575 0x245c53f81231dc9 0x163448183590d16 0x1c4fa88f902b6))) (q (q (w 0x123c15d85f51e02 0x1c22e8b4315e2 0x2bc42fa8f0102b6 0x166441240078576) (w 0x162c43b415b902e 0x10fa15dc7d110ea 0x262420f89ff141e 0x123e003861b0f16)) (q (w 0x21d22facf6f0fa9 0x1c366c59d0b2e 0x17047c086568fa3 0x19f40df85d70e7a) (w 0x167444047fd8c6a 0x2c62493c00710ab 0x14143938e6f07ce 0x26fe32d8627083e)))) (q (q (q (w 0x16e432d84b31ab1 0x29ae1e58368941f 0x27ee20f89fb0c35 0x29fe27d8f390b01) (w 0x249a54fc2251049 0x15742dc8f8b1142 0x3e645074b438fa2 0x15ac1aa8d631492)) (q (w 0x2ef62ae8c670b72 0x249e493867d1685 0x2924132c2651e21 0x2d0e2dc855d0d2e) (w 0x2152655c59d10e5 0x1e2c4c48b430cfa 0x3da420f89270c36 0x1c41887d1000e))) (q (q (w 0x9444df8caa924f 0x1e244b0893d047a 0x10f42598d2b0aea 0x16e42ae856b06aa) (w 0x1e2c4c4841f0fa2 0x249e00389270c36 0x1c7b48bbd0fa1 0x15744938df7083e)) (q (w 0xb2a493c7d10b72 0x249c41849bf8c26 0x37e46954927800e 0x16e44188bbd8aba) (w 0x36245a188309b13 0x186c3c589890d2e 0x107c3e889270d16 0x117a34bc0071ed2))))) (q (q (q (q (w 0x1f46193851916c2 0x1cf2493c0ef029d 0x2d0e33e81bf1dc6 0x19f42eb8a7f1aed) (w 0x24f420f88b50c6a 0x29fe003861b0f12 0x383c259838d0879 0x13ec22f836f192e)) (q (w 0x22d433e81bf1aee 0x107c53f860b038e 0x24f43c589890d2e 0x29fe003861b0f12) (w 0x2d0e5a181c71789 0x2d8647e858b120d 0x1a4d5c9ab11cd 0x16444794df98b2e))) (q (q (w 0x1c780cdf91dc7 0xc743334a7f94fe 0x161c30985cb05a2 0x11841b781230b0a) (w 0x141449e89610e4e 0x165c3c488e51e0f 0x1a5c20f81ff0c36 0x3cd278ec00714fe)) (q (w 0x1e2449e84610246 0x213c412861b0a32 0x1a5c20f845d1bf2 0x1c780800714fe) (w 0x27ec52388109bf3 0x319c7cc88f1141e 0x3c3c629841f178e 0x15742b583550d2e)))) (q (q (q (w 0x2282507c0070b72 0x34ac33e8e97041a 0x283c44c420d8b72 0x83634b8df9041a) (w 0x7fc78387d11045 0x186c3c48961127a 0x157434b820d083e 0x35ea106c0071bf2)) (q (w 0x1a2c62985b909d6 0x1ee427383689143 0x784106868b1142 0x10dc2ae8d2b0ad6) (w 0x8366fc85b90d2e 0x283e4ff839902a9 0x1c6bdc591120d 0x37a43f84f01841a))) (q (q (w 0x268c5128f258966 0x264c780867d1ae6 0x16e44fd861b0f22 0x27ee0038df918a6) (w 0x27ec780c59111cd 0x18024fdc007041a 0x1e4413b89931516 0x12cc175861b13f2)) (q (w 0x3a44445867d1346 0x1c32189fb1132 0x27ee6fc85b90ac2 0x124718838d0881) (w 0x2a2c1c88d289517 0x107c282872708c2 0x1e2449e878b1312 0x1c30d87911326)))))) (q (q (q (q (q (w 0x38c60e48e8c9517 0x11041758355056a 0x1aac2dc841f091e 0x186c3c589890f26) (w 0x15dc22f448f800e 0x208c19385190cce 0x24f420f8a8b11ce 0x1c30d878912c2)) (q (w 0x199a545c9fb041a 0x258439385771622 0x107c30d8789127a 0x223c4fd888b0a0a) (w 0x27ee5458007041a 0x3bfc71281371875 0x13ac0d58f4f045e 0x1a2c6298ea50fca))) (q (q (w 0x123c077859101ae 0x8346fc8697000e 0x1644447422f93f6 0x1c106822f091f) (w 0x1f8c2c587e4841b 0x27ee2cb88e4845f 0x24f40aa838f0e4d 0x27fc3c987890d96)) (q (w 0x20121c7c41f0c36 0x8bc73c8f270b16 0x1c4d58cbd071e 0x35c4f280e0845f) (w 0x26ac53f820d045e 0x2de2003c0071e3a 0x292401d811f018a 0x3a34768883d0626)))) (q (q (q (w 0x1c4fa81df18a6 0x1e1068697086e 0x3865248be90475 0x8be427858b10a5) (w 0x3b8a1c7c5970e6d 0x3184433483d8b2e 0x1f8a4f2c1c3038e 0x389c6d949f58b2e)) (q (w 0x29fe11985db1afe 0xd4a545c597109d 0x2fa600a8019001e 0x139c3058b631e36) (w 0x314c7a78acf09ae 0x1c3458df903be 0x1962003c697041a 0xa8c7b6420d8c16))) (q (q (w 0x7fc39e82c90c26 0xcec729814e8d2f 0x37e617c8f8298c3 0x254a712cbeb17dd) (w 0x20ac713cec90256 0x3a4630f88ce9d1b 0xe541cd86e70e4d 0xe4429e46e78a0a)) (q (w 0x24f43b287271d4b 0x1b9c0aa86c10d96 0x24f457d46e78a0a 0xc7438082d106de) (w 0x2fbc15786130b0e 0xbac63385db0406 0x2bee2788f7f1efa 0x1aac0aa8969155d))))) (q (q (q (q (w 0x30d45194aaf8d96 0x30a4519c92f0cc2 0x2abc3b287b1184e 0x180c1a4842515f6) (w 0x15d454c86e70c0e 0x1ff456e8e910a0a 0x1a1c75d46e7800e 0x166c47246e78dce)) (q (w 0x27547ad4aaf90e6 0x23e43618f7f039e 0x2cbc5cf84e310fa 0x2cbc4454aaf955e) (w 0x1c1c38aaf112a 0x1a1c34588ec870f 0x213a1c3c6e7070e 0xe1e1c388330b36))) (q (q (w 0xe1e1c38fa50fa9 0xac2373c953029d 0x2abe14c8127188a 0x1b9a56ecc351631) (w 0x205a373c427024e 0x24c40a74afb864e 0xad40e987949263 0x4b423041d183a2)) (q (w 0x37fc60b8490973f 0x3d2260bca2d0b72 0x3e143338c27080a 0x1b044b085051606) (w 0x1d40aa86cb0eca 0x305c597885c988b 0x217634385b91bfe 0x3e1260bc38708ba)))) (q (q (q (w 0x245c2828c4510a2 0x15742dc87fd1f16 0x1e0442f88b71212 0x1d40aa86c313aa) (w 0x16e45de8d6090a3 0x214447684e3188b 0xe1c60b8007119e 0x136c2768eae90a3)) (q (w 0x214442e887c982f 0x2252428c38708ba 0xe1c22e885110ba 0x214442e87ea90a3) (w 0x53a1c3c45d070e 0x4ac29e88519242 0x176c2ff485d8a0e 0x3a4601c845a9243))) (q (q (w 0x312a75dc007103d 0x1b2c54d4c4b8a0a 0x34ba771c61b0f26 0x3c7640c8f1b8256) (w 0x1fd631a87f512b5 0x3b8c30d8f9d0f25 0x1094393495b870e 0x10141c98c631dc7)) (q (w 0x3c6c75d439380da 0xabc18e87029e37 0x73c3f147038676 0xbac12882b51a56) (w 0x30c2793c5c10cb6 0x2804333827907c6 0x3c9c354831d067e 0x14e429e8c270966))))))) (q (q (q (q (q (q (w 0xb43f785051896 0x1fd2625c7810fce 0x35dc39e84fb1796 0x1f325e5c635037e) (w 0x1f4c5e54c339866 0x1f546258bcb8cfa 0x24bc1f38e429897 0x118423283c1084a)) (q (w 0x390e2828c2b184e 0xb47218bcb0fdd 0x1e0462581230fce 0x1e4c355871f0fae) (w 0x264c3c48961127a 0x2f2e3ea861b0f22 0x2f2a625c9b30be9 0x23c25e5c38712b6))) (q (q (w 0x312a721c68b0cfa 0x48c38182eb0d16 0x1c3ee84e30fae 0x186c3c986ab0e3e) (w 0xe1c4ad8bcb0fc2 0x312e51387ce8e07 0xad40e78c450fc5 0x1aac00387dd09c6)) (q (w 0x2f2c3f0861b0f26 0x256c3ea87d7070e 0x289c28c8cfc9e4f 0x26a43f787cf19fb) (w 0x138c3818f2705d6 0x258449e80070fba 0x2f2c3f0861b0f12 0x233a1c3c38712b6)))) (q (q (q (w 0x1c0e003845d143e 0x7fc2ba8efd1e15 0x2f2e22e812312b7 0x158a77ec61f1e05) (w 0x141477e882b0c86 0x1b2c3b285391bd2 0x2f2e2598bcb029e 0x3bf679f80590f51)) (q (w 0x84c6d2825503e1 0x3c9c13b8b0c9e4f 0x157432d82c9063a 0x48c77e860b0c26) (w 0x2c360ff845d12b6 0x2c32113c2270e21 0x1e5a388c3871796 0x3a32586c4db09da))) (q (q (w 0x8ea5e5c2af0c0e 0xb2416f8e8d84d2 0x3bf41268613038e 0x3ce60ff895b0426) (w 0x1c4417582b50392 0x256a388c38708ba 0x1c1c364845d1566 0x3c9a388c3870e22)) (q (w 0x200c19f8d8704ee 0x321436482f90e3a 0x2cd40f88f39029e 0x1574164831d1672) (w 0x3bf4091860b0c26 0x23b442589f11e16 0x7fc22e87030e22 0x2bc444a4703870e))))) (q (q (q (q (w 0x172c1e047038e06 0x1d6c2c3893d12c2 0x1414377853d06de 0x27c670781be8e23) (w 0x2f2a559cfab1e61 0x2f2e0a786c313aa 0xbac785cd03122d 0x3c9e42f8f7f1686)) (q (w 0x26a43138a27122d 0x1c46784e30cb2 0x19d427d8bca9e73 0x321448b831d0c6a) (w 0x1c7479c82eb1a06 0x3b2436086c912c2 0x3eac44a8ab31056 0x2f2e1938bee9567))) (q (q (w 0x3b2471386330d81 0x245c41583270a32 0x1c0c7d58ab30cfe 0x30d41928ec08c67) (w 0x180c212892f055e 0x3c1c6158c270c0e 0x25843c986ab0a0a 0x186c3c889930f12)) (q (w 0x136c2768ed68e07 0x28bc4084ab389e2 0x30ae25984f11006 0x3dfc10680131e7d) (w 0xbe43c889931856 0x30ae5a1845d0c36 0x3dfc28284b319a9 0x3b0641b888b1132)))) (q (q (q (w 0x3186157829518c1 0x1e4c38f86cb0d56 0x7fc760861b1856 0x852615cf1b1686) (w 0x7241a0815504ee 0x1b2c3558215856a 0x7fc30d87930e3e 0x30ae61582eb1e3a)) (q (w 0x30a478383490e05 0x186c3c489610a0a 0x1b2c76481ff105e 0x3b24411861b0f26) (w 0x1c0e30d87930d96 0x1c0a630c2f918c1 0x109451947038cfa 0x1e244b08f070c06))) (q (q (w 0x14144da8c270c36 0x2244441888b1132 0x7fc2ba867d0e06 0x15740f08b268e07) (w 0x18cc3818c2a9467 0x252c71a4703870e 0x198418e85cb0b0e 0x14147838603125e)) (q (w 0x1ffa615c961127a 0xcca71ac4e309d6 0x18e47d8858304ea 0x38d40ff8659041a) (w 0x48c10a82eb0d16 0x1b2c6308007029e 0x186c3c986ab0e3e 0xd3c3d4421583fe)))))) (q (q (q (q (q (w 0x95c27a4ec186a6 0x19fc32a87f1102a 0x38d410a89a90c6a 0x1b2c3558ec918c2) (w 0x1c30d87930e3e 0x248210acf1d03fe 0x1a2c7be82910832 0x25f43fa864c89eb)) (q (w 0x18ca4bec4e30cfe 0x8563818387042a 0x1bca319c299055d 0xdaa177c2ef05fa) (w 0x22843dc47038796 0xddc0e887e28f73 0x181c0e484631e9e 0xcec15782b5064a))) (q (q (w 0x1e2438f86ab127a 0x1f9c016861b0f26 0xbac00387dd09c6 0x138c3e9868b1efe) (w 0x8543eb80070fba 0x3c1e5a187ee9c6b 0x38d610a83871c6a 0x258415786051895)) (q (w 0xbac3c987890d56 0x1f4c3458f7f0c36 0x8543ee84e30fae 0xa8c1684c4b800e) (w 0x25f43fa83170e7a 0x312c3f7867f1352 0x1f4c2718e350246 0x1c3ee838703fe)))) (q (q (q (w 0x7fc615497d842a 0x38d614b82ae9897 0x186c3c48c4b1e0d 0x312c3c44f078fc2) (w 0x25f47834f1b8c36 0xb221c3c215070e 0x172c18e85890c26 0x11941e0892f06de)) (q (w 0x25f649e896108c2 0x8541c38af10fd5 0xbdc77082b4842b 0xbac17c8c32870f) (w 0x25fe278897e9867 0x4c770cecd0eed 0x11642ec8b17193a 0x18e431b85830b0a))) (q (q (w 0x3c1e271860b0c1a 0x146478ec8bd1055 0x1ee44124f398ac2 0x208c79c84e30a32) (w 0x8943f847b98a32 0xdbc6d94f39901a 0x258458284650b96 0x340a582c12b127a)) (q (w 0xc3478e8b050e2e 0x3c1c32c82eb062a 0x3ce4450845d09c6 0x85407380d703fe) (w 0x23b411288229143 0x1ee63dc88a1160b 0x56a450c1ad1ad9 0x20ac6b6c4e3188a))))) (q (q (q (q (w 0x641a64db38a32 0xd9c1b083b5002a 0x30444be86c09e0f 0x116278ec82b0256) (w 0x3c64e801906a2 0x3df264ec3b5002a 0x8946b64f438406 0x80c03a8f1c9adb)) (q (w 0x35b442f887d1efa 0x39c6d98f3909c6 0x1ee63dc8b05042a 0x35b64678225103d) (w 0x20aa3dcc0070f72 0x186c40684f11e4e 0x39c62587170f12 0x1fda6d9c7b9042a))) (q (q (w 0x70c7a14f1d8b3a 0x3c742788c2b1e4f 0x25f278ec61b0f12 0x3a6c1644f399e62) (w 0x1d6c29e84031296 0x3c9c7be85db1e72 0x3c7442f880d09e2 0x141410a80e71b66)) (q (w 0x1ee60038d6d0f72 0x36ce1a3834908bd 0xf0445283e71899 0x16416743e788ca) (w 0x1941bb8932989b 0x1ee43458b049d37 0x291c2f4865a960b 0x18343088f110b06)))) (q (q (q (w 0x3c7424a89ce9e3b 0x186c42f880d09e2 0x117462581ff0f12 0x273e07380d70a66) (w 0x1c4e78f1b119d 0x28041928778939f 0x101463184251606 0x36cc614853d184e)) (q (w 0x24f406d80eb0a0a 0x1e444c9878912c2 0x254c60847798c36 0x1d420e882b0256) (w 0x14cc22e849508aa 0x1de4406887d09e2 0x273c28280e701ae 0x1c3dc8b051ada))) (q (q (w 0x4b474d4779842a 0x254e77888948f73 0x98c49747798ef2 0xf9e1f383c108c2) (w 0x1de24e7ccfd1045 0xd24393477995e2 0x33f440f4b03868e 0x24f44b083e6960b)) (q (w 0xcec1908c3e87cf 0x19344bf4d6d8682 0x193631a84f10fea 0x3b5a4bfca0d0031) (w 0x35dc57585bf0a42 0x204440186351b16 0x13d43e54a0d9c86 0x219c03a80731102))))))))) (q (q (q (q (q (q (q (q (w 0x3bc6608882e89eb 0x13c427a87930d96 0x39c50689170c36 0x327227ac779042a) (w 0x2bac6b985bf0a42 0x13d431a8d8b1aee 0x28342788e4301ae 0x13d63bc821501ce)) (q (w 0x13d4425864d11e1 0x390c10a80e7141a 0x28944ec44f58ef2 0x2bac2908a77141b) (w 0x1ffc46286351aee 0x390c27a884311a6 0x8540738779000e 0x1141ef8c2489eb))) (q (q (w 0x37a40a9853d184e 0x20bc095893716de 0x117448888bf1572 0x19347928e0e808b) (w 0x19f40df83311546 0x190c22e80450c6a 0x85407580e70ef2 0x24f43c986cb09ea)) (q (w 0x186c3c889930f12 0x203433e864c808b 0x1de4022885f122e 0x3082022c21501ce) (w 0xcfc0a982d70082 0x69c5b7823d0676 0x207c39e812b0346 0x1c7c36586db127a)))) (q (q (q (w 0x1e4c3c4831d09f6 0x18d433e81bf1aee 0x233c42188d30c36 0x1c022889b1196) (w 0x36c07580e70ef2 0x2ce40f84041842a 0x380410c8cd90516 0x22043e5895b03fe)) (q (w 0x54c02f807500e6 0x1bbc3b2836f0d96 0x4ac22e8ab90a7a 0x176c5744045905e) (w 0x158c3e58f7d0512 0x190c0228403081e 0x219c0208d5f11e2 0x39c3bc881109e2))) (q (q (w 0x27943fe4045842a 0x2312022c779008a 0x1cf2144c8430a82 0x196426f852d0b82) (w 0xa2429988451952 0x19ec31a884308ba 0x234c10a80e70ffe 0x11400380410ef2)) (q (w 0x20dc3fe88988083 0xc5a020c7790082 0x1094230404585c6 0x3e2145c50f0513) (w 0xb5e01686910d6e 0xc5e39f81311149 0x30cc16b80290559 0x2bcc31380bb0262))))) (q (q (q (q (w 0x24f44b08a2719fa 0xc9c3c987890d56 0x1c3ee861b110a 0x1f3c34585190fae) (w 0x1fac3f782150fc2 0x1c3461142158082 0x1faa27acc270a7a 0x1e2462587d50b3a)) (q (w 0x85402087eb0c36 0x85657880410fde 0x10410a87d30ff9 0x14b65a9845e842b) (w 0x273a2a0c1371dbd 0x100402e464d8246 0x199a02ec3830b12 0x3b021c1c92f0a5a))) (q (q (w 0x10541da8015001e 0x138c2ab87570e4a 0x10062a0868b0912 0xc741758e931efd) (w 0x3dac13b8ba50682 0x14b634584e30802 0x10542c4c597115d 0x138c2ab87570e4a)) (q (w 0x205a348c68b0912 0x289a35bc7f7110a 0x19644f987798c4e 0x27e2422c2eb05f2) (w 0x1adc4228d030f6a 0x1e244b087930e3e 0x6bc0d589cb0c36 0x11742968c450d22)))) (q (q (q (w 0x1c7c34584e3042a 0x3daa296c61b0f26 0x7fc2008f7f05c2 0x3032170c68b09c6) (w 0x641da8351069a 0x1c9420a8015001e 0x122427185570eae 0x16a447c44018d16)) (q (w 0x189c1708f1f10fa 0x25844ea8a2715e6 0xbe419d87170e32 0x20ac40683270a32) (w 0x1174296885f122e 0x85420081ab09c6 0x193479a8caa8a5b 0x186c3c4893d12c2))) (q (q (w 0x3172326c45d1096 0x340c41146918dea 0x23c432688ec8f6b 0xb84434452d8a5a) (w 0x20dc22e8ba70502 0x100440c81af0f7a 0x22644458895042a 0x122c51642e18a5a)) (q (w 0xb8610a82e10a5b 0x7ca326c1231609 0x3114695856b09ce 0x16644b688c70aba) (w 0x11743268f3510de 0x24f446288430c86 0x233c30d878912c2 0x33c400382e111a6)))))) (q (q (q (q (q (w 0x85400382e1118a 0x1b0c4ea89688c9b 0x21160738d5d1c4e 0x3cf2457c3f9162d) (w 0x1b0c36089d5127a 0x16e45de496d829e 0x273e03987c69397 0x27ce2e0824d0bf9)) (q (w 0x39c4b643f387e6 0x2a8e303872694ef 0x2ba64178cc10fdd 0x39c569cad302a9) (w 0x18dc7834af385f2 0x290a582ccf51dfe 0xfce2ee8e0d07e6 0x30425a9c5211aed))) (q (q (w 0x377c11d4c2380ea 0x182c31c8f0f1d9a 0x1b3c6a24c338b72 0x27c2367c4e31352) (w 0x373445a883d0c6a 0x100439281ab0d9e 0x1b3e4fa84e30912 0x25b24f8c0731821)) (q (w 0x41c55a4c458256 0x10ac6e4817d0016 0x8cc3f98ccb0b12 0x22d4271895101c2) (w 0x317657588b4956b 0x33cc30a807106d5 0x138c24489710226 0x2c166198b0480e3)))) (q (q (q (w 0x112606c3511819 0x10ac6e489711b5e 0x11624484e31352 0x372c4a689711f3d) (w 0x1d5c2a681ab07ea 0x472619c5270912 0x73c5794c9d818a 0x33c61da83509953)) (q (w 0x38241ac5271069 0x146472a4cfd92a2 0x102c20283a29abb 0x14e42058de69b5f) (w 0x102c263853e9b93 0x377e13c833e9b97 0xaa46c44e27864a 0xae422c4d899366))) (q (q (w 0xf9441842b9975e 0x33f415c8f070bc2 0x182c2dc883310d2 0x26cc67a86370c1a) (w 0x164c4474e439b12 0x390c6c489b31396 0x33f42ec83e49b13 0xae47838f691062)) (q (w 0x182c30686371b12 0xf962dc8cf51366 0xbac1a08c810a7d 0x1e4c38f85b91903) (w 0x12cc30d87911326 0x268c4174d8987ca 0x264c6f485b91b12 0xf94259861b0f22))))) (q (q (q (q (w 0x186c3c88993145e 0x32ac36683e50966 0x28be6f4881687cb 0x36261758d03102d) (w 0x1bc41c98bd518c5 0x1e9c3868c270a7a 0x21ac22e867d1102 0x24f43c986cb10f2)) (q (w 0x1e444c9878912c2 0x229409783168727 0x1bfe37f84d2862f 0x2f523d3c06b121d) (w 0x1ac59248a580d6 0x24f4378853c97ab 0x264c3c486f192c2 0x28e43934e438f22))) (q (q (w 0x1c9e61a83df0f5a 0x390e2828e430c35 0x395617e827d0681 0x17526c1cd8308a5) (w 0x14e2131c66104c6 0x1fc22eac4fd0972 0x18346c347f1821a 0x2e42749c31317b6)) (q (w 0x26bc14e82bd0f32 0xd9c00386b710d2 0x3da4418855d0ad6 0x19f444086cd0b72) (w 0x1ade2ce853307ca 0x1e246c389610ef1 0x16e473c861b1396 0xf9433e8881102e)))) (q (q (q (w 0x1b3435b88310a66 0xe4c30d46b78b3a 0xf9435b87d50fee 0x8521c9c59d0a66) (w 0x117441884951d26 0x14cc2dc83930c32 0x199a1c9c6b70d9a 0xdd4769432b8656)) (q (w 0x36c35043e586de 0x2c9434f46b781d6 0x2e4610a87e48ef3 0x320270bc9931c2d) (w 0x16e46b98b630966 0x1e4c38f867d0c6a 0x15aa640c7911326 0x284273cc3cf0796))) (q (q (w 0x2012508c93d12c2 0xa1c4904e938b2e 0x314c489492199fa 0x31860738c609da7) (w 0x309c1c88ee30ea1 0x141472185390a7a 0x8fc2e589ac9dbf 0x303c62887130bf6)) (q (w 0xe8c385840304ee 0x14f461389f90676 0xbe444285d51c86 0x264c3c986ab0e3e) (w 0x30a449e8b030f22 0x141430d878912c2 0x30a45818ede8bab 0x16443f247138a0a))))))) (q (q (q (q (q (q (w 0x35ec2ea8712910b 0x24f44b089931902 0x123c30d87890f22 0x20f42dc80070c86) (w 0x3b340fb82128bab 0x77c768830b1492 0xe4c41e8c530baa 0x2d0c78d88b48bab)) (q (w 0x175476983930baa 0x246a1c9c39308ba 0x24f451385190c06 0x1c4e41185d592c2) (w 0xbba4d6c355175d 0x31743674a2781ca 0x317455a46cf8d16 0x1da2367c6cf0d16))) (q (q (w 0x109c4af4ab58236 0x138c5828f1e884f 0x3c1c679495f98a6 0x19fc2448c33008a) (w 0x362c2e384e31352 0x3c1c1da8c0c960b 0x1140808111002a 0x19fc2448b051866)) (q (w 0x171c2e284e31352 0x1a2c4af40459b16 0x239c418883d12bf 0x27ea582c5910726) (w 0x1c941da4b438726 0x19fc41a8ccb0d9e 0x12240a38b050cbe 0x8541c9864d1686)))) (q (q (q (w 0x2c6c34f46cf960a 0x8cc67e483581ca 0x104453f4237846e 0x1f4c490ccfd1242) (w 0x254467785bf00e2 0x382038c68b09c6 0x183478889710fa6 0x8dc56380710c16)) (q (w 0x1c634584e312a2 0x38634589511241 0x1b3a11bc1ff1785 0x2d0c582845d00e2) (w 0x2a2c07040718d9a 0x1b3403881470082 0x2d0c2718b0508ba 0x1c63278dfc8083))) (q (q (w 0xb82070c3931955 0x3c3c1c9884b0d2e 0x2c2458280410aba 0x386582804101c2) (w 0xe4c10a804505c1 0x992022c041160a 0x2924345855d0b72 0x3840228041160a)) (q (w 0x10407084e31ac2 0x104070895f1ed2 0xa0c34e86f68083 0x1d46ae8822808b) (w 0x163447c40e186ea 0xb86660882a84cb 0x10443e804118e5 0xbbe177833a8727))))) (q (q (q (q (w 0x9ce20782730f8d 0x21ca1c9caf10725 0x167443c464f8b36 0x6b42a94697978e) (w 0x248617d8a7a8d9f 0x23d24afcc931221 0x23fc4af89090d2e 0x165c48446979222)) (q (w 0x1a5e2c8869712be 0x29ca4afc11b13cd 0x285a4b8c78b127e 0x324c4844ac78982) (w 0x224234bc9110d2e 0xbec4484b0594e6 0x263e4c787a09613 0x20a258dc50d1051))) (q (q (w 0x1e244b08663064e 0x2d0e2d085a50c36 0x17f25d7c9e90cc5 0x48c0a84bc396ea) (w 0x2e762ec8b9c981b 0x168441483271a9d 0xbac59e8b089867 0x2c241938a7a9613)) (q (w 0x20a448685a50b3e 0x50c57f8a048b4b 0x12042d28d910e66 0x169461989088b4b) (w 0x169646d8697121a 0x2422414cb430d2d 0x236c2d288291ad6 0x2bfe4b78c288b4b)))) (q (q (q (w 0x2c2657f8ced1211 0x331a490c3271241 0x24345ab890912de 0x24224b7c5a11612) (w 0x13ec4b7848115fe 0x169646d86970b4a 0x24324b7c3270ccd 0x2524465894315e2)) (q (w 0x2bfe4848b1b0b3e 0x2bfa584ca2b087d 0x1a5c2d288e91052 0x142c29d45a591b6) (w 0x20a62d78a728d2f 0x1cbc74584bd05ad 0x23ba57fc02d0e7e 0x4fc1684b1b8d1a))) (q (q (w 0x30a61e185b69687 0x17642368b47162d 0x30ce2c18585059a 0x334171818f02f9) (w 0x4fc6f6417d8cb2 0x314e2cb88d6831f 0x135c31b8f1f031e 0x36dc503418f800e)) (q (w 0x317626b86370aa2 0x6c462e800718a5 0x18dc78f818f0aa2 0x63e26b854d0832) (w 0x154431b817d1bd9 0x237a0beca0709ae 0x63c003817d145a 0x1c9478f88c082fb)))))) (q (q (q (q (q (w 0x63e0be84d70c6e 0x2e5c25882e3018d 0x31e26b86370856 0x1964063861d119d) (w 0x135c2a88637031e 0x16c16840c782fa 0x104003874c82fb 0x340098847031f)) (q (w 0x94c6fb44b1802e 0x541c44a078ada 0x147c0634a2d87e2 0x320603a8c5e98bb) (w 0x3b40aa80250885 0x1d744c487650d96 0x178c1bf85809957 0x50c0a0834c8bc7))) (q (q (w 0x3a24457867699db 0x38b422f48af8d0a 0x840a74d5d998e 0x1494480402182a6) (w 0x3a2402d8e969203 0x36de1818fa29b17 0xc6a6fec6151b25 0x12dc1d142e385c6)) (q (w 0xa940a080d48637 0xd442384e2d8862 0x1fe415e4e43869e 0x3a2e15482eb0602) (w 0x1d32766c6ad1185 0xc5c09d8137003a 0x12dc3fc872f16fe 0x28e44c985391962)))) (q (q (q (w 0x1eb43d784050816 0x23443148ba314a2 0xaa4465889b15e2 0x234c3b088c50a0a) (w 0x1fe640f8c931d9a 0x234a766c2f90375 0x9d40de4ed39926 0x1aa611482030d52)) (q (w 0x207a76fcf5d198d 0x221c771c2fb0376 0x3b4c57888d10ff2 0x6ea3fcc761118a) (w 0x1d445304eff85f6 0x280449784050816 0x1ebc1938ba30eda 0x24be28384650f66))) (q (q (w 0x3c3e28384c914d1 0x2b0278ec5951191 0x331a792c7f908ba 0x2312793c5cb09f6) (w 0x15ca792cf251662 0xabc0e486051052 0x3542414c2fb056a 0x3b026a8c3a50796)) (q (w 0x7fc10b89970102 0x25a44ee4f398a82 0x1b0c36089d5127a 0x231279ec0e7029e) (w 0x27127a1c0070082 0x17242fd49c585f6 0x194416f89d30b93 0x119444482bd057e))))) (q (q (q (q (w 0x2ae429c875b127a 0xb2434084b3166a 0x48c1b7861f1a7e 0x116403380cf07e2) (w 0x2c1fd8d3f06d6 0x31402c8b17074a 0x71c2c2406781a2 0x14a474f45fb8386)) (q (w 0x388c4294e9f8a56 0x1ab40e381c30b1a 0xda27a4c01310be 0x15b41ea800d058a) (w 0x213c0e381c10ade 0x213e3e9885f1e92 0x218c0e0899d1515 0x71418e8b429e93))) (q (q (w 0x353c4f24f4f8386 0x70c0e385830b96 0x3d264298f491e9e 0x71c0e180131c45) (w 0x3d264298f491c47 0x3d3e0e381c10ad9 0x213c3e985911e91 0x1d1c6868474909f)) (q (w 0x343623f8429027e 0x3d2631a867d16c5 0x71c0e085b90ae1 0x3d5e1c484ac9eab) (w 0xe2211cc0e30471 0x70434d4f5b87e2 0x32dc16041c7838e 0x24fc56b469b906e)))) (q (q (q (w 0x2b5e30d878b1312 0x2d7a7aec4e508b5 0x64c2ab4f638a4a 0xc0434d484d909a) (w 0x4c0e282eb05f6 0x13542a841c58382 0x143c5cf469b8a3e 0x36c268869f084a)) (q (w 0x1c8407580ef01ce 0x2e7e6ee8b1689a3 0x19226eec48108e1 0x2afc3a64f658976) (w 0x3dae23d84569ed3 0x12cc2648cb708b1 0x3de614e86169edf 0x11127bfc58d0ecd))) (q (q (w 0x181450b44458916 0x3d762448f5c9f03 0x1d8a7c3c51f1b35 0x1d8a7c5c0ff021e) (w 0x1d8a7d1c1370276 0x1a527d2c07b0102 0x3bc622469581b6 0x3ae649f8eb8988b)) (q (w 0x3eae3b2875d0d56 0xacc302860715a9 0x275475c42b38e0a 0x36c0e78aae8e0b) (w 0x1c260891895ab 0x3ece16288d29d73 0x2dd406b8ccd1e11 0xdbc3658587029a)))))))) (q (q (q (q (q (q (q (w 0x103c67586ef0eca 0x19c3ac414d853a 0x2dd410c85870096 0x121c478823b050a) (w 0x7fc14e847d1e6a 0x3b0a142c8671132 0x32cc083875900f2 0x1f2c142823305be)) (q (w 0x48c0ff88e3029a 0x219c44c82371e6a 0x121c478847d1572 0x86414887ca80f3) (w 0x7fc03c805f00e6 0x75c3118d11120e 0x226446981df03ba 0x1e648b8fb30fde))) (q (q (w 0x53628183711265 0xa1620584c50a7d 0x24d436587651d49 0x23c444080751822) (w 0x23c4471882f1572 0x32ce3f7848708fa 0x188a5cec37f1739 0x245c7d980791966)) (q (w 0x1a34597407991a6 0x34466f4882e9967 0x11d40dc83f917f5 0x204409184dd09de) (w 0x1b0c2148af302a6 0xbec3824f0980ea 0x2bcc40884f11232 0x12cc0e48f091f67)))) (q (q (q (w 0x245c3f7888100ea 0x3ece2598fb29e13 0x1fbc44080750392 0x1cfc6e4853e9f6b) (w 0x54c59280db025a 0x3ed4361875d02aa 0x22fc4888f0911c6 0x1fbc44080750966)) (q (w 0x372648b8cb311e2 0x2042748c03d1d21 0x10ac2248af31ace 0x2b4a224c7ef085a) (w 0x115406b8d6785f6 0x37fc48c8d830892 0x8b4128825300ea 0x372474881ef03d2))) (q (q (w 0x1fbc44082a90392 0x158c71b4449922e 0x2bcc6b388111232 0x11340f781e90452) (w 0x72443380d70072 0x22043f780750552 0x372657489069b07 0x95423e88e31a66)) (q (w 0x24d41b78d3a9bff 0x3dec0bd8759105e 0x23c457489071a4e 0x2bcc40887ef00ea) (w 0xd840cc87ef00ea 0x94c6ff844b0ace 0x23c415481e904a2 0x360c23e88e31966))))) (q (q (q (q (w 0x1d40e48af31022 0x37220bdc8810fde 0x10ac2b585bb1f2a 0x2ba61b3845917ee) (w 0x37267d986c31de1 0x1fbc03a88f115d2 0x11f44718cb302f6 0x5ee44081c91b06)) (q (w 0x11640cc842b0301 0x944005803d1b92 0x2ecc0f581ef045a 0x724579881102f6) (w 0x1d423e88e30552 0x5ee6c188810fde 0x66605b83f70159 0x11220f5c5bb0ad5))) (q (q (w 0x245c162891702f6 0x7be162891682f7 0xfde28184050ddd 0x2552224caf1122d) (w 0x269e5568d79134e 0x2ba6499839b0ddd 0x37cc59c81f107ca 0x269c18e8e8f047a)) (q (w 0x3a6c06d80eb0e7e 0x238c55c812b12da 0x22fc48888671292 0x20bc3f782a90392) (w 0x23c20f8c91905f6 0x11240f883e59662 0x1e40f7817b122e 0x1c14671407991a6)))) (q (q (q (w 0x12240e48e910966 0x1c1459082b482f7 0x1e4c355878b05f6 0x15746ea888083df) (w 0x1d620f8cd7b0b3a 0x16740f8888103c2 0x8ec17482d083e3 0x319c1528a7d03fe)) (q (w 0x167403c44498282 0x12941fc8f06934f 0x2c862148cc508ea 0xffe1fd83ff08ed) (w 0x167444081db0891 0x219c2b38d7b03e2 0x11222b3c8d300f2 0x1574699888104aa))) (q (q (w 0x219c6bd81f10b3a 0x7c646980790ace 0x95627784dd001d 0x22d22b3c37f1675) (w 0x3d4a0f8c07903e2 0x9144fc4b3b89c2 0x2ae429e42498492 0x35c764882e9767)) (q (w 0x2d846f082369b07 0x22646c189d105d6 0x186c3c986cb0e3e 0xa0a6c1c56111c6) (w 0x1a7c37c812d00c2 0xcec12d86f30dd6 0xa5c15a80eb0682 0x22046c182fb0532)))))) (q (q (q (q (q (w 0x1c7c0e488bf1222 0x186c3c986ab0d96 0x166447180411232 0x234c02089190b66) (w 0x18603c81f111c6 0x4b419688a912a9 0x1bcc375869f0e1e 0x9241a0833b04b6)) (q (w 0xad438280eb078e 0x226417d8299052e 0x23f44d3888103be 0x72445f891100c2) (w 0x1e4c355871f0f16 0x246430d8789127a 0x7c447188d30082 0x4644e8406180f2))) (q (q (w 0xbac18088991022 0x1843238a73065b 0x186c3c5893f0c0a 0x238c46980411232) (w 0xcb2030c07903e2 0x24640e48061138a 0x1e40f888e30082 0xcb603c89f911a6)) (q (w 0x1c3e0ef823716c1 0x1b2c4408c23105d 0x7c4471861b0f26 0x17c6bf49a780f2) (w 0x20bc2c58c11120e 0x269c0ef88fd199a 0x186c3c986cb10ce 0x1844e28899053a)))) (q (q (q (w 0x234c02089190392 0x269e03c81f111c6 0x1c7c19d831d0e1d 0x30fa387c61b0f26) (w 0x1c3c440806301ca 0x24446088c3d1d92 0x1e4c365871f117e 0x18e48c83010c36)) (q (w 0x20ba171c2e30d45 0xcb44d3881100c6 0x72403089c51132 0x7c447180411232) (w 0x117a030c07911a6 0x1bcc4dc88a906f2 0x241c12283c7097a 0x181c7748647142e))) (q (q (w 0x22fc48882950c0a 0x1e2449e878b127e 0xb8c3ac40638c36 0x75c0ee8e61142a) (w 0x18c4e28899053a 0x7244e4882f187a 0xc740c180610fde 0x1e4c38f833b04b6)) (q (w 0x246418089f90c36 0x7c447188d30082 0x18e03c885500f2 0x2152171cab90a71) (w 0x7bc44c432d8106 0x7be30d842d1076 0x23c4351c40f1765 0x1e444c981ef0912))))) (q (q (q (q (w 0x215403d87590c36 0x724018832d0f96 0x7be47180411232 0x12240d58a1502c9) (w 0x1e444c986a311e2 0xb8a196c10d0c36 0x7bc19646a39326 0x9ec35c82b4865b)) (q (w 0x1aac14b829904fe 0x186c3c989c513f2 0x740ee889905f6 0x24640e48911065a) (w 0x238c02080610fde 0x204403c88d303e2 0x3504113432d80c6 0x30dc12d82d71572))) (q (q (w 0xa5c14c833b056a 0x24fc49e86050c0e 0x27144fc871f0d56 0x186c3c9878b0f12) (w 0x23f417d817b11e2 0x740ee81e11132 0x10448c81c91222 0x234c03c81f111c6)) (q (w 0x5ee03180610fde 0x5ec16bca1502c5 0x43419687cb0352 0x1fbc031881103de) (w 0x234c03c81f100c2 0xb5e08682d682f7 0x334417f84b71c95 0x30f46f48d29184e)))) (q (q (q (w 0x20bc55c87cb12f2 0x24440d581a911e2 0x62a196c8e3117e 0x20bc6f484b31a3a) (w 0x2c30d87911326 0x3a4235cc035007a 0x1ae4478848909ca 0x1c7c4c9832d05ae)) (q (w 0x220430d87930f22 0x204408681ef02f6 0x1843f7891900c6 0x234c0f888e30082) (w 0xd5411a406180f2 0x37b2031c441087e 0x10446e740798a3e 0x1aac49f882882f7))) (q (q (w 0x20420f7c7930f16 0x137422a41f1821a 0xb5e0868f5c846b 0xcb63b28e630eb9) (w 0x1ae647d858d1209 0x5b422a8033176d 0x6ac27282d71a2e 0x1c3e2c9890482db)) (q (w 0x307a408c59911f5 0x3a3c6ef483b8d0a 0x30f46a68bfd15a2 0x1d7438f86cb127e) (w 0x13ec65788190eca 0x22a626088911106 0x1c2c4dc8c3f189d 0x14fc5ef840b080a))))))) (q (q (q (q (w 0x1c743b28c091a9a 0x1b0c36486cb127e 0x2bf42db49798982 0x1cbc405862b0c8a) (w 0x1dc4260840b080a 0xcfa405c93f1312 0x1d9438f8d4d1d1e 0x302461f880b0a7e)) (q (w 0x36ba405c4c1127e 0x202c3ae853f17be 0x2ffc094869f0d42 0x25e45fe8be11836) (w 0x4ac73b480b8982 0x389c65286f292f3 0x4e609c8474934f 0x14f24e4c50518e9))) (q (q (w 0x13a404c4a159902 0xc9c51140998752 0x133457ec3011447 0x2ede14089ea9767) (w 0x225a60dc2750475 0x181c5444c1f95e2 0x313e20b8f76986f 0x2bb62078aed1f59)) (q (w 0x1c2263ac0090239 0x2a345e74709993a 0x17fc12b8c1a951b 0x352260dc2df0c02) (w 0x130473f4c81870a 0x2d9e5b38d26993b 0x3525c2cb851251 0x12ac30b42a7854e)))) (q (q (w 0x32606280c908e6 0x129c59080cf0c2d 0x10a4064845508ae 0x16ec69940c98aba) (w 0x54a22bcf07019f 0x2ccc16844a799c2 0x7fc63382a50892 0x28cc3c1865f106e)) (q (w 0x1e0c0a0855d1baa 0x16744348dd51466 0x11265dc848f0aba 0x226255dcabb1ed9) (w 0x1e0c7538abb0892 0x15744348dd51466 0x20dc2478bb90b3a 0x4498852)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,8781713153955353460868),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,153933305790469),(21,11363505130768278126597),(22,548888),(32,139102516093015),(34,32038674262801896899411984),(35,10551960982613777399815),(46,69823804943402543954854023),(48,139649050722388),(49,6896781913686355277600016927465492),(51,5050891984292806339907278921801780),(55,15790975927630359339028),(56,77682818994189793674821800),(60,1013430327178879126),(62,65287897906426778783719557),(67,756695457309204614),(76,68009641239055373968752773),(78,1878069772278267964),(79,389300641935207681905832873525591345864708),(84,262474119626695511910847709250),(89,62870636653085369849487502),(97,4612235510914550038588),(99,9445872500154973249752),(100,4685803661178187157829537433280644),(103,127008962617540),(105,117661972979867),(112,67704531835337500025757721),(114,14942159953224739758086),(121,126454307004444),(125,125906229338245),(153,125359358795872),(154,25994340227052891329839108),(156,7969961829224420679827),(165,1896029188494884872),(166,3579060206899621445640),(173,125355600846878),(182,68010047306118525212631188),(186,2150128559605231334346751075393563),(189,9187491980684071469263),(190,896320791397974151),(197,66498963579883003948712076),(198,4612235510914415722556),(199,9334710100518767632471),(200,62870636581021727692275848),(204,7637744768020833730696),(219,224307217989731),(220,1121518367436087446),(221,572010483016966175),(222,130857387212950),(223,140204712976574),(226,117108928127037),(227,15369609379),(232,6247244631740855176926266120110086),(234,10773348923201055662084),(241,563017030140936221),(244,810742502202318980),(245,125909249663172),(246,1026915284316102788),(247,13909876463652198326292),(248,9371905340287721914396),(249,116561924366501),(250,1324114368627269638),(259,1035923583082487942),(261,1000345016164209719624771862536),(262,1153060608063275196),(266,1139537711398584407),(271,140204444541154),(272,815235655193903188),(274,572023678968258585),(275,38085074311363110877102110),(279,126459139350649),(282,8080646798916378140820),(283,127006345175209),(284,14647097636781151133702),(285,102266259734690),(292,8121065517),(295,140753461969069),(298,995412629462950021),(305,945896811412547758550583722047),(306,136354743648359),(311,13825794191),(312,8486074287140672864309),(313,5030510527697029477226265910714449),(322,193522435891277),(324,1540282755714834454),(325,1540300897656692758),(333,32038858743756181790359570),(339,7748474768760792842387),(345,37782326446705681499455508),(348,42540427899123949468938286470893379765),(349,126459139391609),(354,16711852185),(363,1013427027301343385),(364,1135025313731870844),(366,126035017979635242799374362),(368,74957828498608792896086041),(369,1585406721173233756),(375,14906410421716353663005),(378,1711436584052023325),(387,307041168527758110209454997532),(388,851279847053607069),(395,119998505593084561080967172),(397,1010196854899879905402200621122),(404,1720444882952609823),(405,14093884489946221633567),(406,1589824000480419869),(410,9150157086440144248924),(417,80273342496835),(421,1148541614803321039),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(430,1878069770868924493),(431,11953940565911115702276),(436,116561924366468),(437,125358017388676),(438,125358554259588),(446,262474421489161483201370275844),(448,8191327264457945718919),(449,7748727289405614060789395989651518),(451,1441321209106374676),(452,126457663250566),(453,9335178538108174434461),(455,1026900988382969977),(457,1139536064345866327),(465,15053020595190753755202),(467,923326993851793540),(469,15384967400829514850329),(470,932334193106534532),(472,1148556458747240655),(473,986377388634980484),(474,119860593524899),(476,1026874047126118425),(480,115465033918161135642271766),(482,85837127740363342447091732),(498,139654687866976),(499,1022576859608056048777880059908),(500,68629144009654251201440942259461283910),(503,124825649582289029129879566),(505,9445881522746383900834),(507,436896997912920086),(511,1076479072627450006),(512,1139534415078359193),(518,1585335794821341201),(531,1540282755445891091),(537,8080475631340185878675),(538,981902380739747986),(540,66526158282805),(546,5111783781967674704429161278636185),(548,968391029953601588),(555,8523427206229543993549),(563,140754200223897),(583,126455917781044),(590,9445872495206566863053),(593,129661795582611912733114394),(595,66522131382280),(598,1148538315932745878),(599,562996686222671901),(600,139102583545977),(616,551314261484843848226273820464185927213077),(634,980554901272097694702830632989),(635,436900847075950640),(654,2555846082063747991168796903096350),(662,139104932765849),(672,127004935659667),(676,1585336894333091871),(685,15053034108739421585474),(687,15436906723),(689,141303955308668),(690,9445746397715736240273),(691,8523409190731657134287),(692,139102516584605),(701,12752216230),(702,9371806272641328963731),(708,1026940575633997945),(721,227056332455986),(722,876630),(723,37783433354955438108090450),(724,11363649245956354228265),(725,126457663250575),(726,1387177408666705956),(731,1639370194458083372),(740,76171108312835801694470316),(746,1860056472005304351),(753,1148544913740849359),(754,9445881522749269713084),(755,1144045712428351662),(762,1026913084218744856),(765,15503769763),(772,1927607717301207090),(793,1387141674135879699),(799,991299),(800,1144052860663316666),(806,9372085527155850346583),(807,123156577427552),(828,9408965508355497230498),(840,33551602663459632861003820),(841,130857387729071),(842,118779396986059571631013892),(843,12986944727638283509791),(844,15385147558008749203476),(845,77379554476576516559511712),(846,1751958533056086060),(847,1823994134176776196),(848,1842008532686258180),(849,1932183892480761948),(850,13023964316573926596628),(851,2213848007114865426452),(852,15503581334),(853,3547445),(854,16711868569),(857,3350799),(858,3547409),(859,15089733919008555704326),(860,138553902006396),(861,3350805),(862,12148048020),(863,4686035998008270356542),(866,1134975282328625239),(868,3514649),(869,3547417),(870,15302197369),(871,77379554490089513994657937),(872,3350811),(873,37782732284096246259638301),(874,3514653),(875,3547421),(876,3383583),(877,3547423),(878,3219749),(879,3252517),(881,3350821),(882,3350823),(883,423386195406520339),(884,3547433),(885,1769972931565568044),(886,14352044320389790793794),(887,3579091736498750930966),(888,124834577955048839111696463),(889,1819512527466643500),(890,1842030525603495980),(893,1176501089039917271056484411686916),(894,3350833),(895,2515281262251981731506388558430236),(897,125358352932996),(898,15385147558008749203492),(900,4624924244112600478662396315099268),(901,14942340130748496445506),(902,1585336894333083677),(903,1135033558257049641),(904,69821590973787791239544854),(905,15238019481026521989207),(906,14093884496543895789647),(911,3547457),(912,3318109),(914,1153060607526371541),(915,871548175553122928988525305935),(916,3481929),(917,1148555905836744852),(918,1878068121400131634),(919,14610298737421724516418),(920,1035946675980648595),(921,80273342496875),(922,756685010740740136),(923,1026900988382969956),(925,4686035995259021262879),(926,140200551743650),(927,1787965337157812228),(929,235851754471441),(931,122060220833945),(932,4686035992509906731039),(934,954843394345042004),(935,2150173130585465956269840052797468),(936,20605184100368234344513846969725632540),(937,1134987379439861884),(939,9445746396616225054880),(940,1143994578694602878),(944,16711950489),(945,963850593599782998),(947,1035908187637710950),(948,684627416702812184),(949,1153060607593250989),(950,4685909891720205819926),(955,139103322087600),(956,1002816059063739968965534875654),(957,1008886589873487968),(959,66497856775238581711151237),(960,1387137825308483604),(961,810728206269186100),(962,657604719426961424),(963,1031423831812808851),(966,3121529),(967,1135011021691650204),(970,51177427936563469212387987540404125700),(971,1117012568181407864),(972,887298197302730884),(974,125358687567913),(975,1116976830361927800),(979,123615875086324775648419849),(980,127008761233577),(985,3514711),(986,1441275034584481852),(987,1139534415213011092),(988,51682885181447),(991,1026939476591943827),(992,9298190436981426847892),(1000,945889561695021226211794370591),(1004,123314344747336099095494722),(1005,1153052361860325581),(1012,15385039467769401614361),(1016,959350843268907036),(1017,1153060607123431581),(1018,1153061709319733421),(1020,136903425990740),(1022,140204712976546),(1029,309517049934616048952525709337),(1032,1135032458745421865),(1033,3579082729299630088217),(1038,80273342496798),(1044,114859317089171251877290004),(1048,15436415097),(1050,122414069709916001290829830),(1052,9408852909568585629841),(1053,1148544913673683120),(1054,15436906617),(1055,1148515773058400406),(1056,1535760461839237140),(1058,3468379728164115685401),(1060,1126026365982359730),(1062,42540427871886548373969314170944069781),(1063,1335320),(1064,194065480204308),(1066,139649252049017),(1067,121510263562405),(1068,8120680508),(1069,69827109027871),(1070,3579060207449779937300),(1072,1540287703248216083),(1074,1589827299619561554),(1078,7859069664260307075112),(1085,8412530535465772695652),(1090,126454038732824),(1097,1540300898462031959),(1102,1035926876180766772),(1104,9335065933273747398801),(1106,1261030437598470149),(1108,552175663795285175241848201241),(1110,118209446748295),(1111,631421359645238220712350040198),(1112,32947139744644019507281964),(1113,99517144924293),(1114,139653278580857),(1116,1116972980930379896),(1118,15301812254),(1120,125358553636948),(1126,14906410421716219543593),(1134,1338760365869130634451910846971913),(1141,210015244632123),(1147,68727597301805),(1152,1148557008301646014),(1157,115465033918169381509677135),(1159,15089828501747556081668),(1161,1040457422366646434),(1165,1540287703718486098),(1166,12618036870511105556559),(1167,626473226892776360600414953525),(1168,4686036011753104908319),(1169,3579091739243838603272),(1170,12752167062),(1171,1261054628464893974),(1172,1720444885033271358),(1173,1540282755446382614),(1174,129757741613093),(1175,21103644608690191416721559648651673622),(1176,3468379737509561810964),(1177,3468379737509561810952),(1178,3579060201952221798408),(1179,12618009843414641926169),(1180,11363577188362316300313),(1181,9408812373322977894598),(1182,3383639),(1183,3416445),(1184,4612172460519632535612),(1185,4686036004055785652309),(1186,4612235513113774637133),(1187,7564052382712138514580),(1188,16711868629),(1189,130857387319462),(1190,1153061708313116883),(1191,4612068857384486019092),(1192,1153060607593193645),(1193,9150395778317691551769),(1194,1540282755446104086),(1195,1130524467246309524),(1196,77380587570808037050065044),(1197,127007955689622),(1198,12544348973408069525524),(1199,1031441424804364421),(1200,3383679),(1201,38388007008281438160666684),(1202,38388006873161902319960095),(1203,11363464594523139842073),(1204,1387154318519672857),(1205,1148557009912430812),(1206,28412966764657727445843988),(1207,1720444884026638367),(1208,1697925787183579189),(1209,3800443658184345960468),(1210,27807507699143586152136724),(1211,25568968752),(1212,3579082729299831414809),(1213,8006643616846426308648),(1214,124830114018639879542071318),(1215,75566055071188231870718099),(1216,4686022494356415168604),(1217,210562987049040),(1218,140204444491992),(1219,3121461),(1220,3416405),(1221,30528956037008634526974032),(1222,139103590695108),(1223,3121273),(1224,1544788004811014224),(1225,3514721),(1226,887275652884635668),(1227,92919739654279),(1228,1878030185027371028),(1229,3449173),(1230,139103724937380),(1231,3088693),(1232,2892085),(1233,1153061709319864508),(1234,1139534415213011140),(1235,53171695959888906963146080612499423273),(1236,1148557008301686972),(1237,1035953273654157408),(1238,77380587570812985120424005),(1239,6198795141428650868776),(1240,9150274193224595308596),(1241,1153060608197492924),(1242,2891897),(1243,226505905651792),(1244,262470492037476332793191841836),(1245,1148549309102653602),(1246,97867877499015),(1247,15235268758),(1248,117110606307475),(1249,1878069772278399068),(1250,563016477431971876),(1251,990910129817165977),(1252,4686035998008136097852),(1253,9335092958717722132648),(1254,21476401329),(1255,1116971880478351369),(1256,12617949332),(1257,105015844151461),(1258,3416373),(1259,1153060607593390268),(1260,1153060606586618013),(1261,66497856748212035271245852),(1262,1540287703248683030),(1263,25692699239112873404039188),(1264,3579082728199984545812),(1265,130857387475113),(1266,15503483006),(1267,1031423832416747653),(1268,3137857),(1269,572025877991653407),(1270,270245118056202276),(1271,3514709),(1272,1261055726500126737),(1273,9445872507300859060397),(1274,125354527105048),(1275,3449209),(1276,8120664112),(1277,125359358943328),(1278,7859209291242790887558),(1279,544983389372448788),(1280,1720444883154198590),(1281,1153060608801546448),(1282,999917878961815702),(1283,8707894651362471116941),(1284,77380587521269540660576461),(1285,15384967400829514850324),(1286,9445881522746249461917),(1287,10330721664666721001492),(1288,15237582613719651172374),(1289,85838345315539249942134796),(1290,3579091732647842619414),(1291,563017031751532604),(1292,972895731307806868),(1293,1585320400853270605),(1294,139653278580777),(1295,1121519466880598168),(1296,27649359932),(1297,572025878327296031),(1298,1148557005885292701),(1299,262463237855234218180017823750),(1300,1017933926738911410),(1301,1387154318989631508),(1302,1035947775090065607),(1303,12987264485961411256360),(1304,274854729019115366590001463342),(1306,175930249445405),(1307,17114800344),(1308,3449175),(1309,3137879),(1310,175930383663135),(1311,1139534964633067667),(1312,3449161),(1313,1153061709319880926),(1314,1711498158918287452),(1315,1139514621251829917),(1316,1139514621721690274),(1317,959382182504931349),(1318,3579091739247999762454),(1319,4686022487209388245054),(1320,572024229395562527),(1321,4612100396326377136148),(1322,137454121795771),(1323,1139534415213011077),(1324,124259512541371),(1325,9298019300196190748820),(1326,1148512474322190486),(1327,139100368904325),(1328,3579091739247999860806),(1329,1711437685778645084),(1330,1139534965237235890),(1331,12544222866021097578525),(1332,436900847075967036),(1333,116562259910788),(1334,563017030140674077),(1335,279256165802983444),(1336,9445804942310728138925),(1337,1711436586065690677),(1338,140754200223957),(1339,28412966764657727714304022),(1340,1148555905367113890),(1341,563017030878871612),(1342,137454121820307),(1343,8523359645635513254057),(1344,562997787881807901),(1345,140753461944496),(1346,238045945298952),(1347,153941761531912),(1348,1531279404817883218),(1349,15302156409),(1350,14056873898312282120217),(1351,114860497212360430753120276),(1352,1153061709319626942),(1353,228701170245652),(1354,756658070088245288),(1355,563000536660877337),(1356,125356406538292),(1357,153934379556884),(1358,810717758425391156),(1359,8412287321291396669465),(1360,4686035998007800537158),(1361,12618144956902162350131),(1362,1157562007659970644),(1363,138553766936617),(1364,15385147574503235821645),(1365,12544348967910376710169),(1366,562984041838952484),(1367,3209972179398599802899),(1368,54407860551667615931891737),(1369,1139532216055480348),(1370,64381978300462753186365464),(1371,21476286526),(1372,139652338819167),(1374,1148541614467629209),(1375,563003285439946777),(1376,1121513969187749985),(1377,1531305793096949828),(1378,12617949348),(1379,4612235524108890841148),(1380,1017928977325973682),(1381,1062975419295621284),(1382,153940822007828),(1383,139103590695076),(1384,1783483730447679532),(1385,2213847999418284015624),(1386,3726634145196720463891),(1387,4612231013362102345748),(1388,1711436584052219964),(1389,15385147558010427047996),(1390,945892580172179107348673708076),(1391,15384967400829044949012),(1392,103366241173637),(1393,756674562896945192),(1394,99517749108884),(1395,11363577184513824161817),(1396,3579091736498079473686),(1397,140204712927439),(1398,436899743067701265),(1399,1031448573710205077),(1400,2072825),(1401,238710573406298120),(1402,1265562078530797588),(1403,12544222866021097775172),(1404,1585320401457291293),(1405,92367500075048),(1406,572025878327058461),(1407,20771337599837721755763337266649415684),(1408,3394583760612538630164),(1409,1540300898059345987),(1410,14020336212679850819691),(1411,3449113),(1412,102770058275970783923052564),(1413,176473294159892),(1414,9335169515514951745656),(1415,117656267702335),(1416,98964569841716),(1417,1153061709319880894),(1418,12618144956902162473030),(1419,117661570228358),(1420,115457101795687044351639596),(1421,1157563659410440288),(1422,15237582618667923464254),(1423,954832946501247060),(1425,1477288985042141192),(1426,1261037034399662085),(1427,1031448573777313925),(1428,176481749901320),(1429,270242368672964630),(1430,3579082729298824781846),(1431,140754200305877),(1432,2040033),(1434,17047216301),(1435,127008962560166),(1436,117657945956485),(1437,9445746394417000456352),(1438,12617949317),(1439,118761685827731),(1440,1117010915222388856),(1441,968378385436033177),(1442,815244452427899013),(1443,13356122247),(1444,314470321470415540720478142508),(1445,116010624778388),(1446,7969808689242353901701),(1447,9445746394417134690464),(1448,389300641935232441916208542080267184160785),(1449,9445881521098727366875),(1450,972865490711134341),(1451,16711950552),(1452,9150598491985956544632),(1453,127006345150639),(1454,544987237797502998),(1455,1013431976379195542),(1456,1144040764491153529),(1457,1153060609606852796),(1458,7969952822025031950489),(1459,77380661416341023655182433),(1460,124807187701924),(1461,9445746397716005191887),(1462,968391031027835033),(1463,1540281106178498585),(1464,127005539614855),(1465,139650796069038),(1466,16040476847),(1467,9445881522745175875746),(1468,12148138134),(1469,572017632124321840),(1470,9335183004320849477782),(1471,139650124660884),(1472,1017928977191755954),(1473,4686035992510107738141),(1474,4686035996356855169072),(1475,77078171616917000564146296),(1476,8301827554674377588872),(1477,4686022481711024300057),(1478,4686035992509906411542),(1479,1711437685778513980),(1480,9334863232799689334808),(1481,954848893111279751),(1482,12752167047),(1483,9335065929974743187604),(1484,4612122919273994035229),(1485,1153061708312854707),(1486,127008962699471),(1487,77379554481079015601078406),(1488,4686035992508430155807),(1489,1720444885033213983),(1490,8120680496),(1491,69827108929567),(1492,9445881505702812680354),(1493,1135033560404377661),(1494,29058646064),(1495,1445725307562475582),(1496,14093884498192089202719),(1497,572025877857296413),(1498,11363577188362718978073),(1499,4686035992507154948113),(1500,125356406153268),(1501,138553766936697),(1502,8707903660211597377704),(1503,756688860172288040),(1504,810732055700734004),(1505,9445795929612505972911),(1506,140203236540585),(1507,140203236565161),(1508,9445872506201682968733),(1509,4685896366076104794132),(1510,6493974569610130817105),(1511,12544240884268098887705),(1512,3394583752915957219336),(1513,64079746868077093224218708),(1514,1261037035473543173),(1515,1585320401323122719),(1516,572010485097603134),(1517,9335025395928627847325),(1518,1585336894333083733),(1519,1585320401255964703),(1520,1261054626988498963),(1521,38386973864499874327928857),(1522,77078171589914098054824056),(1523,633902378470284645574051872888),(1524,124809201172684),(1525,136347965653055),(1526,1116962534630105183),(1527,4685896367176086364180),(1528,1148548762098712766),(1529,8117540287063797440645),(1530,572010484359102495),(1531,1022438075987951764),(1532,62870636594536924620849285),(1533,1144034165945630846),(1534,119996218156275477900419097),(1535,153934379556886),(1536,1585335794821406800),(1537,208924121587772),(1538,990910679573217301),(1539,208915598762076),(1540,208915598639163),(1541,1720444884831576111),(1542,1261090910469521416),(1543,1720444882952527919),(1544,1261055726500126728),(1545,140204713033950),(1546,140204712902846),(1547,9335047913926496157736),(1548,14020966716625669029933),(1549,9445669819477828960418),(1550,66522131365896),(1551,136901278269492),(1552,214020291254243630300654520572190951052600703864324100),(1553,1261055727171264537),(1554,168797668150216573936684183442075429158916),(1555,193520556818509),(1556,1639370194458026028),(1557,15238051027666000945239),(1558,10551960975468025602070),(1559,990910129817288852),(1560,63473212927221098099327446318045315116),(1561,1040455773300605094),(1562,14094897809210108289103),(1563,1531279404817883187),(1564,175930384293947),(1565,108312969494662),(1566,175930249535519),(1567,1819512527466668073),(1568,106398016348957236963983437),(1569,1148555359436914878),(1570,28412966877251568299925529),(1571,76170185763930494244798588),(1572,8117535783463230546077),(1573,15238051029315268386903),(1574,109414159007879),(1575,1153060606586519697),(1576,1819524075560099884),(1577,125358687854678),(1578,1153061709319471277),(1579,1148557008100040866),(1580,140204712886460),(1581,269902968788186869195566759980),(1582,9445872500154771898583),(1583,194065480204296),(1584,96725430024618897746141209),(1585,56826646987983072070380302455355416580),(1586,175930383663151),(1587,15503999151),(1588,140204712566957),(1589,981902380337037398),(1590,1445725307562344510),(1591,314468810091802611547632033836),(1592,1711471770773463132),(1593,136354743648297),(1594,6641530511650192507015),(1595,74961592143371466978656376),(1596,1106912743459423043588),(1597,999917329072046230),(1598,572024229194088508),(1599,4686022485557973049373),(1600,1040450275608535175),(1601,2251609936497483573855380341899308),(1602,279256163923705876),(1603,1589840494832894014),(1604,9335169515514481582200),(1605,76473265944715673285705885),(1606,2150175605558518084890695901233196),(1607,139653413634174),(1608,139104932782293),(1609,2089209),(1610,1144052852139499615),(1611,127006881996969),(1612,4686035998008135876639),(1613,977398225181523992),(1614,4612122919274128515092),(1615,140204444410069),(1616,138004683088038),(1617,1148554809681100897),(1618,122408425186410819356295234),(1619,1121517267924459668),(1620,3726481016211514793992),(1621,1589821251701121029),(1622,9408965499558397796542),(1623,1585335794821480533),(1624,1585335794821480477),(1625,16711950549),(1626,3579091732646768836616),(1627,959366236432547868),(1628,96768365895815),(1629,38386973864499872247554073),(1630,4685909891720541347860),(1631,3579091739247865643028),(1632,3800466176179530096665),(1633,1121515609998917656),(1634,69823657410009289765077124),(1635,1720444885033402462),(1636,66498484090639526938181777),(1637,1153061709319676109),(1638,7859128224801036189853),(1639,572017632325533727),(1641,12544348966810663755801),(1642,66526963810396),(1643,66526963794000),(1644,127004935749768),(1645,130307430326404),(1646,1585320400517718047),(1647,1148538315999994054),(1649,3407993),(1650,9150292209824074612856),(1651,4564077015301645584507787325751447),(1652,14966907031),(1653,193520556818449),(1654,968382232652865668),(1655,1139548160517742812),(1656,65894242622850078675615876),(1657,9335065929974743072916),(1658,1153060609606852828),(1659,4665489063924366846413394807013524),(1660,1153047412648550576),(1661,972875386315767943),(1662,9445872497403442348194),(1663,3579091739247999860758),(1664,3800466180031243804754),(1665,175930383761439),(1666,999917878962176153),(1667,4612122919274464043068),(1668,972895727280791687),(1669,3579082729299630088214),(1670,1035946126090641542),(1671,69521204589670402033369222),(1672,12987651811472619307095),(1673,126455112474664),(1674,8153897781426362400790),(1676,37782510954696409709248534),(1677,8412530547011919970436),(1679,130857387729065),(1680,125909249466541),(1681,125355600699432),(1682,6198813158030546354216),(1683,1121527164602957921),(1684,1585320400987488287),(1685,129757876101284),(1686,1134986279256858705),(1687,66522131382292),(1688,37782732329137192617812028),(1689,129757876101316),(1690,972895731307823254),(1691,6678478045741919027240),(1692,7859128219301800099880),(1693,127008962560135),(1694,1540287703718486038),(1695,1121527164602982497),(1697,9445881505702007373986),(1698,9445872506202488479932),(1699,1031423832416821381),(1700,972895731307823239),(1701,563003285842878486),(1702,1711543788650594349),(1703,572025880273862718),(1704,76775497444672370961154222),(1705,1126026915805282482),(1706,990910679573217413),(1707,3394583752915957235732),(1708,544986138151632964),(1709,887312492832915590),(1710,7748727289403400275859065864380498),(1711,139104932864213),(1712,1139536614907412668),(1713,1139536614974202029),(1714,1148557008704413871),(1715,4611924729000525725704),(1716,130855843766437),(1717,139104932864215),(1718,14906410433264178659369),(1719,8449626715836214706308),(1720,544983389372465174),(1721,140204712960220),(1722,1031427680908943508),(1723,1153061709118496990),(1724,175930249560117),(1725,139653412798585),(1726,1153061707440578750),(1728,1387155418031472669),(1730,1008926177124515936),(1731,9335178530960543547549),(1732,1441255795882713128),(1733,140203236565127),(1734,3210102802479491235860),(1735,972895731106570390),(1736,122060287959187),(1737,972894631594926228),(1738,136903694204995),(1739,92919739514929),(1740,127005539770518),(1741,999917878962176135),(1742,1121518367436087431),(1743,136354877866025),(1744,16711950551),(1745,8449626715836684468356),(1746,96768366002309),(1747,1148554809681158241),(1748,1153060608667254963),(1749,139104127328388),(1750,153933305790481),(1752,1139528917520195737),(1753,188022797295683),(1754,1130525566757953671),(1755,11363757328498919055401),(1756,1040457422433755271),(1757,9187514498681872752846),(1758,968373436022988947),(1759,77380661308244735987212496),(1760,990910679572709523),(1761,9445804952206936891567),(1762,8302007728900203028615),(1763,127008962543780),(1765,193520556679197),(1766,103915929854108),(1768,999919528296767623),(1769,1711436585126035509),(1771,959366238378950809),(1772,4685968444013859700798),(1773,7563957791726800871560),(1774,9187491980683735875782),(1777,175934679261237),(1778,1153061706299728048),(1779,119687567288493311217205314),(1780,1585320401323089951),(1781,69521425955105635693084806),(1782,999919528296767638),(1783,140203236311206),(1784,972885831676248197),(1786,11141300371),(1787,8707894651362471149736),(1788,9150157083689821315101),(1789,175926021627933),(1790,972894631259168916),(1792,127008962560169),(1793,117110136406173),(1794,4686036005155297280085),(1795,32039855016569794759639046),(1796,15385147560759206117436),(1797,981897982155882520),(1798,9445881522748464136354),(1799,77380587633858430155210914),(1800,14020088513049064284205),(1801,1013431976379072665),(1802,15385147558008279416877),(1803,235859270705246),(1804,12617996332616565121049),(1805,1720444885033271343),(1806,12618144951404268347417),(1807,14093884498193632993367),(1808,193520556802065),(1809,15503900835),(1810,74958086829585367415824404),(1811,175930383654953),(1812,118209446723737),(1813,972865490711109768),(1814,118207835963539),(1815,519972560685230346670207241320874834755615),(1816,139103590449189),(1817,7969952794534355206277),(1818,1387141674538803220),(1820,15385134050510213890067),(1821,6936696433977169444957),(1822,77379554490085665703985309),(1823,972895727750684808),(1824,66498963746517840032841861),(1825,67103352950414751847989380),(1826,116561924366473),(1827,3468379745757778141209),(1828,11363464594523139940357),(1830,2535563670948496279326199804018734),(1831,1842030525804879918),(1832,2150175606465360032561456914800686),(1833,97867675459607),(1834,175924880678941),(1835,126457663250599),(1836,68727597342768),(1837,1387199398966370354),(1838,12545173132139743846429),(1839,1711437685778645052),(1840,959370086871089305),(1842,1261055727171215367),(1843,756652568838610967),(1844,1860043276791988246),(1845,6198678032445377675289),(1846,1711436586065633325),(1847,945862663279975253389777682526),(1848,1012719579562548998697247719428),(1849,208915598762037),(1850,810731501514899477),(1852,125909249695949),(1853,74957828471584446353129497),(1854,32039855025580842439712786),(1856,127008761233543),(1857,12148064406),(1858,123315119627687931564097602),(1859,6198808653876867432469),(1860,140203236565190),(1861,6678523079537558454333),(1862,860289795288826018),(1863,1783483730783207455),(1864,990910679572848773),(1865,125354795540508),(1866,15089733919010300411908),(1867,140203236565158),(1868,9297848146915528573052),(1870,89618654216292),(1871,9408843898519966613556),(1872,1135026966690889852),(1873,1035947774888738918),(1874,193520556818503),(1875,125909249401001),(1876,12148039828),(1877,125907236135076),(1878,125907236135081),(1879,981897982156013608),(1880,1387176309222187044),(1881,1819512527668027438),(1882,756690507694317608),(1883,8264952076524132671509),(1884,9371513496330056687701),(1885,139102448705566),(1886,1540278906819698695),(1887,8412399899736201928725),(1888,8523156959461079302276),(1889,92919873806472),(1890,1040457421158785193),(1891,77380661434362018496241826),(1892,1261055726500126740),(1893,8264848494286016135264),(1894,572010482547023901),(1895,1012737713966424133435226759174),(1896,125906699329705),(1897,136903425769556),(1898,815247201408360596),(1899,981897982155915292),(1900,1335446),(1901,6678405983748827086872),(1902,1148555359436939486),(1903,945861454169715186086032711774),(1904,9335065923925616959650),(1905,7821991513131512922165),(1906,127005741097110),(1907,8701468188776658409987367395074069),(1908,127006345150633),(1909,756674562762661928),(1910,14094069146878873362472),(1911,15089819494548301324294),(1913,9445746397716005118112),(1914,9335065933273747808416),(1915,14094753694022032130095),(1916,2535563671855448907461402336337926),(1917,21104029996755581542543990939504255007),(1918,1040455773099204759),(1919,572025878662783007),(1920,126458870571104),(1921,1116958684795887703),(1922,4686035992509906411545),(1923,1031444175731146949),(1925,11807060257826960539679),(1926,428359293447726618612752400430),(1927,37782510923154717831061533),(1928,127008761045158),(1929,9408956494009484279928),(1930,74958086838606862133903385),(1931,136354877866085),(1932,9445795929614452129967),(1933,8523156940217947791447),(1934,126458064961577),(1935,1139548160047980764),(1936,9445872513899338244253),(1937,121510263562372),(1938,136903425450068),(1939,1720506464261365885),(1940,139100368904339),(1941,127008962396295),(1942,37782510914158511343714324),(1943,1013431426018943123),(1944,1116958684124225559),(1945,1265568125979082774),(1946,1040449173009481878),(1947,14093997089284835434520),(1948,1040424433662312601),(1949,9335169517714511872120),(1950,3800421121490753363990),(1951,1040455773099204742),(1952,175933807050812),(1953,1139533859148005463),(1954,67704531934416691828244505),(1955,896314193254432900),(1956,140204712960188),(1957,76170591335560848139821076),(1958,2535563671855448907461402672087084),(1959,15839568035),(1960,262463237929012188374643032068),(1962,139103590449315),(1963,77077507489113046001041542),(1964,11812544675),(1965,126457864577158),(1967,1950091627557322772),(1968,1153060607593504956),(1969,1148541614467752086),(1970,14020088513048997437500),(1971,1026943871618064480),(1972,524930707393739126153064914969),(1973,8302003224201265709204),(1975,527425932573040667241065750621),(1976,810740300024422452),(1977,1026919682362253364),(1978,9150648017835143397476),(1980,137454121795765),(1982,9445872497402972487837),(1983,1035908187637710949),(1984,563016480049299507),(1985,9150157083689821372469),(1986,3579091732647842619412),(1987,8302021240249378291847),(1988,2150158270771006118239079124811820),(1989,7896021699202881994838),(1990,9372062948129247821877),(1991,77380439947315850935247001),(1992,1139540462795194525),(1993,7748194942240954539450896461873196),(1995,1040455771220181154),(1996,1139548709937578146),(1997,10330933333846187515924),(1998,15975637020401310310420),(1999,860291444757594268),(2000,77380587539285585618550941),(2001,963854443031330902),(2002,7895967656007152246870),(2003,126459139260440),(2004,8707894643667500302468),(2005,13023964316573926596644),(2006,153933305774097),(2007,1153051260939002025),(2008,138001461330070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730722 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe22064c00b0191 0x1cfa519ccdf1ba2 0x2c5a55dc06d00ca 0x285a590ce891b16) (w 0x253449d4b338c52 0x11c21fac3f507e2 0x26e2238c47d0852 0x308419f493b923a)) (q (w 0x30862248894929b 0x1962668ce9f1aed 0x25ba32cc65b0bd2 0x17c543496f8a1a) (w 0x337e286853c950f 0x304e2ee852b1825 0x199257bc35715ed 0x2ee444a426384c6))) (q (q (w 0x2fe603f8bf899c3 0xb3268bc38508e9 0x25e268ec2a50282 0x14044dc49798982) (w 0x112431188949a83 0x6e4062834e8893 0x31d20dcc4711b3a 0x11f461044718022)) (q (w 0xd9c61744498892 0xd041918e4c9843 0x332a63acc3d067e 0x9d45214ccb8cfa) (w 0x290e31a86751c1e 0x11f46aa81b9194d 0x6b42a741b98852 0x33762028cdc9aff)))) (q (q (q (w 0x19e26c1c67d1485 0x2aec39749bb9376 0x3d45158a669b3b 0x1d744c487650d56) (w 0x36be64d84549457 0x6ac00581090131 0xdc1eb83688133 0xf5e0758694806f)) (q (w 0x1d3234ac5050de1 0x3a32378c13b026e 0x8446e4c2df049a 0x7fc5a286bc9b9f) (w 0x3c944614b4583ba 0x161c67482d09ba3 0x1722674c1ff1296 0x325c53f83a507e2))) (q (q (w 0x349c3098ccd050e 0x20c76145c99292 0x2c5c1fc8cac94ff 0x4940948f50995b) (w 0x494094873e9bab 0xc8c18f869c9bbf 0x1a4c13a82d08d3b 0xb7c15e42758406)) (q (w 0x3444924de1853a 0x2c5a065c0cb1bc2 0x31449240d18282 0x185c17282e913a2) (w 0x32e14e855d0196 0x95c160810715dd 0x80c11d81e50ada 0x32c00b829d0aba))))) (q (q (q (q (w 0xa7406282cc9bc3 0x95c1604df39bc2 0x208a12bc1e50ada 0x383e46a8dff9746) (w 0x95c11d80d104e9 0x16142c183fb1be6 0x4400b80cb1bc2 0x279a065c29d0aba)) (q (w 0x2e02068c1e715de 0xebc160823b086a 0x15b458b8aef0b7a 0x15aa21ac00903ce) (w 0x16e47cc86591e46 0x160c02c82751492 0x358c14e82050b0a 0x7044ce42758aba))) (q (q (w 0x16e41a6856a8cb3 0x157432c80d104ea 0x20b213ac0cb053a 0x196443149e7844a) (w 0x81421a834e8cb3 0x160c2c086930386 0x10d6065829d0aba 0x2bbc12b4b818bae)) (q (w 0x95e14e855d03ca 0x17ae2f485eb0a99 0x20726b1c29d1e55 0x1e244b086610a32) (w 0x17a430f88b90c36 0x1d643a9856b0c52 0x15746b18763069a 0x9d421a85cb0196)))) (q (q (q (w 0xa742ae80d11702 0x353c7298d7081a3 0x17a41b7861f10be 0x210c2fd86590ada) (w 0x7040e18e9d108e 0x158421a85cb01a2 0x34614e855d0aea 0x10ac78381eb0029)) (q (w 0x16416882e90c2e 0x8ec14e857f162e 0x388c2ae8c671a42 0x22e20f5c5d901a2) (w 0xba639a82758b3a 0xd3221ac20503ce 0x10d22bfc56f164e 0x15fc70085e90c3e))) (q (q (w 0x32c0f58585040a 0x15ac0688e230aba 0x1614102857f1876 0x388c065855d03d6) (w 0x79c2bf41eb81a2 0x160c2c08205069e 0x34471180cb0aba 0x187c13a40d183d6)) (q (w 0xd3c2b585810bd2 0x77c0f38c3b0e6a 0x7ae2ae80cb0afe 0x217c2ce82130e69) (w 0x160c2f485ed0c3e 0x340e081c31e9e 0x7ae2ae80cb03d6 0x3a13ac3851d01)))))) (q (q (q (q (q (w 0x10d61a683650bb2 0x15fe30d878d14c5 0x79c2f4861f05d1 0x28a421a856f0ad6) (w 0x17ec10182570476 0xa742c28e010b02 0x34413a81eb0196 0x28a47cb42e98aba)) (q (w 0x79c2b78365001e 0x32c14e8257069e 0xdfc2ae827503d6 0x368a065c0d105d2) (w 0x32c00681c1038e 0x1574068827503d6 0x3462178a648197 0x2dc20f3cba31101))) (q (q (w 0x50c5b841eb8276 0x2b9441f8b7e84af 0x1c43842e9853a 0x3d44a7443590de) (w 0x3c1c2b544af895e 0x233c00388de8bf7 0x114c2778470929f 0x1902238c6151bfa)) (q (w 0x126c51842338466 0x1994331825f07d6 0x25843c9871f0672 0xf1c3218c030f12) (w 0xbec5c7862914e6 0x3aba1f5c78b127e 0x274a532c4d509c2 0x41c55a49d38546)))) (q (q (q (w 0x96c1de89b8956b 0x30241a0833b0c96 0x399439f4b819a9a 0x215c4ce4d63914a) (w 0xc2242bc5b91a66 0x35d43e0858303f6 0x1f062ae81df15de 0x165c6bac5911d39)) (q (w 0x1b3e20c86ce9b47 0x368a41cc1ad1071 0x12dc6464de18cbe 0x323661385390a7a) (w 0xbfc19c82450c8d 0x210642084408673 0x135626a84e10f2d 0x2ad26f9c13f1f45))) (q (q (w 0x6a43bf4ab58226 0x228627588a08eff 0x3e1a62ac67d18a9 0x10c409c4e01885e) (w 0x38de2148f6a8273 0xfca1fac52b07e9 0x372460d43f38cfa 0x12be18284ae9837)) (q (w 0x3542348c5a10d21 0xdc41fb4d5187aa 0xba675482e887ef 0xc5a557c0db155d) (w 0xae432e43179b66 0xeee1dd87508573 0x3c3a3a8cd8b115d 0x363c67b48af8602))))) (q (q (q (q (w 0x2e066038b8099ef 0x2dc057826b014d 0x2be2c88904814f 0x9ae482858b11f5) (w 0x301e3f680ef112d 0x7be30d899503dd 0x374c38285af1259 0xbec49f83550876)) (q (w 0x24b62cf8b048877 0x54007834f1d11 0x2d4a4cacbfb0032 0x10ca582c6850c76) (w 0x25847764433854a 0x397a5a9c61b0f12 0x1cf45d44bfb8b5e 0x15ee39e857a9b17))) (q (q (w 0x21fa6d9cde10e79 0x3b526f0c8fb0b32 0x99c2c14c97992e 0x1622133c60b14f2) (w 0x93c2088415132a 0x1a1432f85d7160a 0xcc10d422b8456 0x76c300841506d2)) (q (w 0x20f414685bd1d5a 0x8ae342822b1062 0xbac17d8ed1091d 0x105467c827713f2) (w 0x20c441e89051d46 0x33a43a886cc8b13 0x16442c447518bae 0x36cc29385210ea2)))) (q (q (q (w 0x368c003845d1b16 0x10dc11586850cbe 0x1d462c888068b13 0x2a62d180a90e59) (w 0x157476281df1add 0x4c22e89128b47 0x26562ce887e9227 0x1674674c0cb10d1)) (q (w 0x1c0f7899499f3 0x300c1d141ef99f2 0x98c396850f0556 0x10e4001877d036e) (w 0x25844858cf903de 0x1e2449f8aa9127a 0x107c314861b0f16 0x26542b0803f0aea))) (q (q (w 0x244c42a80071226 0x146445e41b78b12 0x1e2449e89611aba 0x2eec45a82010c36) (w 0x107c00381b70d9a 0x38442db41b78b12 0xc57f877514c6 0xe31480f701c6)) (q (w 0x1e244b08ba31179 0x22d40038bbb0c36 0x30470341ef8b12 0xe3425d8d710152) (w 0x262420f89ff087e 0x98a054c5971552 0x3063be83a30a1e 0x15740db845d1e7d))))))) (q (q (q (q (q (q (w 0x167440b81ef0403 0x1e2449e841f1d7a 0x3cfc43c42638c36 0x27fc1a280a88557) (w 0x24f448586290f16 0x107c30d878912c2 0xd1679f8cf88153 0x117415580a901de)) (q (w 0x6dc2ce855d0aea 0x2202287c26303de 0x167428787759e7e 0x15740db858908ba) (w 0x17b410d450f83de 0x168c3e0856d0066 0x168e2ae8ec503be 0x7bc2ae81b70ee9))) (q (q (w 0x17b62ce845d0b12 0xaac05480030689 0x15742b0857508ba 0x242c2ce893f005a) (w 0x107c3c48961127a 0x186c3c586291552 0x143c13181b70bda 0x3a14060400383de)) (q (w 0x7bc10089948153 0x209a001c0070006 0x186c3c489611746 0x16246bd8007015e) (w 0x1e3a001c0030b22 0x126c32440c18452 0x1c46341b78c56 0x340a100c8d703df)))) (q (q (q (w 0x286a131cba313d2 0x170c1ed42ab8816 0x259a24dc09b068b 0x1654473450f860a) (w 0x17b62928d9a8b13 0x37023bac68b1a89 0x104464477d820a 0x357c481478f800e)) (q (w 0x236400388c90f1e 0x3a8c24e884c8f83 0x26940dc8ca70a46 0x1a2462e84eb10a6) (w 0x377224ec7c10902 0x3a8c291854d145a 0xe2c32e860d0b7e 0x317427581930717))) (q (q (w 0x197634487c10902 0x155c3ab84151d45 0x1a2462e84eb0cba 0x1cc232ec7c10902) (w 0x151c0c58195019a 0xe246ee418b8902 0x1954306818b1b6a 0x317427583cf07a2)) (q (w 0x62e1d284810d12 0x3bc4138bcb120d 0x15343f284fb0a4a 0x1a2424084eb1f1e) (w 0xc4c44782eb0f82 0x5ea0cac49d1192 0x6540c58ea30a46 0x12043448c5d09d6))))) (q (q (q (q (w 0x31741c5865d0f82 0x1f0427586890902 0xe946da8dea82f7 0x31b4681418b8c1a) (w 0x27641758195864e 0x241c0c584fb104e 0x62e3e086270c6a 0x27641868ee10575)) (q (w 0x5ec4818f2110a6 0x148c5b5418b8316 0x31740c58ea3061b 0x62e34587c109d6) (w 0x13ac20a8ef51d45 0x18dc78f883c8717 0x240c34585530716 0x3eba1c5c4eb02f6))) (q (q (w 0x20f44188fa10b72 0x1a2c429854b079f 0xf460bd89030316 0xf441c58543079d) (w 0x5ec481818b0d16 0xf84663417b90a6 0x3a9c11d418b87c6 0xf3e17d88588717)) (q (w 0xe2e30982a30715 0x21ba16ac2d50d21 0x15521e8c87f0082 0xc9c41643e387ea) (w 0x240a282e8893b 0x28f22a3cd1b0016 0x152e091882d1616 0x1a5232ec1ff1865)))) (q (q (q (w 0x1a2636086cb0eca 0x1cc659880031229 0x186c3c986cb141d 0x12d46124757922a) (w 0x24ac29c804907be 0x243422f8c270a7a 0x1cc4477841f1176 0xe546b8404981da)) (q (w 0xe8a1cac90f094e 0x13f41ca87d91882 0x1d5c07680490a06 0x1e444c4893d1326) (w 0x243430d878b0f12 0x1cc4477841f1176 0x3c6c48a4049922a 0x24644ca873111de))) (q (q (w 0x25bc4164395922a 0x24f44b08b150aee 0x186c39888ef0f12 0x245448c8395120a) (w 0x32e41258a5c872b 0x218c3a98e99132e 0x218c79c80ae8497 0x92c2a0826a87bf)) (q (w 0x92e1ef81d903b6 0x92c52e812316b9 0x23bc431882d0a0e 0x1243f689150e62) (w 0x1b1422f4049872a 0xdbc30d8789127a 0x37842c989051d12 0x24541ca804910fe)))))) (q (q (q (q (q (w 0x12639888ef083e 0x1243988da711dd 0x2412125c87f154e 0x92e43f824b0b2a) (w 0x1992135c59510fd 0x1ce43028961093a 0x354a1cac44113be 0x251c0698181054a)) (q (w 0xe5406b80f5101e 0x8b41b483a90c82 0x37dc1aa81c9007a 0x17a45de8d331a56) (w 0x107c21b845d0c3e 0x34fc12589190a0a 0x157439888ef0092 0x241447d80cb112e))) (q (q (w 0x60643f859b04d6 0x42c125ccbd101d 0x9ae39888ef01ae 0xe5634085d716cd) (w 0x23bc06b80fd0495 0x4dc0b1424b8e62 0x26da125c7ed0496 0x1634091840307ce)) (q (w 0xd447d8163016e 0x22ec00e81e10072 0x1cc447785630a0a 0x1fb404182910436) (w 0x1d4a01cc0490302 0x29fc125803903fa 0x158c3f681810106 0x3b3c05440398092)))) (q (q (q (w 0x2c5448d8371071a 0x262449e896115ee 0x103c29e875d0eb6 0x14f205bc505083e) (w 0x3cd4696890510ca 0x23bc20f845d10c6 0x1db2125c1810e62 0x92c091882d1a5a)) (q (w 0x23bc2b185050072 0x12201cc0490e62 0xe4429b424b8c3e 0x262449e875d162a) (w 0x2c521efc5050e72 0x10f41c683971322 0xe36282841f07be 0x12201cc0390495))) (q (q (w 0x4c405b424b9926 0x1f24696882d0eda 0xe34261880f0352 0x1cc447788bb121a) (w 0x1fb401c824b1232 0x3bc3988f4a8073 0x51c24840398072 0x188c398843708ba)) (q (w 0x4dc74c40b78092 0x9ac5bf824b9166 0x324c48c80b70fda 0x12401c8181183e) (w 0x1264ca89148073 0xba205bc2690525 0xb1402441818226 0x1260c081130496))))) (q (q (q (q (w 0xa7408780ff1e8d 0x2eec2d180ae8303 0x92e4ca804910c6 0x238412586ad1229) (w 0x12602488d10072 0x10fc21084231c0d 0x1d4491424b8886 0x53c3d3815484d3)) (q (w 0xe362828e1a84d7 0xe5e2608449110d 0x1c721efc36308b5 0xa4419f87bd0e86) (w 0x10f6598888b04ee 0x307a224c50d149d 0xe5e598888b072e 0x206424ec3270891))) (q (q (w 0x222a2a0c6290a6f 0x18a41cb8b310a6e 0x18a424e45379132 0x39b44858c308aef) (w 0x24fc49e89611c4e 0x1d943ae875b0e3e 0x1c9c29e45a38c52 0x25dc73646658a0a)) (q (w 0xe32362c2ff04fa 0x1a52393ce2713d2 0x1cc638b871d1326 0x221c60f84c10a81) (w 0x2722a0cb311116 0x37a4530875d0c06 0x122c2a0409d8a0e 0x324c44c45418c46)))) (q (q (q (w 0x7d410545418a82 0x9ac3938c390052 0x3cd2000c0010dca 0x2aec00088691dfa) (w 0xe8c385872f18c6 0x264c213853d080a 0x1c7c36586e91472 0x1eb43d784b7098a)) (q (w 0x172c70f89810f62 0x226431485051a4e 0x224441b8889043e 0x222c3eb8c1f1106) (w 0x3b7a000c5751662 0x222c657875b12c2 0x7d660f88871662 0x7d2105c75d0555))) (q (q (w 0x222c311847d153a 0x87c00088991662 0x28e41c884648003 0x141438889290f5a) (w 0x3ba40918899063a 0x187c0ff8f350d02 0x307c598888b106e 0x21a20faca991112)) (q (w 0x22a418e8a83087a 0x328c2eb839519a2 0x2cc44458c1f0d02 0x188c23e8887072e) (w 0x2cc4527888a84d7 0x2a7460f8629072e 0x9ac44c8b311116 0x9ac44c8b110c16)))))))) (q (q (q (q (q (q (q (w 0x184c2ae81f50c16 0x62a087d70002 0x29820fac35d0415 0x24ba105c4fd084a) (w 0x2064095849d0992 0x10dc64988990c52 0x224422e889d0922 0x1f5c3118c1f1106)) (q (w 0x4598888b0a82 0x429b88888003 0x397a000cc93183e 0x44a9426b8492) (w 0x4670435d9132 0x2b2416843958ac2 0x8ec2188141054a 0x20dc0f081db0f06))) (q (q (w 0x225c5888d4e872f 0x3c442e58397133a 0x22342ae8d1f1b72 0xd7444481ff072a) (w 0xd7600088951132 0xe560008cf91129 0x22321cbc35d111a 0x16641cb443d99f2)) (q (w 0x444a835d10d2 0xe5e2918e1286bb 0x8241ca453786fe 0x82400088951ee6) (w 0x2f040f08bb8872b 0x1f5c79c8001112a 0xe54434883706ba 0x1aa41c58bb886bb)))) (q (q (q (w 0xe54434835d1b32 0xd760008895106e 0x444a8e971771 0x3dc41aec35d03fe) (w 0x14fa1cac001112a 0xe5421e45418992 0xd761ae8001112a 0x3bba1cac9b5195d)) (q (w 0x2aec0aa81530252 0x10f65f083a30e5e 0x123a354c4050a79 0x6000889506ba) (w 0x2f7c1558cdd0879 0x1f6084807c86bb 0x14fa21ec36f1659 0x123e26483011702))) (q (q (w 0xcec12d819f044d 0x1b966048d4d0682 0x2f605280bd0341 0x1912374c02106f9) (w 0xef62628535077a 0x24dc09584270dd1 0x4ac23245358a0e 0x1ba625b8a308c8b)) (q (w 0x16aa388c4e51afd 0x15cc46b43fd87fa 0x1d0e3458a028b57 0x309c29e82411905) (w 0x25bc6078a010652 0x1c7c4b089931a06 0x2e943c987890f22 0x37242fe4757864e))))) (q (q (q (q (w 0x149c2ee84110cee 0x2d8c26b84e718d6 0x18d44238f1f0b72 0x1e9e2938ef28f07) (w 0x1ef626b84e718d5 0x1f06290852718d5 0x34823ebc107188d 0x11ec34d48198aba)) (q (w 0x20de2838a148d37 0x2822426c4c311a1 0x1040f748538d16 0x2156172823a83df) (w 0xf7a432c52b17c9 0x4f468b486989c2 0x1cae39580009107 0x632443c29d1bad))) (q (q (w 0x26241828a670c06 0x2226260853f0eba 0x222e470803911a1 0x258a21fc4c1087d) (w 0x181c4cc488d8c52 0x3bc4938f2d0d86 0x22462828c9c911f 0x141467f8603149d)) (q (w 0x225e2948dec912b 0x3e0244ccd5b1431 0x267c28783050992 0xa6471c450f8c36) (w 0x22a62928d8a913b 0x242e471800311a5 0x244e40080030ffd 0x248e026804b059d)))) (q (q (q (w 0x249e46c80031191 0xc0c72f82470569 0x140628083a28607 0x24be216814516fd) (w 0x1ffa4a9c0490fd9 0x1bfa4b1c4c10992 0x1e3c46c4967984e 0x25de7a188d48f1f)) (q (w 0xad24c0c1ef11ad 0xab24c3ca73130e 0x1eb43558a391546 0x3e124c8ce1f0f62) (w 0x389c4d389b9080a 0x265e1768bb4932b 0x1e041558bdd132a 0x1b2c4ea871d0eca))) (q (q (w 0x3bc0aa86c30d92 0x389c37a499580ea 0x1c74054878111d6 0x1a2420589d512c2) (w 0x3e1436186c10d92 0x23ae282807502aa 0x26667138eb31ad9 0x25844c98c270151)) (q (w 0x266438b871d0e62 0x3ac06d869f0d42 0x238428287b911d6 0x22ec4ca88d108fa) (w 0x9d447040a9921a 0x1df406b8c3b11d6 0x17ec21584dd08aa 0x2bcc4ca880f11a2)))))) (q (q (q (q (q (w 0x172c2ba80750152 0x246448688bb0bb2 0x15ac2b681c9043e 0x1574693861f0bd2) (w 0x2a643f80cb0002 0x188c16284851115 0xe2e1c5865c8bf7 0x17ec3f680a90c46)) (q (w 0x2a62ae8c670cb2 0x187c2f88f590715 0x34ea1c5c55d18ce 0x30ec18e8205189a) (w 0x414a82a5155a 0x276a32cc1c90196 0x2ae440f81e30896 0x3360a080c5019a))) (q (q (w 0xb2c18e8baf1af1 0x1964795834d019a 0xf403086291dfe 0x15ac2b68bbd140e) (w 0xe2c10f85cb0bd2 0x455f855d1a4e 0x3bfc41040cd8196 0x336066861e8897)) (q (w 0x334421847d1c45 0x3360658001157e 0x1fbc421ceff0f9d 0x2656000848b11d7) (w 0x26544cfc7f90fb9 0x37a470f882e932b 0xd54704875d0f56 0x172c30f85e90ad6)))) (q (q (q (w 0x13042ae821f1a4e 0x17a6065800105f6 0x32c10f88eb0001 0x23ae054855d019a) (w 0x23ac242844b11c5 0x87c06689950bd2 0x32c00080a90aba 0x33625586408153)) (q (w 0x1fb2054c0a90c45 0x3bf44ad44ab8bf6 0x17ee7d585388bd3 0x354a054caf10151) (w 0x9d461d82a50862 0xe2c31148eb8aba 0x256e31489868717 0x29ca1b2c365001d))) (q (q (w 0x98c40f49878c0a 0x269e59888ee932b 0x23524dac2a50595 0x98c41149b7800e) (w 0x23c44efc2fb13b7 0x4243847d11aa 0x269c2ae821f0196 0x121470749ff95e2)) (q (w 0x1aac4b082b51d6e 0x18a453987a50f36 0x447888c505f6 0x1fbc07788d29407) (w 0x1e6c49e89610fa2 0xad4302860714e6 0x1fba3e8c2fb055a 0x25843648ba31846))))) (q (q (q (q (w 0x79a503c7010e0e 0x1f443808a0712c2 0x1f46314892083cf 0x256a0f3c1e711c6) (w 0x79c417881f1cea 0x1234240800105f6 0x371c2d781c91406 0x157410f80cb1a66)) (q (w 0x79e4ff8af1134e 0x1e6c240c9611bfd 0x269c598821f11e2 0x185a246c55d15e2) (w 0x251c32080d30cb2 0x21041b480d70752 0x2ef40e4803d045a 0x29cc2d7856d1bee))) (q (q (w 0xbec46a841f091a 0x231425788030c52 0x2cc42ae821f11e2 0x269c0f3835513fe) (w 0x34e065800115e2 0x1f8475b8a0b1525 0x231417d80d30d5a 0x79c1aa8b3110e6)) (q (w 0x269c065800113fe 0x33466240d395e2 0x15b401e88eb19da 0x87c11685bd0ad6) (w 0x28a46c240cd8aba 0x37dc11d85bb0546 0x319c0658b9d019a 0x2d5c4258af10aba)))) (q (q (q (w 0x276c46a40cd81a6 0x23c417d80cd03cf 0x2bc44d380d316ae 0x32c000855d043e) (w 0xe2c68f40a98152 0x11b42f440a98152 0xb2416786130f52 0x3c12066c62303fe)) (q (w 0x109c6b140d3883e 0xe2e17f86f4843f 0x11b60918b8d1049 0x2612246c987055d) (w 0x98c4124641890e 0x9f413c8c8c8cb3 0x21062838c3d0682 0x52455d83f70e5d))) (q (q (w 0x4ac41b48eb81b6 0x24861548ab0906f 0x1f843f487190f69 0xbec4a488c50d5a) (w 0x2bc44d38c9311e2 0x2a447282fb03ce 0x324c4788af1134e 0x27440628f4683cf)) (q (w 0xa742f88dc913c6 0x11923dacee5046e 0x14641b787ad1472 0x296c46a8c971746) (w 0x12c1a980c50282 0x208c32e87b50432 0x8dc5a28ee50246 0x2c6c14e884b03fe))))))) (q (q (q (q (q (q (w 0x324c478862315e2 0x2a4472864f0c3e 0x3a0f3c1e70002 0x79a327c4e909b2) (w 0x14144c541e79662 0x168c3324947883e 0x7444d08c8c8b47 0xbec5f783250642)) (q (w 0x31443988d7883a3 0x36c350869f0746 0x18a44a281d101d6 0x272425b85050f72) (w 0x251437441d185f6 0x387c1c686950a72 0x1e6c4b086290a0a 0x1722332c7a31326))) (q (q (w 0x199473645c98bb6 0x1cc65a41d183a2 0x235c61b85a88d2b 0x25844cd8e1f10e2) (w 0x1e943cd87a10d56 0x1ba617d84c1171e 0x2a9a4adc59b10fd 0x1e7443849858152)) (q (w 0x1d743d58adc8f3b 0x3ac1bd869e930f 0xad449686f31372 0x261c4ea893f0b5a) (w 0x1b143938945096e 0x18a417d8ad50186 0xd1c00081cf0a0a 0x181c1d085a2868f)))) (q (q (q (w 0x27542d685a90d22 0x1b144a285a1130e 0x1c9c0e783471322 0x18a417d80c3096e) (w 0x387a1a3c5050002 0x1c2c518899913d2 0x1de44cc437b8e4e 0x1cc43448f850176)) (q (w 0x12dc1bd8405029a 0x1ee445388f5098a 0x417d83470186 0x53603a85050c52) (w 0xd1e2ec837f0b0d 0xdee14e81190a8d 0xd3a1d0cac103cd 0x1ea413a85f11b4a))) (q (q (w 0x347430f81e71a4e 0x386c16a86488a8f 0x25843d189291c3e 0x2a242d9873913de) (w 0x251c20f84050b4e 0xb5626086290a0a 0xb2418e84491041 0x1ba2224c4c10c52)) (q (w 0x349c2f480010b96 0x79c0548613053a 0x7fc2cd88708b0f 0x161c0f384490d5a) (w 0x2a435688d70d5a 0xe8621b83a08893 0x1fda2c3cc99102d 0xbac18082bd1a6e))))) (q (q (q (q (w 0x2ac414e82570b0e 0x79c260859b0faa 0x95c1a9865c8b47 0x347414e8b450c46) (w 0x2afc3e7425783fe 0x79c12b80011dfe 0x21d41dc87e28b4f 0x11241d085a70b46)) (q (w 0xee21d0c0a903ce 0x205a224c1e70152 0x252443745a39dfe 0x267a224c3a10892) (w 0x1e741d084491292 0x325c52d44498152 0x12c760810700ce 0x211c6e887b50432))) (q (q (w 0x2d1411b8ee504ae 0x1a1c0f38001053a 0x207a033c1ff0c3e 0x3bfc41082379292) (w 0x11241d081e700ce 0x187c343898480cf 0x152c13b8da48743 0x22b46cc80ef1d82)) (q (w 0x3474309800111a2 0x7fc2a382571292 0x1ab43f683a110fe 0x1a1c033886311c2) (w 0x2a1c76140678c3e 0x1b043ad8ceb0f92 0x14140ff8c4b1e6a 0x19c22e84ab1c46)))) (q (q (q (w 0x256c0f3861f0d0e 0x187c34380a911f6 0x21e40e888748743 0x1c5c6f141d18c52) (w 0x19c0f38c4b019a 0x21ac0e840cd8742 0x2a42ba814d019a 0x79c03382a90742)) (q (w 0x3bfc16287ce819b 0x53606683a103ce 0x1e6c07b8c7907cd 0x2a843248a5306ee) (w 0xb40a6899f0982 0x19c2828575019a 0xbec0f38eff0c52 0x75c2e440cd8742))) (q (q (w 0x12441bd8e03199a 0x1a1c0f385330152 0x188c14e8e230c3e 0x11b443d82e8829b) (w 0x107c16a81e3100a 0x51c16281eb133e 0x19c28280a90aea 0xa741d0862903ce)) (q (w 0x32da0e8c0cd0002 0xb5614e82e916e2 0x28e44c98ea508c9 0xfdc58c87ad0f5e) (w 0x199473682d50246 0x15d43fd88051012 0x5340f186290a0a 0x431181d10922)))))) (q (q (q (q (q (w 0x14141d08629019a 0x14cc054806708ba 0x4545e9406783ce 0x27a449440cd8ffe) (w 0x1fb20e8cd79029b 0x95c44042d59086 0x2a455f83b90002 0x1a04033856303ce)) (q (w 0x344212bc45d0c3e 0x107c54489890eba 0x1ab43fc88e31d72 0x2a447e81e7058a) (w 0xdde30f868100ce 0x1a0403380a91439 0x2ce404240a98c3e 0x336479a82910096))) (q (q (w 0x234c030847d0426 0x7fc1bb862313ca 0x1a0403380a91102 0x95c24840a98c3e) (w 0xddc3f780a9086e 0x187c34080670c46 0xe2033c1e70a66 0x123a054c00712ba)) (q (w 0xb6c4dc41e7836e 0x1f403b835084af 0x13f4144407782ca 0x10a423e845280fb) (w 0x3c12a83de82cb 0x24fc38e8c1884ab 0xa2617f86c30d92 0xdde314849d1041)))) (q (q (q (w 0x23121bdc0071041 0x226400043a1936e 0x8d6215823487bf 0x196a224c4c10aed) (w 0x136c2158d53056e 0xd6443742b78c6e 0x124633d8a4288db 0x21fa255c00f19e1)) (q (w 0x3a445a545479d6a 0x20022a5cbf30236 0x5425545a78602 0x16a664385388957) (w 0x29ba2e4c5d31bb1 0x2afc46145d385da 0x214460045e991aa 0x54c06d8aba8be3))) (q (q (w 0x199655d81528cbb 0x13e2362c3551051 0xe942a685550356 0x13943be44f9875e) (w 0x118c7ce874a8dd3 0x21dc1ba841f1cce 0x254757472780ce 0x15143dd8087014e)) (q (w 0x2e5429385210a86 0x2b9439e8d431b5a 0x431086bd053a 0x1b2c39380d701de) (w 0x1a0c73384630e96 0x21dc1ba841f1066 0x3aba043c7d500ce 0x3c1c22940958a52))))) (q (q (q (q (w 0x118e2838cd4814f 0x22a1cf6f0001 0x3ac0a8454595c2 0x149c532415180da) (w 0x1542310c5550aae 0x10445328eaf0a42 0x1b32290cb3b0c42 0x3d6a310c831173a)) (q (w 0x24c05980ad009e 0x14343ab40b387fa 0x53c61680bc87fb 0x1b40328abb1bbe) (w 0x9ae1358c50817b 0x2520dbc1b71701 0x20cc6098d831996 0x21dc033887c812b))) (q (q (w 0x1c9e30d887c8d07 0xbec08cc1190001 0x214a3abc6430a8e 0x3c1c6994779882a) (w 0x370c339479d8b72 0x27cc7cf47a98bbe 0x22023dac6350ce6 0x127440b45a38b46)) (q (w 0x21bc27781b88ff3 0x264c6818caf0a8e 0x24a43d887af0e3e 0x205c29783270a1a) (w 0xea41d285331066 0x1fee43f8c931102 0x3e6a3fcc6290ff1 0x1ffe438871b160e)))) (q (q (q (w 0x1ffc19d831d1729 0x1d5c4d78d390faa 0x1ffe000843701ae 0xbac6818c931101) (w 0x414e82bd102e 0x48c17448098ffe 0x1fec404887e9087 0x214616287d49013)) (q (w 0x54c1fb88611b39 0x2c1c42888431a96 0x202438b871b127a 0x21e443580010ffe) (w 0x1fec43883b710fe 0x348a404c06710ee 0x107422c885386c2 0x20a244cc9dd10f7))) (q (q (w 0x74c4ea887506c2 0x3ac5928ad30d86 0xe8c397890f1576 0xbec1db887910d6) (w 0x74c43d891c83a7 0x21dc43084ef1132 0x12dc105482980ce 0x21ee55d8b248417)) (q (w 0x22661d1872f121e 0x1992354c5030d51 0x264c354872f1132 0x20a43d287a30d96) (w 0xedc43c886b10c2 0x19c43b83750416 0x53c47581529053 0x218409381d290c3))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c49f875b0d52 0x20a43a58745127a 0x21e443583750416 0x74e0338877076e) (w 0x49c6f3801f0e7d 0x5546588a13025a 0x1b0c3ae86d5029e 0x1324073869900de)) (q (w 0xa5c12d893a803f 0x12dc6bc83410c0e 0x24f438e82af070e 0x1b0436489d50d32) (w 0x3e6c414c2fb0d86 0x7c3fb81d301ae 0x19c43b887910d6 0x95a00fc2fb076e))) (q (q (w 0x96c27e85030486 0xd046588a13030e 0x1c643ae86d50676 0xbec264869900de) (w 0x13bc429845a83a7 0x74c3fb810d04af 0x21dc1db887910d6 0x7c3ea848b00ce)) (q (w 0xbec04e881690a7 0x18ac27e81e290c3 0x37c078886106fa 0x19c43b88790992) (w 0x13f412b87f689fb 0x19c43b83b701ae 0x214c00f87d50916 0x1fec43f880910e2)))) (q (q (q (w 0x205c4218d0a803f 0x130420f82578002 0x21c400f886f10fe 0x18ac1be48098ff6) (w 0x205c283809d0186 0xbec52980e301ee 0x21dc1db88791012 0x21bc43f84c100ce)) (q (w 0x2763fd8871003e 0x2a44c4875d145d 0x2071c8710982 0x35c07140f78216) (w 0x214e17d8a529013 0x7c43788090139 0x32c200fc87f0ff6 0x42c3fb854703ce))) (q (q (w 0x1e8c48e88530002 0x27bc38f893d0eba 0x2a43a087391312 0x21fc435841f0982) (w 0x27606b806710ee 0x1b5429f83bf0311 0x74c34c806f0eba 0x1d5c08687f70992)) (q (w 0x21ac04e886f135e 0x27606b887f10f2 0x363c75785290b45 0x10a44368d9b027a) (w 0x161a054c86f135e 0x14ac1c041d38982 0x74c44088971d5e 0x3fc2a38735027a))))) (q (q (q (q (w 0x214c000810f0216 0x21c424280a90982 0x35c00f887f013a 0x28dc3fc8880813b) (w 0x42e43f84c10153 0x340c193850d0299 0x22020a6c757102e 0x21bc0a681d3946e)) (q (w 0x2085c87f0216 0x25b418e814d924a 0x21c40958507190a 0x35c071886f0eae) (w 0x131434c4587902e 0x1ffc2d1c6c31052 0x19c43b887910d6 0x38c437875710e2))) (q (q (w 0x48c2c340e381ae 0x38e06b80e3029e 0x1c7c36d894d0269 0x108c21082ff05e2) (w 0x32fc53487651956 0x6422c3c4c1195e 0x1d04209871f156e 0x1074217843f1d5e)) (q (w 0x60c2c384fb08f2 0x2e4c5a3804d00a6 0x3a0c5bc8207007e 0x21ac492829d063a) (w 0x117406b806710f2 0x21bc2608ab101c6 0x2bb43dd81230faa 0x11f406b886f0982)))) (q (q (q (w 0x2743ea80e30216 0x270a2c3c87f003e 0x1014361828918b6 0x53c301842108da) (w 0x161c7968d570be2 0x130406b887910d6 0x38c085847d10de 0xa2643f809d0faa)) (q (w 0xa241ab840b13c1 0x42c23e886f0982 0x35c04e87d501c6 0x1214054409d90fe) (w 0x2a6437887f0982 0x1a0414e8ae51b15 0x2ac4419846b01c7 0xba426085771102))) (q (q (w 0x2ac42bb8881146e 0x1f5440b886f0982 0x2a604e887f0152 0x42e1d785291465) (w 0x21fa144cc9f0151 0x2a465384b30ff2 0x2a61448881013a 0x2982144c2a10001)) (q (w 0x13ec17d82a19a0e 0xdd44218a4c86af 0x1086000806710ee 0x21fc259837506ae) (w 0x21dc0548871013a 0x31d21abc4fb00ce 0x1b2c36d8817017a 0x103c3a586b30e3e)))))) (q (q (q (q (q (w 0x24cc23283a30e5e 0xdd41fb84c50dde 0x1f544218d4b0842 0x21e44358001058a) (w 0x2f627d806710ee 0x24d409588eb12d9 0x25b447589328843 0x161e414815488db)) (q (w 0x1634520835f0739 0x108440b435f8ebe 0xdd410582a1098a 0x21e4435848b0faa) (w 0xbec27d806710ee 0x13141be846c8843 0x33fc06d80eb06fb 0x21ac7338d4b12da))) (q (q (w 0x13ec033887710f2 0x156444e446d85f6 0x8fc4dc81d50c5a 0x1b8c07c8299055a) (w 0x1cd22f8c3a30d76 0x17c4359c01d19f6 0x19c43b887910d6 0xaba2f8c7d505f6)) (q (w 0x17c4371c3871f12 0x1aac19d834104b6 0x13143a587450e3e 0x352c67f84610992) (w 0x118617d887910d6 0xcec1a0825b0dc5 0x1b8e49e891a8be3 0x21e443585f10e02)))) (q (q (q (w 0x13ec438806710ee 0x1c5a2f8c455083a 0x107403388770dc6 0x12dc06146e388aa) (w 0x1b8c2f847358c56 0x13ec17d873510e2 0x13143528c268be3 0x17c617d84fb0be2)) (q (w 0x74e26289c903a5 0x13f435d86b301f1 0x17c405d81d30746 0x21e443584610e6a) (w 0x185417d843709f6 0x10b423687d507ba 0x3abc4388455083a 0x2f421084550856))) (q (q (w 0x27400f887f06ae 0x3a3a00fc0a910e2 0x29a427b85fb047e 0x342c098823905f6) (w 0x2f62608853083e 0x13ec43c886b102e 0x21bc20f84c104ae 0x21c404e887f003e)) (q (w 0x38c440401f8152 0xa7415e82eb04c6 0xdf2071c8330002 0x19c43b887910d6) (w 0x25b407580db0e6a 0x341c40940f985f6 0x141c17d812b01f2 0x38c05e886f10a2))))) (q (q (q (q (w 0x21e443588170a0e 0x38e58e8a20817b 0x2f207cc98915ed 0x2740548871003e) (w 0x2cf4000401f90fe 0x193c7978120813b 0x181453740bd89ca 0x21a2090c2f914da)) (q (w 0x232a098c4890222 0xe1a0e9c90d0082 0x8fc758423981ce 0xbdc124834114e6) (w 0x3b5c1808ea0847f 0x1d043d28a8e8493 0x95c36b818884af 0xc3c0004357899a))) (q (q (w 0x75e0eb8000861f 0x215fc2bf0001 0x44c00042bd857a 0xb0616080008227) (w 0x472161c2c30001 0x454000411d8552 0x40e0818000822b 0x207fc0ff0001)) (q (w 0x43c0004107820e 0x46e08d8000821f 0x20eec1dd0001 0xa7c000429d853a) (w 0xc2e1858000853f 0x20efc1df0001 0xaa40f441e583ca 0xc66154831883d3)))) (q (q (q (w 0x2189c3130001 0x2b1400043118622 0x108652f800086fb 0x2184c3090001) (w 0x2d9400044618d7a 0x13f65b6800088db 0x22f8cae50001 0x2924000464f94b6)) (q (w 0x1aee5bf80008d67 0x235ecb770001 0x2d3400046e396f2 0x1fe65b480008eaf) (w 0x23fdcbdb0001 0x315c00047ff9166 0x204e63480009013 0x2414cc490001))) (q (q (w 0x333400047bf8f7e 0x214665b80009087 0x2430cb950001 0x351c00048699b7a) (w 0x886110800090db 0x244bc9c70001 0x380c00047878f0e 0x22764a880009133)) (q (w 0x23f9c7f30001 0x3ec00048b393fa 0x23ae1548dcc81f7 0x247ecb7d0001) (w 0xaa475b491d9d06 0x24b676d8000924b 0x249dcee50001 0x15a400049459da2))))))) (q (q (q (q (q (q (w 0x251e1548df68ad3 0x24a6cf290001 0xaa44e54951970e 0x25761548f9e92b7) (w 0x2e42326c2a90c99 0xae400049858552 0x1c615480708573 0x24c3ccfd0001)) (q (w 0xaa410a498b9d16 0x26867308000842b 0x24d7cf790001 0xaa438449b79382) (w 0x27061548c068e13 0x2238c2a908e1 0x2ad400042e985d2 0x257e4af8000938f))) (q (q (w 0x2065c0cb0001 0x60400040498092 0x221e44380008303 0x24a9c9530001) (w 0x1f5c00049cb9f16 0x33606680008faf 0x2497c92f0001 0xadc00048199032)) (q (w 0x62a58000856f 0x2f22a5c2a90f69 0x181c57340bd8552 0x9401182a98882) (w 0x1ed66f98162804b 0x274646780671191 0x34ba4edcef90881 0xf2c2b940e981d2)))) (q (q (q (w 0xac24f0c5bb0c02 0x2a0c5f449e381ae 0x10475d49e98b06 0xdee1bd881e93e7) (w 0x27f64e8800711b1 0x29a0bfc4a902fd 0x5b2053c47b0852 0xbc41c5416d8912)) (q (w 0x24f4583821e8717 0x314210fc7170e36 0x1cbc10f833b1caa 0x131c25c85050e16) (w 0x1cfc07286e68953 0xc846288ad11cca 0xcec72a8e27114a 0x141425487310d12))) (q (q (w 0x1c346138c3081cb 0x1b2c34489610eca 0x12a67138e550d82 0x240a06cc0d90dcd) (w 0xcec18e858f037e 0x35cc62c88f905d6 0x32c448a85390966 0x1b2c2548765122e)) (q (w 0x22dc484821f1ac6 0x180c0f1421f81b2 0x275449f848c8953 0x12e67128916891b) (w 0x38ba263c6990f15 0x14a433846e78c52 0xfac30d470d8c76 0x295c6d589a4914b))))) (q (q (q (q (w 0x309c39747758eea 0x1cfe075873f13ff 0x119a01cc0070071 0x4fc1744a038d1a) (w 0xf8e29283e2940f 0x2c22489c9131019 0x155a504c9d51312 0xe9a2abcb4f1e76)) (q (w 0x16da084c10901fa 0xbec3248a73078e 0x283e6528c8c8b6f 0x286e033859511b1) (w 0x237a510cc351371 0x13041bb4a298ec2 0x188c46f43779186 0x86c0e482b2945b))) (q (q (w 0x3d4578829111c2 0x9ba517c4c305f2 0xd45fc80ad0826 0x72415980d70f6a) (w 0x238410d82fb0982 0x6a4578829114fe 0x330c0418a2f1002 0x28a446a8a2d028e)) (q (w 0x2bc447040ad91be 0x51c66184c104df 0x237c5168a2911aa 0x2a241aa85aa8827) (w 0x16bc3ae898915b6 0x6344a08e210c06 0x237a2d5c40f05f6 0x76c2d547b595e2)))) (q (q (q (w 0x262452e8a8911ae 0x180c314875d11c6 0x238417d818d1c42 0x211c6f984130f6a) (w 0x51c46f8a2d1986 0x235405687c3081e 0x7842d544139452 0x1d744c48a8911ae)) (q (w 0x13040c68e210c06 0x104c137840f05f6 0x51c46f8a2d1986 0x28a446a80ad0f86) (w 0x272c6f989bc815b 0xba2209c29d021e 0x2b420987ff1be6 0x21c450d88de815b))) (q (q (w 0x37242fc40ad815a 0x10ec70444139626 0x10ee260885305f6 0x2b44a2859d10e1) (w 0x164c46c45ab85d6 0xff430d45f98196 0x26f614482bc908f 0x365c2d589f90159)) (q (w 0x16ae3c38fa503be 0x2b42d585f910e1 0x17e639d882a8b57 0x79a3c3cdf91019) (w 0x151c3fb85390a06 0x1a620f3c87110e6 0x12aa4e5c3050992 0x5f2215c42d0856)))))) (q (q (q (q (q (w 0x7942b9417d80b2 0x2ae449444ab8b7a 0x28a618e873d00c2 0x14d2516c73d0ce5) (w 0x14141e0453596de 0x3b1a1e0c961127a 0x79a517c6350cd6 0x1e4438f893f1326)) (q (w 0x21f430d87930f16 0x21cc435887f003e 0x14cc0c1887f0992 0xf4601c83d083cf) (w 0xcec3c5893f04d5 0x9ae30d87930e3e 0x191c3018e19102d 0x30f440b4a33848a))) (q (q (w 0x20d451986f31493 0xc0419d87b904b6 0x1c7c4358879146a 0x1e2c49f87930d96) (w 0x186c3c4893d084e 0x2d4c1e846f387a2 0x28c20380aa9467 0x3abc58288308157)) (q (w 0x128a51ac3b7080f 0x5d4212862b097a 0x2240558a351372 0x2b446be831700d2) (w 0x96c13f831d187a 0x27e419d88170f76 0x22043428521035e 0x32c4439897b1466)))) (q (q (q (w 0x264c37987d50602 0x1e4438f86b5127a 0xf4430d87930f12 0x1fdc21b886b10f2) (w 0x188422b8eae80d3 0x1d3a044c8310d9a 0x390a055c5130a36 0x147c6aa8455018a)) (q (w 0x22453280791c02 0x11ec21488330c42 0x3163428d7c80f3 0x2584776834b1101) (w 0x21c41e8861b0f12 0x144e27284a380f2 0x2e3c3138edd1101 0x1e2c49f8547142e))) (q (q (w 0x20c403484fb0c36 0xf4428984a30966 0x128e03c88710082 0x144e03c8a3310e1) (w 0x22042518415080d 0x27c43dd44078a26 0x205c0d581ad0faa 0x101c2a684fb00d2)) (q (w 0x21c430d87930d96 0x14842518a6500f2 0x101e28988810d0a 0x1a1433b85d71061) (w 0x1a427d8e6b1102 0x1042a3833b063a 0x1e4c38f84890faa 0x1e443884070c36))))) (q (q (q (q (w 0x20ec12780b680d3 0xfe41f880c51072 0x1a147448b210bae 0x20c436685131102) (w 0x1a603484e500f2 0x186c3c889930d51 0x39c203cc06910e6 0xe8c73384650042)) (q (w 0x109c29c8c27096e 0x1b2c1e8886b10f2 0x264c3c4893d0f26 0x1a4439861b0f22) (w 0x1a44398a9500f2 0x22041fe88168043 0x17c44358879107e 0x1a4439861b0226))) (q (q (w 0x843ea829d1066 0x2efc07d82ba80f3 0x1fdc4218b5b00f2 0x17c4514804103ce) (w 0x1f544438113053a 0x186c3c489610042 0x11741e8806910e6 0xa0a010c4371066)) (q (w 0x1bdc03cc9b90812 0x1cd461e869d04b6 0x8fc72c833b184e 0x205c28382fb1a52) (w 0x1c7c1e8886b10f2 0x1e2c49f87930d56 0x21cc30d87911326 0x14ea010c02100d2)))) (q (q (q (w 0x75427d85b100f2 0x1a7436f86f70e8e 0xcec1a083231d1e 0x1e4c3c8871f1326) (w 0x84438886b10f2 0x186c03488730992 0x272c3828e1501e2 0x143c3ea84c905f6)) (q (w 0x205c671806910e6 0xbd432486050c56 0x1a443984c91ba6 0x364c757407985f6) (w 0x434682852b0a52 0x84438842908fe 0x156c66e8226816f 0x323417d8a73142e))) (q (q (w 0x7520f3c25b0dea 0x310c07588770b16 0x181431389c5055e 0x2b4427d86df03ce) (w 0x22044358879191a 0xbec1a0825b063a 0x2924439823f1af2 0x1c7c4c980b70faa)) (q (w 0x275430d87930f22 0x220403c87f719c6 0x30e4510407980d2 0x27e426284b7048a) (w 0xbec5c78a731dee 0x25843c9871f0c52 0x186c3c889930f12 0x13fc25b8538816f)))))))) (q (q (q (q (q (q (w 0xaee286832883cf 0x21cc4358879016d 0x332203cc07900d2 0x32c41842f589de) (w 0x310a194c00906d6 0xb0c2af830f0e7a 0xca41d98c3b1842 0x18ec294897f135e)) (q (w 0x10a441983af0752 0x8443888290232 0x840448870861f 0x220403c830f0113) (w 0x1a44398817108e 0x22203cc87910d6 0x32c203cc07909ba 0x1c7c4c9848f07c2))) (q (q (w 0x186c66b87930f22 0x151c26486490c56 0x21cc43580790fee 0x1e64c7864300d2) (w 0x1e443f84f10129 0x205a187c02110e2 0x21ac43c8329908e 0x220403488730753)) (q (w 0x304c60b430f861e 0x18cc09a4095812a 0x1e4c03680650d56 0x3b3430d8c1d1a5e) (w 0x22021e8c2f901ce 0x21c443583d1012a 0x1fdc03c887f0042 0x1a60348873061e)))) (q (q (q (w 0x16e404ac2b71339 0x21fc36688310112 0xada034c06900f2 0x18dc392865b00e2) (w 0x16e44ce855d09b6 0x21fc36688310112 0x1a43ea847f00f2 0x21f2010c02110e2)) (q (w 0x7a034c0211662 0x21cc010887d15e2 0x27dc393402180d2 0x1a657d89290f5a) (w 0xbac3138195102d 0xea44398d6119de 0x21f4034887f0b72 0x3684054887280d3))) (q (q (w 0x21c420f891a80e3 0x186c43e8af100e2 0x8443789f71472 0x21fc57d892880f3) (w 0x21f2044c0790f5a 0x2a643c886b0652 0xc4a15bc08915e2 0x39bc30282eb1272)) (q (w 0x36246b0430f8cc2 0x1c6c04482b710e6 0x32bc43f407980f2 0x1e444c988811ae6) (w 0x8443780790c36 0x14a42e28eae8113 0x124421a896b0a56 0x20cc044887d003e))))) (q (q (q (q (w 0x22603c88810042 0x10d433f85251485 0x21f215bc0211066 0x21cc2ba8da11062) (w 0x3bc7d643298112 0x3bc36283aa8753 0x21f21e8c93f05f6 0x8443780030ec2)) (q (w 0x334c04387f687e3 0x1d144c483f10faa 0xc43e837508be 0x21fc1948871083e) (w 0x22040448873056e 0x1e6010886f00f2 0x2c1434287db1d5d 0xc4388b9d0bae))) (q (q (w 0x19c43e802110de 0x21dc03380688113 0xe54437406980f2 0x10ec67142b78042) (w 0x21fc15b88728653 0x1a44408d730112 0x1e443b806710fa 0x21f419480ca80d3)) (q (w 0x21fc010886f00ce 0x2b8c6b9888080f3 0x8ea044c06900f2 0x3abc2ae869314b2) (w 0xdfc41985bd0b76 0x251a15bc55d0b02 0xf453580cb1ad2 0x8415b856b0ada)))) (q (q (q (w 0x120c68242b78aba 0x1e2c35583d0872b 0x1542203c61b0f26 0x120c0d5854f0bde) (w 0x10241e887d48813 0x186c3c9878b0d56 0x1a427d84af0fee 0x84437806710fa)) (q (w 0xade15b808910e6 0xaa21e8c95b1ac1 0x15ac2b683550392 0xf4443f42a981de) (w 0x33a40448873056e 0x1c657880708113 0x3d46c0860700c5 0x1c42c8887c80c7))) (q (q (w 0x21ca038c08910ee 0x21c40348003152a 0x226010886f00e2 0x27bc38f87a30dc9) (w 0x2aac2668b0104ae 0x21e43fb8e870a8e 0x844378039083e 0x197c1f880870faa)) (q (w 0x21cc437887100d2 0x10d4044887d003e 0x2202044c02100e2 0x1c443880891dd6) (w 0x2e0c01c406980d2 0x226540803880e3 0x1fdc2578ce91061 0x844378b3110fa)))))) (q (q (q (q (q (w 0xc5ce8870856f 0x844378b3110fa 0x21fc27384d71d5e 0x21f44188069056e) (w 0xbec50342b79662 0xf4603484b31666 0x34941e88da110f9 0x21fc29184830702)) (q (w 0x13a426c8eaf09d6 0xf8a1e8c2b700d2 0x13a426c8eaf0d0a 0x22040d5848300d2) (w 0xadc1f8887107a2 0x1f544908ce887a3 0x21bc25984eb10fe 0x21f468980690042))) (q (q (w 0x205a1f1c2b707a2 0x21fc04388811e0a 0x107c3ea806909d6 0xf8c438802110de) (w 0xf8c6d083d1056e 0x190c03c8872810f 0x7c43e8831010e 0x7e04388730c86)) (q (w 0x16e435985df0825 0x18d4419867b16c6 0x1aca03cc01f10fe 0x19f45b185b90f52) (w 0x1e444c9853f0806 0x20cc03c887d0c36 0x21c43980690966 0x1e600f887f0c6a)))) (q (q (q (w 0xcec15bc31d1829 0x282429c871909f6 0x21bc07a82f9065a 0x304c75743d18042) (w 0xf443fb84df09e6 0x21cc03484b300f2 0xe4438887f010e 0x86010886f003e)) (q (w 0x220404380a910e5 0x7c43f8af10042 0xf8417d81b6803f 0x1a656182c08043) (w 0x21d4366858d0d05 0x139c4eb401f803e 0x21e69e88de80f3 0x2a63cb80671d45))) (q (q (w 0x253a0dbc59513a1 0x147c3cb43d18802 0xfc62c789d087c7 0x3a4422d879905d1) (w 0xe4a204c8870226 0x1a7c4cc43938106 0x373c164442797aa 0x173428a83e8886b)) (q (w 0x62e4b0893d0316 0xb42ba88a50195 0xc742cb87e3110a 0x11964a2801e87d3) (w 0x1fe2247c62b1ec9 0x21645e281d705d6 0x22141e780cb0bea 0x1fbc3e9873d063a))))) (q (q (q (q (w 0x33746a043e987d2 0xb7c18c44a3991a 0x13662608ad68633 0x13764b1884d101d) (w 0x13ce469800711c5 0x186c30189c30f15 0xbec77d450f9ab2 0x1ac5694513883e)) (q (w 0x28c0d2406b81d6 0xbac42d40a38a36 0x237c345878311c6 0x2e9a28ac82115e2) (w 0x2084300852184ee 0x14546b087bd0822 0x1a2c3c185b911c6 0x319228acaf111be))) (q (q (w 0xe8c135838b1816 0x18a420681e70e16 0x1e244b087930e3e 0x9ae30d87911326) (w 0x7a10dc21b003d 0x185415e41df83be 0x3fc14482be8a8f 0x163e07f89bc8a9b)) (q (w 0x11d22e2c13f0dc5 0x4f40b4804f0a8e 0x151e30782bc88eb 0x340204fc6db013d) (w 0x267c46745ef8a0e 0x1ee03d801e8beb 0x5b20f5c29d03d5 0x85c00f416d821a)))) (q (q (q (w 0x23b45e389fa842f 0x2734541462180ce 0x15747b346338ce6 0x188603388ed0c42) (w 0xd04190827d0de9 0x19267138e4f0676 0x14562cb851511ad 0xcec11c825b0f29)) (q (w 0x1e4c021871f0d56 0x186c60e8d2f13f2 0x31aa330c0e705f2 0x23621ecc4a507b2) (w 0x7dc21a44a580ce 0x1ffc2a2802f0d66 0x1bc221ac1dd053a 0x4ec00d879905ae))) (q (q (w 0x10541a24673826e 0x32c413409b8136 0x20ac00f859302b6 0x8ea0adc82d15e2) (w 0x25140eb855f147e 0x1b8c49d86b306fa 0x10d440e81410862 0x27cc410815b115a)) (w 0x20b440a8af11056 0x2a441ec415b853a 0x316433e88091346 0x1a2c4b11b66))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990910679572586548),(1,123703179010133),(2,8781713153955353460868),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1376296),(16,940931148534572090232270241845),(18,841892317138354110433968857093),(21,11363505130768278126597),(22,548888),(27,14228693133),(28,8322211925),(32,139102516093015),(34,32038674262801896899411984),(35,10551960982613777399815),(36,138548733771828),(46,69823804943402543954854023),(48,139649050722388),(49,841892323448041415722658078749),(51,2040039),(52,841856052795360005665344487476),(53,2213848002167801323525),(55,15790975927630359339028),(56,572004987136368669),(59,35893435875760034625076810092987433105),(60,1153060607928934588),(61,84121834545192),(62,1540284404982276118),(67,103372308125947652242915350),(68,47834460495901),(74,76473265994285508911079476),(76,1013422626637553797),(77,8302025737800416338077),(78,12617556020),(79,589386673684719498422297142695471054200836),(81,86442881931259165720920081),(83,69219305198682468769243342),(84,981897982155620454),(85,21103644606216729521894477578664927260),(86,117658012811350),(87,138553901154425),(89,69520577224711166858862737),(91,940872817863892785662557438005),(94,68010231742031315801907253),(96,138551150108828),(97,4612235510914550038588),(98,140202833731774),(99,9445872500154973249752),(100,571997517233665424539738456211),(101,15504023604),(102,7822090597270244720668),(103,127008962617540),(104,1139534965237276850),(105,4686035992510107738137),(108,423386195674996755),(112,67704531835337500025757721),(113,4685936917166730756156),(114,21103644608692004916113428338297774105),(116,544982286102372374),(121,126454307004444),(123,86321931657268),(124,1878054376632369229),(125,125904350126132),(127,84122639949876),(129,86321663205428),(131,117107988783156),(132,7563894739682481840262),(133,1148544363515281623),(135,84122639835188),(137,117108257234996),(138,86321663090740),(140,117108525670452),(141,117107988668468),(142,5756068780064155664437),(144,4612122901679660310548),(152,1013427027905290373),(153,125359358795872),(154,25994340227052891329839108),(156,972895730300821651),(165,1896029188494884872),(166,12751913012),(168,1261037034399776773),(173,8321925150),(178,1121517267924459716),(182,1013427025019642009),(186,2150128559605231334346751075393563),(189,1139537164662710374),(190,109414159106183),(191,121508518396059),(192,896305396557455412),(197,124826276911211768623784006),(198,4612235510914415722556),(199,9334710100518767632471),(200,62870636581021727692275848),(202,572024229194072095),(204,7637744768020833730696),(219,116556286296105),(220,9187478468785342161058),(221,572010483016966175),(222,130857387212950),(223,140204712976574),(226,117108928127037),(227,15369609379),(232,572025878461530165),(233,558512881428783188),(234,10773348923201055662084),(235,95119098552372),(238,92919806599220),(239,125905154768936),(241,563017030140936221),(242,125905692565556),(243,1585336896212181083),(244,774711505958502453),(245,127003861770292),(246,1026915284316102788),(247,1139536058171293783),(248,9371905340287721914396),(249,116561924366501),(250,563005485268770893),(256,1139536064413335652),(259,1035923583082487942),(261,563003285842878534),(262,1153060608063275196),(266,1139537709519003701),(267,91270472073256),(269,96768030212136),(271,8052730667180552387098780100698137),(272,689132665597231156),(274,572023678968258585),(275,38085074311363110877102110),(277,1148541614266097785),(279,126459139350649),(281,1144052860663316655),(282,986407079945412756),(283,136903626752030),(284,11807303344999421419545),(285,102266259734690),(287,114859760166774358537576493),(292,9298140911131769929789),(293,102762605791365006471888902),(295,140753461969069),(298,65894427121817113412665477),(299,15938549880221713530900),(305,572025877991751711),(306,136354743648359),(307,77078282337941328869294242),(308,3579091739244912386068),(309,314474553374939047715848863761),(311,136903559970902),(312,8486074287140672864309),(313,5030510527697029477226265910714449),(314,127008761372807),(322,193522435891277),(324,12013690932),(325,1540300897656692758),(333,32038858743756181790359570),(334,1466420),(335,12550823988),(336,37782510954696409709330492),(339,7748474768760792842387),(340,841892322710063564733951680537),(341,193520556744781),(345,37782326446705681499455508),(347,140204712902719),(348,5192923327529778987907505672716340),(349,1720444883153936415),(350,103366039601204),(351,97867541938228),(352,846774597487591476),(353,103365100077108),(354,16711852185),(362,9297843630118472687640),(363,1013427027301343385),(364,1135025313731870844),(366,126035017979635242799374362),(368,74957828498608792896086041),(369,1585406721173233756),(372,10067542068),(375,14906410421716353663005),(378,64382863906313925882445969),(385,114859316629765052390809620),(387,307041168527758110209454997532),(388,851275997957562420),(389,139100906020916),(390,9445746396616225120463),(391,520002637065065695352271441937351114924057),(392,139100905906228),(393,139100905775156),(395,14648255077280829923332),(396,1135012122142801973),(397,1010196854899879905402200621122),(404,8449171802239359688757),(405,14093884489946221633567),(406,1589824000480419869),(410,9150157086440144248924),(412,14020966716627682312237),(417,80273342496835),(418,631425892489687800337608130612),(419,127008023109798),(421,1148541614803321039),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(427,4612068857383009550348),(430,871594416375427377095166386201),(431,7160492806367435854482355118997508),(434,1031444175261311109),(436,116561924366468),(437,125358017388676),(438,125358554259588),(443,7896161296496068403286),(445,139102583947294),(446,12617809972),(448,8191327264457945718919),(449,7748727289405614060789395989651518),(451,1441321209106374676),(452,126457663250566),(453,1842040974185308206),(454,14093884498192760496175),(455,1026900988382969977),(457,76472970765273749857050711),(458,1013431976379170969),(459,1013428127551504537),(464,1139533865390080096),(465,15053020595190753755202),(467,923326993851793540),(468,1261054628464893969),(469,15384967400829514850329),(470,932334193106534532),(472,1148556458747240655),(473,986377388634980484),(474,119860593524899),(476,1026874047126118425),(477,2515281262251981731508037960089628),(478,114860939934234693262360653),(480,15237582622516415488022),(482,85837127740363342447091732),(487,68727597416501),(488,76473708689113429878972536),(491,14499438108649850052614),(495,65289927318511755197464628),(497,74961702855361106359713912),(498,139654687866976),(499,1022576859608056048777880059908),(500,860271100101074968),(501,113945944534679554886189109),(503,124825649582289029129879566),(504,954829098478895145),(505,1148557007093473442),(506,9445881502405955821775),(507,53332153065494),(510,113945944516667357480370207),(511,1076479072627450006),(512,1139534415078359193),(515,8449171802238554120217),(516,8117540287060575985716),(518,1585335794821341201),(521,77380661434355422500200610),(528,139098758094900),(531,53174799220554466331786296190658822150),(533,117112150016204),(537,986374640124461203),(540,66526158282805),(541,15385615950514420883509),(542,7342241041083630084118),(543,12544348973407935283220),(546,5111783781967674704429161278636185),(548,572025878663045151),(549,7895778489426351145013),(555,8523427206229543993549),(560,11007066164),(561,544988887400505375),(562,125906698272808),(563,140754200223897),(566,7969952822025031721012),(568,534854479835226631924347887669),(570,65289927205902523059724340),(576,15238019481027998384215),(582,15385147566804842225684),(583,1711436583985127484),(584,9408979025201693687970),(589,8117504253867792375965),(590,572024229395660831),(593,58488567378209362450399145763029745695),(594,136903559790678),(595,66522131382280),(596,563003286044172317),(597,125907236134964),(598,1148538315932745878),(599,68725181423645),(604,76775939671073148889374740),(611,13909408032111985074196),(616,551314261484843848226273820464185927213077),(618,9150598491986426708088),(620,4612231013362437890068),(622,1135023664799686749),(633,1144053407936053374),(634,980554901272097694702830632989),(635,436900847075950640),(636,5192920848324896140774745310879897),(638,968391031027605556),(640,1010191112170186327141122588703),(647,4612231013362102345796),(649,314474552821451150513767096351),(650,1139534415145148502),(654,2555846082063747991168796903096350),(656,97315302875167),(662,139104932765849),(666,6937277362911205783907758458003481),(667,1040455223410811033),(672,1585335794821365789),(673,527425932572828993108897931316),(674,103366039478324),(675,138001326964788),(676,1585336894333091871),(677,633902378470239605728480559157),(678,90170222338100),(683,5192923331156408854785504388055160),(685,15053034108739421585474),(687,15436906723),(689,141303955308668),(690,9445746397715736240273),(691,8523409190731657134287),(692,139102516387892),(699,572025878663102495),(701,1148520720860758178),(702,9371806272641328963731),(703,572025880273846364),(707,170158797820741757707687475583432677031944),(708,126458870366249),(711,103364361871412),(721,46691668915620048241965111133765804052),(722,876630),(723,963856090553565245),(724,4685968444013859799102),(725,1031441972680376372),(726,1387177408666705956),(731,114861382656092462492590124),(738,118209245290548),(740,38386973864497126689980463),(745,279255616047169556),(746,1860056472005304351),(753,1148544913740849359),(754,9445881522749269713084),(755,1144045712428351662),(756,67707742059714627722715161),(757,8818611144054810575064),(758,9408852906269715611783),(759,3800466178931396591647),(760,97868145918004),(762,116556286296088),(764,74958086852117661351600188),(765,37782510954696407897251876),(772,1927607717301207090),(784,1148544913808031840),(793,11807069268883231588557),(799,991299),(800,140204444491989),(802,12617996332615759814681),(804,15090877874001274118185),(806,9372085527150213128245),(807,9298019298545446846516),(812,8412287323490419925052),(814,119996218070699937080983573),(816,36573917050352873370755076),(818,14647975838706609340434),(825,68008054787536537946587164),(828,9408965508355497230498),(836,1265581320789745743),(840,4095636594410358423596),(842,3579091732646768836625),(843,12986944727638283509791),(844,15385147558008749203476),(845,9445746396066402181280),(846,1751958533391613983),(847,1823994134176776196),(848,1842008532686258180),(849,1932183892480761948),(850,13023964316573926596628),(851,2213848007114865426452),(852,193520556761167),(853,3547445),(854,16711868569),(857,1139514621251829812),(859,15089733919008555704326),(860,138553902006396),(861,139648044269620),(862,9445881522745175719988),(863,4686035998008270356542),(868,3514649),(869,3547417),(871,9445746397716004708497),(872,3350811),(873,37782732284096246259638301),(874,3514653),(875,3547421),(876,3383583),(877,3547423),(878,3219749),(879,3252517),(881,11745280052),(883,63473212974265539158703144723340951583),(884,1013428677709635731),(885,1769972931565568044),(886,14352044320389790793794),(887,3579091736498750930966),(888,954847243776589908),(893,1176501089039917271056484411686916),(894,3350833),(895,2515281262251981731506388558430236),(897,125358352932996),(898,15385147558008749203492),(900,4624924244112600370573806167687221),(901,14942340130748496445506),(902,1153061708313092311),(903,1135033558257049641),(904,68010268680586249578455185),(905,15238019481026521989207),(906,14093884496543895789647),(911,3547457),(912,3318109),(916,3481929),(917,1148555904158957620),(918,1878068121400131634),(919,14610298737421724516418),(920,1445725305884565583),(921,80273342496875),(922,563003286044237884),(923,1026900988382969956),(925,4686035995259021262879),(926,140200551743650),(927,3925075450783760369066426662858031348259635206),(929,1139541562978214096),(931,122060220833945),(932,4686035992509906731039),(934,954843394345042004),(936,126454307168284),(937,1134987379439861884),(939,7969795168547397214260),(940,1143994578694602878),(944,16711950489),(945,963850593599782998),(947,1035908187637710950),(948,684627416702812184),(949,1153060607593250989),(950,4685909891720205819926),(954,1139534415213011132),(955,139103322087600),(956,1139534415682797773),(957,1008886589873487968),(958,990910679572783251),(959,8117414155484079988869),(960,1387137825308483604),(962,657604719426961424),(963,9150287691928849621045),(966,3121529),(967,1139537163924217958),(971,1117012568181407864),(972,887298197302730884),(974,9335092958719668560078),(975,1116976830361927800),(979,9445881507354093674656),(980,9445881521099062771887),(985,3514711),(986,139102583193686),(987,1139534415213011092),(988,51682885181447),(991,1026939476591665204),(992,9408852910117939150934),(1000,572025879400980511),(1003,9298118361792853803060),(1004,123314344747336099095494722),(1005,1153052361860325581),(1012,15385039467769401614361),(1016,959350843268907036),(1017,1153060607123234868),(1018,1153061709319733421),(1021,9335025395928627650612),(1022,140204712976546),(1029,309517049934616048952525709337),(1032,1135032458745421865),(1033,140204712501300),(1036,127008962355252),(1038,80273342496798),(1050,122414069709916001290829830),(1051,3579060207450451075097),(1052,9408852909568585605265),(1053,1148544913673683120),(1054,15436906617),(1055,1148515773058400406),(1056,58492522495126516876928229925802287135),(1057,7859114711802325475380),(1058,3468379728164115685401),(1059,4686017988557764313119),(1060,1126026365982359730),(1063,1335320),(1064,959348643239198748),(1065,563000536660877332),(1066,1130507421997170850),(1067,1139537714687484116),(1070,3579060207449779937300),(1072,12751790132),(1074,9408956492909435781240),(1076,968358592548855860),(1078,1031422181739896884),(1085,119996218070699937080950789),(1089,8523368657784918974599),(1090,126454038732824),(1091,117108995465268),(1092,4612122914325856165917),(1093,138552828133500),(1094,4686036004055584063548),(1095,37782510914142569163333654),(1096,4686035998007800537108),(1097,1540300898462031959),(1098,4685909894469454905366),(1099,990910129816936500),(1100,117108995498036),(1102,1153060607593127988),(1104,1139534415682314385),(1108,9445881507353757843618),(1111,4612122915424159653917),(1112,32947139744644019507281964),(1113,7859209280796557885492),(1114,139653278580857),(1116,1116972980930379896),(1118,15301812254),(1120,125358553636948),(1126,14906410421716219543593),(1134,1338760365869130634451910846971913),(1141,103915594154037),(1147,68727597301805),(1150,9335182999372375965748),(1152,1148557008301646014),(1157,9371959417022582866041),(1159,15089828501747556081668),(1161,9150598488138068492316),(1165,1540287703718486098),(1166,11141300276),(1167,626473226892776360600414953525),(1169,12751806599),(1170,8264825944947502260245),(1171,8486515701484524347494),(1173,1540282755446382614),(1174,5608481308422950846488),(1175,628938225347585880804062969908),(1176,3468379737509561810964),(1177,3468379737509561810952),(1178,3579060201952221798408),(1179,12618009843414641926169),(1182,3383639),(1183,3416445),(1184,4612172460519632535612),(1185,4686036004055785652309),(1188,16711868629),(1189,130857387319462),(1190,139098758209588),(1191,1139547059529613432),(1192,77078171616901607065583668),(1193,138546787024920),(1194,1540282755446104086),(1195,1130524467246309524),(1196,77380587570808037050065044),(1198,860291444220592181),(1199,1031441424602669108),(1200,3383679),(1201,954848891298914397),(1202,38388006873161902319960095),(1203,479138177808791629520348145696749822427164),(1204,1387154318519672857),(1205,1148557009912430812),(1206,28412966764657727445843988),(1207,1720444884026662943),(1208,1697925787183579189),(1209,3800443658184345960468),(1210,27807507699143586152136724),(1211,1139533865389334624),(1212,4612122915425703157785),(1214,124830114018639879542071318),(1216,1139536064412590180),(1217,210562987049040),(1218,9334737104521325355032),(1219,9445872497402972487732),(1220,3416405),(1221,6567730009708702441524),(1222,139103590695108),(1224,2576175537922622588514282166984740),(1225,3514721),(1226,7821991513130841833532),(1227,1387155418434150425),(1228,14906410433264178602025),(1229,3449173),(1230,139103724937380),(1231,136903425425432),(1232,959370086669557812),(1234,1139534415213011140),(1235,138555176222816),(1236,1148557008301686972),(1237,1035953273654157408),(1238,77380587570812985120424005),(1239,137454121795636),(1240,9150274193224595308596),(1241,1153060608197492924),(1242,12751913107),(1243,117110606028852),(1244,262470492037476332793191841836),(1245,9408965499556988289186),(1247,15235268758),(1248,9297843628468399939605),(1250,563016477431971876),(1251,959348643239198744),(1252,4686035998008136097852),(1253,15385147560757058314260),(1255,1116971880478351369),(1256,116556286443604),(1257,105015374389413),(1258,3416373),(1260,1153060606586618013),(1261,462804790350076150147787017919178610221062),(1262,1540287703248683030),(1263,8264713370900475076661),(1264,1153047412446986404),(1265,1387190602403561508),(1266,15503483006),(1267,9297731038480131874841),(1268,77380034145966727443644582),(1269,572025877991653407),(1270,270245118056202276),(1272,1261055726500126737),(1274,125354527105048),(1276,8120664112),(1277,125359358943328),(1278,9335088446873300566118),(1279,980554900497293909560847351874),(1280,1720444883154198590),(1281,136904298913945),(1282,999917878961815702),(1284,15384998935372755279892),(1285,15384967400829514850324),(1286,9445881522746249461917),(1287,551315923019910383822771350907974771392556),(1288,15237582613719651172374),(1289,85838345315539249942134796),(1290,3579091732647842619414),(1292,972895731307806868),(1293,136903559659561),(1294,139653278580777),(1295,1121519466880598168),(1297,572025878327296031),(1298,1148557005885292701),(1299,262463237855234218180017823750),(1301,13023838211936069525533),(1302,9445881521099196694690),(1303,9408979010907908071586),(1304,274854729019115366590001463342),(1307,17114800344),(1308,3449175),(1309,3137879),(1310,175930383663135),(1312,3449161),(1313,9445881522747390787746),(1314,1711498158918287452),(1315,1139514621251829917),(1317,959382182504931349),(1318,3579091739247999762454),(1319,4686022487209388245054),(1320,572024229395562527),(1322,137454121795771),(1323,1139534415213011077),(1324,124259512541371),(1328,3579091739247999860806),(1332,436900847075967036),(1333,116562259910788),(1334,563017030140674077),(1335,279256165802983444),(1336,9445804942310728138925),(1337,1711436586065690677),(1338,140754200223957),(1339,28412966764657727714304022),(1340,1148555905367113890),(1341,563017030878871612),(1342,137454121820307),(1346,238045945298952),(1348,1531279404817883218),(1349,15302156409),(1350,14056873898312282120217),(1352,1153061709319626942),(1355,563000536660877337),(1357,153934379556884),(1359,8412287321291396669465),(1360,4686035998007800537158),(1362,1157562007659970644),(1365,12544348967910376710169),(1367,391842307055493139),(1369,1139532216055480348),(1372,139652338819167),(1373,1787965337627672585),(1374,1148541614467629209),(1375,563003285439946777),(1379,4612235524108890841148),(1381,1062975419295621284),(1382,153940822007828),(1383,139103590695076),(1384,1783483730447679532),(1385,2213847999418284015624),(1388,1711436584052219964),(1389,15385147558010427047996),(1391,15384967400829044949012),(1396,3579091736498079473686),(1397,140204712927439),(1399,1031448573710205077),(1400,2072825),(1401,238710573406298120),(1402,1265562078530797588),(1403,1531277205324841037),(1404,1585320401457291293),(1406,572025878327058461),(1407,20771337599837721755763337266649415684),(1409,1540300898059345987),(1410,140203236532443),(1411,3449113),(1414,9335169515514951745656),(1415,117656267702335),(1417,1153061709319880894),(1419,117661570228358),(1422,15237582618667923464254),(1423,954832946501247060),(1424,1148544913942167758),(1425,1477288985042141192),(1427,1031448573777313925),(1428,176481749901320),(1429,270242368672964630),(1430,3579082729298824781846),(1431,140754200305877),(1432,2040033),(1433,572025880273715260),(1434,17047216301),(1435,127008962560166),(1436,117657945956485),(1437,9445746394417000456352),(1439,118761685827731),(1440,1117010915222388856),(1441,968378385436033177),(1443,13356122247),(1444,314470321470415540720478142508),(1447,9445746394417134690464),(1448,389300641935232441916208542080267184160785),(1450,972865490711134341),(1451,16711950552),(1452,9150598491985956544632),(1453,127006345150639),(1455,1013431976379195542),(1456,1144040764491153529),(1457,1153060609606852796),(1465,139650796069038),(1466,16040476847),(1469,572017632124321840),(1474,4686035996356855169072),(1476,8301827554674377588872),(1477,4686022481711024300057),(1478,4686035992509906411542),(1479,1711437685778513980),(1483,9335065929974743187604),(1484,4612122919273994035229),(1485,1153061708312854707),(1486,127008962699471),(1487,77379554481079015601078406),(1488,4686035992508430155807),(1489,1720444885033213983),(1490,8120680496),(1492,9445881505702812680354),(1493,1135033560404377661),(1494,29058646064),(1496,14093884498192089202719),(1497,572025877857296413),(1499,4686035992507154948113),(1501,138553766936697),(1505,9445795929612505972911),(1508,9445872506201682968733),(1509,4685896366076104794132),(1510,6493974569610130817105),(1511,12544240884268098887705),(1512,3394583752915957219336),(1514,1261037035473543173),(1515,1585320401323122719),(1516,572010485097603134),(1519,1585320401255964703),(1521,38386973864499874327928857),(1523,633902378470284645574051872888),(1525,136347965653055),(1526,1116962534630105183),(1527,4685896367176086364180),(1528,1148548762098712766),(1530,572010484359102495),(1531,1022438075987951764),(1533,1711498159052529724),(1534,119996218156275477900419097),(1535,153934379556886),(1538,990910679573217301),(1540,208915598639163),(1541,1720444884831576111),(1542,1261090910469521416),(1543,1720444882952527919),(1544,1261055726500126728),(1545,140204712845519),(1549,1153035866635477154),(1550,66522131365896),(1552,8449599695888791535749),(1553,1261055727171264537),(1555,193520556818509),(1556,1639370194458026028),(1557,15238051027666000945239),(1559,990910129817288852),(1560,63473212927221098099327446318045315116),(1562,14094897809210108289103),(1564,175930384293947),(1565,108312969494662),(1566,175930249535519),(1567,1819512527466668073),(1570,28412966877251568299925529),(1575,1153060606586519697),(1576,1819524075560099884),(1577,125358687854678),(1578,140204712624301),(1580,140204712886460),(1581,269902968788186869195566759980),(1582,9445872500154771898583),(1583,194065480204296),(1584,96725430024618897746141209),(1587,15503999151),(1591,314468810091802611547632033836),(1592,1711471770773463132),(1593,136354743648297),(1595,74961592143371466978656376),(1597,999917329072046230),(1598,572024229194088508),(1599,4686022485557973049373),(1600,1040450275608535175),(1602,279256163923705876),(1604,9335169515514481582200),(1605,76473265944715673285705885),(1607,139653413634174),(1608,139104932782293),(1609,2089209),(1610,1144052852139499615),(1613,977398225181523992),(1614,4612122919274128515092),(1615,140204444410069),(1616,138004683088038),(1618,122408425186410819356295234),(1619,1121517267924459668),(1620,3726481016211514793992),(1622,9408965495159814340742),(1623,1585335794821480533),(1624,1585335794821480477),(1625,16711950549),(1626,3579091732646768836616),(1629,38386973864499872247554073),(1631,3579091739247865643028),(1632,3800466176179530096665),(1633,1121515609998917656),(1636,66498484090639526938181777),(1637,140204712829133),(1639,572017632325533727),(1645,130307430326404),(1646,193520556695583),(1647,1585336894332993567),(1650,9150292209824074612856),(1651,4564077015301645584507787325751447),(1653,193520556818449),(1654,968382232652865668),(1655,1139548160517742812),(1657,9335065929974743072916),(1658,1153060609606852828),(1659,569517707998579912017085382804),(1663,3579091739247999860758),(1665,175930383761439),(1668,972895727280791687),(1669,3579082729299630088214),(1670,1035946126090641542),(1671,69521204589670402033369222),(1674,8153897781426362400790),(1676,37782510954696409709248534),(1678,14429765779),(1684,1585320400987488287),(1685,129757876101284),(1687,66522131382292),(1688,37782732329137192617812028),(1689,129757876101316),(1690,972895731307823254),(1700,972895731307823239),(1701,563003285842878486),(1702,1711543788650594349),(1704,9371981930071911170222),(1706,990910679573217413),(1711,139104932864213),(1712,1139536614907412668),(1713,983009019209995691254937231378),(1714,1148557008704413871),(1715,4611924729000525725704),(1716,130855843766437),(1717,139104932864215),(1721,140204712960220),(1722,89618654371940),(1723,1153061709118496990),(1724,175930249560117),(1725,139653412798585),(1729,1148557008100360354),(1730,1008926177124515936),(1731,9335178530960543547549),(1733,1153061707238965410),(1734,3210102802479491235860),(1735,972895731106570390),(1736,122060287959187),(1738,136903694204995),(1742,262470492037476332790977019913),(1743,136354877866025),(1744,16711950551),(1745,10939777145),(1748,1153060608667254963),(1750,153933305790481),(1751,66498779337617298539855896),(1752,1139528917520195737),(1755,11363757328498919055401),(1757,9187514498681872752846),(1759,77380661308244735987212496),(1762,8302007728900203028615),(1764,105016045478050),(1765,193520556679197),(1768,136903560691796),(1769,1711436585126035509),(1770,262463237929012188375112933380),(1772,4685968444013859700798),(1773,7563957791726800871560),(1775,14647012049144898576388),(1778,1153061706299728048),(1779,119687567288493311217205314),(1781,69521425955105635693084806),(1783,140203236311206),(1784,972885831676248197),(1785,84122774044758),(1786,11141300371),(1788,9150157083689821315101),(1789,175926021627933),(1790,972894631259168916),(1794,4686036005155297280085),(1795,32039855016569794759639046),(1796,15385147560759206117436),(1797,981897982155882520),(1798,9445881522748464136354),(1803,235859270705246),(1806,12618144951404268347417),(1807,14093884498193632993367),(1808,193520556802065),(1811,175930383654953),(1812,118209446723737),(1813,972865490711109768),(1814,118207835963539),(1816,139103590449189),(1817,7969952794534355206277),(1818,1387141674538803220),(1819,1013428127954141332),(1821,6936696433977169444957),(1822,77379554490085665703985309),(1823,972895727750684808),(1824,66498963746517840032841861),(1826,116561924366473),(1827,3468379745757778141209),(1828,11363464594523139940357),(1831,1842030525804879918),(1832,2150175606465360032561456914800686),(1834,175924880678941),(1835,126457663250599),(1836,68727597342768),(1837,1387199398966370354),(1838,12545173132139743846429),(1839,1711437685778645052),(1844,1860043276791988246),(1846,1711436586065633325),(1849,208915598762037),(1852,125909249695949),(1853,74957828471584446353129497),(1854,32039855025580842439712786),(1860,140203236565190),(1863,1783483730783207455),(1865,125354795540508),(1866,15089733919010300411908),(1867,140203236565158),(1877,125907236135076),(1881,1819512527668027438),(1884,9371513496330056687701),(1886,1540278906819698695),(1887,8412399899736201928725),(1892,1261055726500126740),(1893,8264848494286016135264),(1894,572010482547023901),(1897,136903425769556),(1900,1335446),(1905,7821991513131512922165),(1907,8701468188776658409987367395074069),(1915,14094753694022032130095),(1919,572025878662783007),(1920,126458870571104),(1921,1116958684795887703),(1923,1031444175731146949),(1925,11807060257826960539679),(1926,428359293447726618612752400430),(1928,127008761045158),(1929,9408956494009484279928),(1930,74958086838606862133903385),(1931,136354877866085),(1932,9445795929614452129967),(1933,8523156940217947791447),(1934,126458064961577),(1935,1139548160047980764),(1936,9445872513899338244253),(1939,1720506464261365885),(1944,1116958684124225559),(1945,1265568125979082774),(1947,14093997089284835434520),(1949,9335169517714511872120),(1950,3800421121490753363990),(1952,175933807050812),(1954,67704531934416691828244505),(1956,140204712960188),(1958,2535563671855448907461402672087084),(1959,15839568035),(1960,262463237929012188374643032068),(1962,139103590449315),(1963,77077507489113046001041542),(1967,1950091627557322772),(1968,1153060607593504956),(1969,1148541614467752086),(1972,524930707393739126153064914969),(1978,9150648017835143397476),(1982,9445872497402972487837),(1983,1035908187637710949),(1985,9150157083689821372469),(1986,3579091732647842619412),(1990,9372062948129247821877),(1992,1139540462795194525),(1993,7748194942240954539450896461873196),(1996,1139548709937578146),(2003,126459139260440),(2004,8707894643667500302468),(2006,153933305774097),(2008,138001461330070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730722 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e21eccbfd15a1 0x18d42f240798d16 0x232c1fe881e886b 0x147c29183b48963) (w 0x17960e28e5e876b 0x22e433bc5910ecd 0x17aa33fcda10cf7 0x19fc2bf85830966)) (q (w 0x2b3c3a981c30eb2 0x15b42d78da11172 0x11ec1da8c3b06a6 0xed61a681c706d2) (w 0xd340e18e970cfd 0x1a146df43b5876a 0x17ae2cb88b88aff 0xed61da87371b42))) (q (q (w 0x19c34685e70bed 0xe942f5834d0462 0xd8439b83d50796 0x19c7bf42318cbe) (w 0x3dfa1eac85f0797 0xe9458b81c31bde 0x219c1b08737076a 0x8c61b5834d0462)) (q (w 0x1e2c7a7893f17f5 0x63c3a9861b038a 0x32cc42f418f869a 0xd341da8763031e) (w 0x368c45c418f8462 0xd340c788670c82 0x7160e38368831f 0x63c1b6834d031e)))) (q (q (q (w 0x71e545834c831f 0xd340e3894910bd 0x30c20e3c76306da 0x3dfa0f3cc3503ce) (w 0x1cda118c73713ca 0x3c6c00f43b58796 0xed445c822f0b32 0xd3439b81c70462)) (q (w 0x17920c7c18f0ef6 0x1d4c30d878b127e 0x16bc1a98c3b159e 0x71e0c7834d1e9e) (w 0x7c30f85f30425 0x217c03387670b2a 0xd340e18f4f038e 0xd320e3cc3b031e))) (q (q (w 0x7160e3818f038a 0x7140c785611ae9 0x324c42f418f869a 0xd340e28867031e) (w 0x63c7aa8a8a831f 0x3d5439b83d50ea6 0x26320e2c753031e 0x1d4c1c7818f06a6)) (q (w 0x71c5788796838f 0xeb41d387530766 0xe40e941c7838a 0x71600b81c483a7) (w 0x1f02066c8510199 0x2aac01c422f8a4a 0xd363c789fc8463 0x36ea1dacaa10071))))) (q (q (q (q (w 0x1a143d343cb80ce 0x1796448803887ab 0x115a12ac11704a9 0x32bc01c4457874a) (w 0x17ae64e80388bcf 0x22a22fbc9790071 0x167c458467f8d0a 0x1a4e36980388d07)) (q (w 0x28c235ac2fb1315 0x167c62d46c58b42 0x123617d848c8b3f 0x3b9a366cd310071) (w 0x2c72046d38a0a 0x1b963148ef68017 0x104a03bc1a900ed 0xde40c544138cfa))) (q (q (w 0xde61228c5a8317 0x152a379c429125d 0x3b4012454b8cfa 0xa7476c883e804b) (w 0x17c442a854681db 0xa3400f45478c1e 0x7660ec801e851b 0x7a0ebc1d7003d)) (q (w 0xa1c00f42918522 0x20e041801e850f 0x7a040c081003d 0x77400f407f80fe) (w 0x7de0fb801e83bb 0x7a0fcc1f9003d 0x7fc00f41fb83f6 0x76e0ed801e83ff)))) (q (q (q (w 0x7a0f0c1e1003d 0x7f400f420f841e 0x84e109801e83fb 0x7a108c211003d) (w 0x824103401f8432 0x7b610481ec840f 0xa4a0f4c20903d1 0xbec2d142098412)) (q (w 0x47405e84528433 0x2f5a05ece3708f6 0x77c2b74293896e 0x48c447874c8b47) (w 0xd3c0e384790796 0x16121e5c3ad06a2 0xd3c33b835303fe 0x327c7b445858b3a))) (q (q (w 0x16542d183cb0a5e 0x361405481c70ed2 0xe9c1d683b31b42 0x22e41a9856f0392) (w 0x161445c86ad031e 0xf2e0a3884e8153 0x271430d860512e1 0x272233bc5af0a5f)) (q (w 0xa7442185430492 0xd440e38643031e 0x7041d683b3074e 0x35c55d85868493) (w 0x13142e684590e5e 0x2abc4e489910966 0x1bd61ba820b05f6 0xa7412482330c2d)))))) (q (q (q (q (q (w 0x382c3ac87630dea 0x111434089490ece 0x63c399834300ce 0x7240e3864306a6) (w 0xeb41d983a706a2 0x1c12119c77b0382 0x186c229878b0966 0x63c1c780a9092a)) (q (w 0x71c17d83510392 0xb22124c1c11172 0x292c15a44539736 0x72433b46f58e0a) (w 0xd4c0c7856f0ad6 0x123233bc38f038e 0x15c42d78dd31496 0x1bd649f86f50392))) (q (q (w 0x207237bc29d1341 0x1c963ac8629093a 0x1612393c5a3071d 0x1a0439245858796) (w 0x11143a684c10c4a 0x190c0c78351074e 0x1dec0a3884f0766 0x71c2c288b90ec2)) (q (w 0x1c962c687368c4b 0xdd41da8c930eb1 0x1d3431284850ec6 0x63c3b0877b088a) (w 0xd443b381c70c86 0x19c42783b3074e 0xe9e0a385851172 0xece03385950ecd)))) (q (q (q (w 0x63c05481c10add 0xd3c2c040a986a6 0x1d641a985d713ca 0x2a6054838e8383) (w 0xe9c3b48abf038d 0xd3c6d0877a869f 0x2072054c0a91172 0xbec3ac81c71446)) (q (w 0x59425981c7193e 0x596054874d031e 0xd3e30d878d016d 0x14cc124856f071d) (w 0x2a43a68353031e 0x11161d381651172 0x2f20b2c1650cf5 0x10a40c781650ace))) (q (q (w 0x11143bd847b074e 0x186a054c0a90e9a 0x22e205ec2fb098e 0x39c25980bd16ae) (w 0x71c08e801b08b6 0x4761d38769031e 0x1e4c3658ec91039 0x2d5c45c81658c36)) (q (w 0x474272845b01ae 0x1d8c1d38769031e 0x5943b4411d8152 0x22e40548763074e) (w 0x1d9a0b2c11d090e 0xd4448d81c3166e 0xd4c0c786f5083a 0x1e4c355878b05f6))))) (q (q (q (q (w 0x71c30d8789127a 0x2a43b184871172 0x154c27d838f023a 0x2a424388b9173e) (w 0x27c440e41c3823a 0xe9c3b481ad0f0a 0x10ac37a838e888b 0xd4c0c78411082a)) (q (w 0x1e2c3c986ab05f6 0x121c45c81c70c36 0x165c2db438f823a 0x1dcc3c5893f0c52) (w 0x39b42b58736890b 0x16bc1e384d1090a 0x1d643148b8f1cbe 0x11141c781c30d0a))) (q (q (w 0x1e24365893f127a 0xbec30d87930f16 0xd0c0b280e70036 0x14cc0e38353031e) (w 0x121c45c83a70ed2 0x2a60548763023a 0x139400d80e70179 0x121c45c80a90966)) (q (w 0x71c1d38769023a 0x8cc2b787248037 0x6c1a9818f0c3e 0x1d9a054c0670ece) (w 0x15bc39b858b0382 0x2a445c834f0492 0x63c0e387330686 0xe9c00d877b06a6)))) (q (q (q (w 0x2afc598877a8037 0x1da400d874d038e 0x6e33b88b9074e 0x63c1d985a30e49) (w 0x19c3b3801b06a6 0x167439340a99172 0x2a400d8353031e 0x4766058044817b)) (q (w 0x24414881ad1711 0x63e0ff821082cb 0x2cdc05741c38522 0x81438741c79776) (w 0x76c108423383fa 0xa8c1664249851a 0x13c78882490476 0x71c2ce855d00b2))) (q (q (w 0x218c1198bbb015e 0x18144f18e2c80b3 0x7240f08663017a 0x1e2410886ab12c2) (w 0x2e9430d82770f26 0x32c168831d05ce 0x160c2e58e971232 0x3c44124823b0546)) (q (w 0x842119c8630aba 0xb6441681e10a42 0x8ce74b89190466 0x48c09f84a70fd9) (w 0x347405e424980be 0x2d7a1a9c0310687 0x2584468866709f6 0x307447787891382))))))) (q (q (q (q (q (q (w 0x22ec3f688470c36 0xd0a1c7c327121a 0xe3c41643438102 0x8cc02f82490686) (w 0x160c2e583fb162e 0x32c74b855d1232 0x2eec05781c70b3a 0x1e4c0118f5e838f)) (q (w 0xbe430d8661183a 0x7f405e402381ce 0x26fc1678a7d0467 0x16602c81c68493) (w 0x243401141c783fe 0xa1c11d438f9176 0x13046e943b3851a 0x12160ff801e888b))) (q (q (w 0x121e46f83750c89 0x131e48a82fb0971 0x28321f1c52307c5 0x45c22c45538cfa) (w 0x233c1b1c42906c6 0x24ca1d2c3a51912 0xd40f445819e62 0x16ec2b883db04a6)) (q (w 0x4ec05e4253882a 0x2f21edce2b02d6 0x80c102823b02f2 0x1fb402087dc8407) (w 0x854020834c840b 0x184c1c1458588ba 0x48c16782cd063a 0x258449e81ff12fa)))) (q (q (q (w 0xf6c03d80bc8707 0xabc01481d48b47 0xbcc14b85ad0053 0x2f2312c6dd0dd6) (w 0xc9c1f540fd81fa 0x1986041816a8c8b 0x5ac0b38d0901f9 0xa6415840fd827e)) (q (w 0x4dc05e42b181b6 0x5e415346638276 0xa9e0ff8e2882f3 0x221a33bc58d11cd) (w 0x105c058467b83ba 0x1b76148821a8163 0x2c9a37acd0f1a69 0x2862387c55d03c2))) (q (q (w 0xa8c1d9472586ce 0x13f2393ce29003e 0x38cc1ed44fd86ce 0x1cce1fc8e5687b7) (w 0x1cde08781dd0585 0x34d237ac4290de9 0xd0a3a2c04b009e 0x77c15f474d83fe)) (q (w 0x81a3a7c7bf0512 0x50468e82cb04da 0x324c478426d854a 0x1ebc4118ba30ea7) (w 0x239c09189dd0f66 0x231420f803900ce 0x38ea3acc6230916 0x2cd42be89650632))))) (q (q (q (q (w 0x7dc18e8c9311e2 0x1a4c16682cb1006 0x58403d877b054a 0x11741d0806711ce) (w 0x1d6441182e905f6 0x188c24588c50072 0x1dec18e89b48633 0x85c13b81fd067a)) (q (w 0xba417d83190436 0x122c46280390eb2 0x276c56d43198c46 0x123c09785171c0e) (w 0x24fc75e89dd1236 0x1c5c38c893d1312 0x228c17482fb0632 0x107c03388e711d2))) (q (q (w 0x188c24588c50072 0x200a18cc8230eb2 0x372476584650d26 0x86c10b89bf03fa) (w 0x212c18c815f15de 0x122c462806711ce 0x57e41187590c46 0xb3c16689d3003d)) (q (w 0xe860fb823a8633 0x20fc39e82a3059e 0x123c0ed815e891f 0xe420f874911e2) (w 0xdd4311848b118a 0x1d64411806711ce 0xa3410d415f9096 0x239c0af81328a2f)))) (q (q (q (w 0x784099415f80ce 0x4ce0af806711ce 0x1d244788517091d 0x19c47383751096) (w 0x2314411841f0072 0x2043ac86230916 0x239c2ca813302be 0x4dc054413380ce)) (q (w 0x12043c4415f8276 0x122e0ef84608903 0x37d22bec6451045 0x1ec04080bd026e) (w 0x23bc240861a8c8b 0x23b4240c45d12ee 0x165c47647598266 0xbce1798e348ec7))) (q (q (w 0x6f23b3c1ff0b05 0x3c023b4c5d703fe 0x191400f477b83fe 0x191609988ed0ef6) (w 0x2f472c80fb1355 0x123c0ff81fd026e 0x23b44bb88ef1096 0x1d64478845d0266)) (q (w 0x15ec478477b84ee 0x212c1d9877b0eb2 0x23b42ce8645051a 0xf1c34141338266) (w 0x19160ff8b368af7 0x84a18cc319042d 0x1b723acc2c91b92 0xf343d4477b80fe)))))) (q (q (q (q (q (w 0x16fc21a86550d66 0x137c52144358c6a 0x4c0e246558a52 0x125c23b41c5801a) (w 0x3d5a1c4c38918f6 0x75c10d4477827e 0x7e60fc804d0476 0xfd62ee83f50bfd)) (q (w 0x114a3c1c1d70425 0x3642229c5df03ee 0xd0c05e8b3f0e66 0x58603d808102c2) (w 0x2f21a1c1fb1e21 0x3e00780150032 0x7ca00ac4e709ae 0xecc2b58acf0eee))) (q (q (w 0x26cc67a82e50c16 0x662dc8643038a 0x7a2172c76b1b15 0xa3430044d7807a) (w 0x1dae6c587338b7a 0x15ca27cc41109f1 0x17b46f5478583be 0x16ec3c245ed8a4a)) (q (w 0x93c13345bb9e0e 0x212133c5d71076 0x10446f24085805e 0x7e60fc82128f1b) (w 0x170e20a85c30bf9 0x182c270836104a5 0x1a6c59d800e84a7 0x34aa34dc47b169e)))) (q (q (q (w 0x1e9e0ed87958b7a 0x171e2e381db0ad9 0x6e03d80810035 0x75c1be47a9854a) (w 0x1b8c07686b30f67 0x3fc17447bb827e 0x1d5c2d147bd826e 0x43c11945a3853a)) (q (w 0x8ce3de82e9123a 0x24723abc1dd057d 0x1eca0a1c1fd0286 0x4cc46a43118622) (w 0x1eee1e587ba8f67 0x204c3dd86bd0689 0x1dc21a2c3cb0cfa 0x1daa35ec1d50dbe))) (q (q (w 0x2be429f84fb0806 0x12cc5128751065a 0x19f41a28d731e92 0x1e41e83cb000e) (w 0x1ef40ac81570b45 0x2ba0abc48b0466 0x20f40ab80070652 0x55e21a800e800f)) (q (w 0x71433e8c130216 0x13ec5d441598c86 0x1ccc60d832d15f2 0x3c79083cd0ea2) (w 0x19f46b98f491826 0x197c6d1883d0c6a 0x164446c41c58216 0x2bc01c81c50467))))) (q (q (q (q (w 0x1a0a0e2c83d0652 0x90c1e4825b05b6 0x284c19d8341030e 0x13643a8871f0dae) (w 0x7dc06b830904ae 0x11943ac848b05d6 0x20f40ef8597053a 0x56405782438982)) (q (w 0x125c0e2865f1b46 0x16443c741598c32 0x197c6d1824285b7 0x7140ac82db015e) (w 0x1e30c8007092e 0x1e00385911191 0x3c020acc4050d2d 0xe3c4074007800e))) (q (q (w 0x5ec40341c58fda 0x90e3bc800e82f7 0x16da16dc5bf001d 0xc741e7432d8d7a) (w 0xe3e2c88926868b 0x197c1158da30cfd 0x1e003838f000e 0x3ea2048c0911799)) (q (w 0x2624031422b8b7a 0x14a426f82e480c7 0x304c2a98a25001e 0x1a0c24642e58cfa) (w 0x75429742f385e6 0x30f474786830dbe 0x1e2c49f86ab047e 0xe3e30d87930e3e)))) (q (q (q (w 0x89c316832d0b59 0x103417980eb071e 0x96c31286f90506 0x1e444c989f90676) (w 0x1e2c49f86ab047e 0xbec30d87930e3e 0xbce0eb8516844f 0x15b41aa861300d1)) (q (w 0x4c05e40698ae6 0x10fa006c017001a 0x13044c4893f15b2 0xb1c6e482108027) (w 0xe3e3d987e0802f 0x7fc09f874d0631 0x28121e4c55d04ea 0x35ca1e5c483027e))) (q (q (w 0x7fc74b440d90ae 0x18cc0074435800e 0x7fc4a58e28887f 0x19f4386843e892f) (w 0x1c7c5dd86351826 0x1c2eb861b0f26 0x2fc423782d0887f 0x11be6f785831296)) (q (w 0x10fc0ff849707d2 0x10fe00385d7086a 0x1d9a24bc7fd1775 0x10d424b8abf0c42) (w 0x1c2eb800d087e 0x222c2068c52887f 0x121224bc0070072 0x4dc197801b0766)))))))) (q (q (q (q (q (q (q (w 0x7fc4a581bd0592 0x165c75f41bd8bae 0x13044298329037a 0x136624b8007001a) (w 0x10fc26c843513f5 0x178c20a800e886b 0x14946bb860b04ce 0x170a21fcb050d0a)) (q (w 0x19c4516822f051a 0x175c0ff85830c16 0x1c21a80030d0a 0xa74153422f801a) (w 0x16bc1aa850e854f 0x15740ef856d0ade 0x8ec14f82be886b 0x20640ef834315de))) (q (q (w 0xdf214fc00d0aba 0x50c0e081dd0eb2 0x197c14e81ff1a3a 0x13661178007001a) (w 0x7ee14381fb003d 0x22f224bc4d9092d 0x107c3b481231a16 0x8bc260843518a6)) (q (w 0x10d624b84d9000e 0x1c21a80cb13f5 0x2bac0ab4435845e 0x1c7c31941578d0a) (w 0x99c30d86850f26 0xa7c1d8800f082a 0x175c582868502ae 0x10d41178007001a)))) (q (q (q (w 0x7fc74b88c082af 0xf2a0abc157000e 0x3af47a8422f8a4a 0x1cf41d98782853f) (w 0xa740ff82c9065e 0xf2e0d48cc8865f 0x183431d8567001d 0x125e14284a2886b)) (q (w 0x2f7c1558cdd0e15 0x136609f814c8557 0x192a1e1c3c30d05 0x130449f8e091852) (w 0x55e2ce815689bf 0x1a1457580c70485 0x18ec00740c78a4a 0x149434280c50cea))) (q (q (w 0x382460483c28487 0xbec49f84c1088a 0x111612d84968787 0x128a24bc27d11ed) (w 0x1f6c00744a3863e 0x143e2eb8685160a 0x44c328847507bd 0x23721efc47f112e)) (q (w 0xde4323447580e6 0x145e06b8d2e86f3 0x360c26dc4db001d 0x11e2297cccb1826) (w 0x3a02bce5700ae 0x165c113455387ba 0x15b608b8c208acf 0x17741518e5705a1))))) (q (q (q (q (w 0x168e00686791376 0x168c7d881f714f1 0x89c44245a3801a 0x197c0578f010b2e) (w 0x16940ab87470a5e 0x2fc2113c00d08ba 0x7fc2c18059068a 0x55c29782270bae)) (q (w 0x22cc23c4227801a 0xd16006842905d2 0x50405e811b0ead 0x89c14e8143068a) (w 0xecc1fa422782ae 0x17b42ee86710c7a 0x1a1423d8429068b 0x3421f43f5801a))) (q (q (w 0xd121fac3f5087f 0x89c342847b087e 0x167400681570852 0xd166658156844f) (w 0x3a1d3c111074d 0x89c2958529068a 0xd140de80ae868b 0x3c1c61745ad801a)) (q (w 0x9543be81c08b87 0x7fc6f78469070a 0x16b40e284ef015e 0x14ac294800f02ae) (w 0x70611383450cbe 0x55c1a285bb1775 0x89c2958529001e 0x9d444241c18382)))) (q (q (q (w 0x340de8d0c868b 0x221422b89f488d3 0x1c9a234c46909df 0x3c0ab84ef00f6) (w 0x7f4113852b0a52 0x3c0ab8469001a 0x159c113852b0a52 0x11742d281c10cbe)) (q (w 0x165c22b88e48383 0x14940ab81c11e02 0x89c2958529001e 0x151c08d80bc8383) (w 0x19a40a684530282 0xcbc2af89af0cda 0x3c21485bb0286 0x704113852b0a52))) (q (q (w 0x16740e0c00d02ae 0x114e0ff8dee844f 0x69c0d280bf02ed 0x1c9c68e801a82ef) (w 0xa4424241a783fe 0x1fbc1e488b488d3 0x209a277c2271af6 0x211c2c888bd0792)) (q (w 0x13bc016845d0b4a 0x11742d288470f9e 0x322a277c4ef005a 0x215c2dc85478b8e) (w 0x22d448c855d18ce 0x11022d6c00d1af6 0x9409a84230732 0xff402186ab1312)))))) (q (q (q (q (q (w 0x34bc60e87930f16 0x2afc2d6861b0872 0x3bc22e85a5044e 0xf243e6402589de) (w 0x262472e8e930ea2 0x186c3c9878b0d56 0x16e42ae82a88733 0x1aac211c9890553)) (q (w 0x1e4c3c58e930ea2 0x71430d84390046 0x16941cc8147157e 0x12c2012c02508ba) (w 0x89c469861b1136 0x19243ec4025804a 0x19241d141c58a12 0x66a1ccc4ff0816))) (q (q (w 0x9d401b8a470212 0x16fc2ae8d3318ce 0x7cc6994037801a 0x215c4ce85b9006e) (w 0xcac4dc4037904a 0xa5c2e941099692 0x2c1c4c9835c83e7 0xe8213ac71b0e3a)) (q (w 0xb2c167823d0546 0xd7603388268657 0x26e21d0c13f0f9d 0xbac17b89d90aa6) (w 0x1c7c35583868873 0xbb47b08438870f 0x347be825905d6 0x16e42ae85468873)))) (q (q (q (w 0xd547184441801a 0x1fa450582b511f2 0x1c64258c9d501de 0xa0c5d644ef8676) (w 0x32d429e80730eca 0x1bac65284050df2 0x13bc17b8eb31372 0x22dc4848beb03e6)) (q (w 0x1b6c0bb41f381de 0x4245bd87b104ba 0x69a084c21d0b9e 0x14340844177801a) (w 0x10142e68dd8834f 0x176c481421d8a12 0x27642c68a470826 0x195447c87970b7e))) (q (q (w 0x346b9867d1826 0x87472881ba84bb 0x5dc5f589031056 0x12fc25a81f30fd6) (w 0xb9448b88b71212 0x1b443ec41f3801a 0x20ac10e850d0212 0x60c3f581771206)) (q (w 0x22dc48484bf096a 0x245c0f983250446 0x171a111c00d05ca 0x16e432d8c8b0c16) (w 0x104e0068a4711f2 0x37643d8839b1509 0x9d451e825f12de 0x88c077882b0a1a))))) (q (q (q (q (w 0x245c19288b71212 0x2bc400681f305ca 0x360c665886483e7 0x31442e44223801a) (w 0x1c847c182f71c9e 0x134c28484050eaa 0x151e45b89090dfe 0x33ac17b82ed0089)) (q (w 0x1c7c4c9833b067e 0x13fc50087b10f5e 0x13fe12f8690808b 0x2fd46ec82f705da) (w 0x20ac28683270376 0x2944313891e8aa7 0x23e42dc882b0376 0x154c11189170b1a))) (q (q (w 0x88c48b839f0816 0x154e25981f3119e 0x104c12c8beb0089 0x88c48b89090b1a) (w 0x3e6459a8fb0808b 0x3448b81bb123e 0x16fc1d28b411056 0x240c0ff83470f2e)) (q (w 0x154c2a38499008a 0x190c2598223122e 0x2bc40f988cf0306 0x7ce6fc8916808b) (w 0x31821d2c80d0446 0x104e38f86cb0d56 0x10a408088830151 0x130c1d288ce8a8f)))) (q (q (q (w 0x11602284b3101a 0x25ac248852905b5 0x11216dc00d1826 0x2d1c6a4404595e2) (w 0x233c64d87eb1a1a 0x4346d743a588ba 0x203422e84918fd6 0x1c722a9c8cf0852)) (q (w 0x1cf46bc849b1c2e 0x99224dc00d063a 0x14ac29489030b86 0x55466e8d9c8a53) (w 0x1c1c09286c91326 0xb4414a82af0d4e 0x41424d80a903fa 0xd8c29480d7089e))) (q (q (w 0x242427d886508d6 0x20ac48a82fb116e 0xd8e32e8c84820b 0xd8c092887b1bbd) (w 0x2c1c4c98cdd0e5e 0xbec6bc871b0e3a 0x168c1ee8f0c86c7 0x9921c4cc7b0712)) (q (w 0x45e48181171842 0x1d9410886ab1cb5 0x8f414682950946 0x16c2d1804f02fa) (w 0x45c5a08c7b0712 0xd8c18e8323063e 0x2424299882b020a 0x12dc26282fb116e))))))) (q (q (q (q (q (q (w 0x154c0a3880d119e 0x11448a84c10992 0xd84132404f8966 0x34d437a817d08e2) (w 0x219429582551682 0x16e0858903028e 0xc7402d8d5518ed 0x2424415804f06c6)) (q (w 0x203425b84c5116e 0x245c2a988cf0852 0x11448a84c10992 0x7fc237404f8966) (w 0x22dc4848363063a 0x154c027882b0bae 0x12dc26284b3122e 0x11448a84c90982))) (q (q (w 0x16e77f882a809f 0x13e0228915009e 0x13c26089491da5 0xc741958c50820b) (w 0x3bfc11b4117801a 0x416260804f020a 0x69a11bcc931231 0x8743ec89b90da2)) (q (w 0x6ec19382f705da 0x60c41684bf096a 0x22ec4a484dd11a2 0x8dc0338905121a) (w 0x116022804f020a 0x1b2c50a8bd51ba9 0x26e43b284050a16 0xd8c18f83230946)))) (q (q (q (w 0x48c14a883e809f 0x9f40e58b2b13da 0x242417d804f047a 0x1e5a082c00d116e) (w 0x20aa0d3cb9d08ae 0x16c48b4105820a 0x10a422e8491020a 0x13a082c8cf101a)) (q (w 0x1d46b381cb1b2a 0x11f422e85a51dfe 0x73c2cf848c846f 0x2b4c20286c30396) (w 0x206c03a8f8502aa 0x329c27d80d7046e 0x6dc00682fb0372 0x132426284b7020a))) (q (q (w 0x8de25980450982 0x1f3a0f8c1f10fdd 0x28dc0f88eff0fe2 0x8dc66185f5194e) (w 0x132426284b7020a 0x114259845d0982 0x1c8461f8bf4820b 0x7c637f84d3080a)) (q (w 0x102c6ec84ff17e9 0x23e211bc327073e 0x88a12ac59b034e 0xc7e08289150966) (w 0x8dc0f8849904a9 0x14340dd82f705da 0x2424082831f122e 0x1144818437116e))))) (q (q (q (q (w 0x1b2c21341f19056 0x165402242378e3e 0x23e20f8c1f104ab 0x2b4c65481c9133a) (w 0x367c07382f900ea 0x41448a804503e2 0x23e44ea842283e3 0x3bc54d859b0d86)) (q (w 0x24540f888cf1206 0xc3a18fc045020a 0x1e0448b8b49038a 0x1c746b985b9132e) (w 0x1b2447c89d512c2 0x2a6c2cd86c30d82 0x12d445b89090966 0x130c40680ef097e))) (q (q (w 0x24540f888cf063e 0x367a0f8c045020a 0x326c6d78d550a8e 0x12cc22e88cf0852) (w 0xc3e0f887eb008a 0x1f1c2e58281199d 0xbac1e58e791ad2 0xf40dd836903d2)) (q (w 0x35cc2dc8d33122e 0x166c47c855d133a 0x20ac06b8437122a 0x1fac08280450966) (w 0xc3c261880d03e2 0x25bc0d48036863f 0x71467585cb0f8e 0x1d743d58e791ad2)))) (q (q (q (w 0x2b7c1b481e90e32 0x72448b8355007a 0x26746b985b91a66 0x12cc2cd88f90aba) (w 0x245445b8909008a 0x10dc0f887eb020a 0xc7c18784c3101a 0x9c201bc2551206)) (q (w 0x12d426188070872 0x23fc34384bf1156 0x19c25982db120e 0x4144828c9113a2) (w 0x15aa01bc03700ce 0x33d43058acf09ae 0x1142ca8036820b 0x1a1c2dc8104806f))) (q (q (w 0x4166d088c4808b 0x71601b868714ea 0x13ec17d8bcb1045 0x28dc47841f19b42) (w 0x35c23e81f11b42 0x41400681b9194e 0xdc25981c5134e 0x19c008826c820b)) (q (w 0x6e61ad832c8023 0x2754505802b0d41 0x1c6409481250ab6 0x2f2c6818c850a36) (w 0xbec41187d1064e 0x1f8449288a3134e 0xdc0828af10ea6 0x1a6a015cda10d5a)))))) (q (q (q (q (q (w 0x1edc3ba868b0326 0x31f41e380aa820b 0x242441583270fa2 0x2ae31482fb116e) (w 0xac4768105119d 0xdc0554193806e 0x60c0c989150056 0x10d46bb40ab8056)) (q (w 0x15fc34285ed082a 0x245c29281938696 0x11ec21484b30156 0xdc01588ed119e) (w 0x245c29283f48157 0x7244d683aa838b 0xbac0aa8ad30d86 0x166c47c8d610b72))) (q (q (w 0x1a2c3f580ef00ea 0xf8c5668dda83e3 0x1f1c45081ad0522 0x9563f580ef0752) (w 0x83448183431ef9 0x1b0c25882eb0b1a 0x7c400c88f904aa 0x3421b87eb0d16)) (q (w 0xdc47684b303e3 0x167a106c02b0156 0x275415a82470fd2 0x1f44681851b0e32) (w 0x3bc45b882b0972 0x12ec17d865f0fd6 0x83448a80ab0996 0xd54755420d8056)))) (q (q (q (w 0x2b4c1d588f90392 0x19fc48a82fb0b1a 0x1b0c21f890305ca 0x20e43e389cf0752) (w 0x3429287eb01de 0x12cc055820d122e 0x2ae015803711da 0x155c2a8841507c5)) (q (w 0x18a40ca420d8d16 0x20ac27d8525122e 0x6ac106891505f6 0x10bc1ca420d8906) (w 0x153c20884150f2e 0x83624181ab041a 0x12cc01b88ed0156 0x2d5407e40ab8056))) (q (q (w 0x2cd44ae40fd827e 0x13ec29284b884db 0x20343f580e705f2 0x1a2c4ea806284e3) (w 0x166c48a86c311f2 0x11ec46784cd1536 0x1fac073803711da 0x18e01580ab101a)) (q (w 0x1de462e830d001d 0x48c0a542db8d16 0x20ac68184730e36 0x9c43f580e705f2) (w 0x233c214803711da 0xac055880d099a 0x52c0c989168297 0x1334467842900ea))))) (q (q (q (q (w 0x203403182db122a 0x23b405582710fd6 0x18e259802b006e 0x146c5378e950745) (w 0x19441584c7064e 0xfd448b814b00da 0x133425e84cf119e 0x22dc48482db122a)) (q (w 0x20343f580e705f2 0xdc47680ab04e2 0x18e03184b30056 0x245425887191a05) (w 0xc74277414b85f2 0x20ac0a589171202 0x11ec46784cd122a 0x20343f582f900c6))) (q (q (w 0xac01b88ed0156 0x16fc6d482ca80c7 0xf8c03c826d027e 0x52e24182db0d16) (w 0x6bc33041938cbe 0x2ac2598192861b 0xdc01588ed00c6 0x199c1f68afe861f)) (q (w 0x1b644b081a5008e 0x37c07881850e2e 0x20ac1938bef1bf6 0x51c17c890909f6) (w 0xc3c48a84cf00c6 0x1d1c01580ab101a 0x245426688cf00c6 0xac055880d061e)))) (q (q (q (w 0x3c582810a808f 0x2ae2bf834b082a 0x18c2418047122e 0x12cc01b802b11da) (w 0xde20786948057 0x11e20289830e29 0x18e28f8523014d 0x29e6098b0d0445)) (q (w 0xcec29c8dcb18dd 0x275438e87650472 0xbe436186c90d96 0xa6405f897481bf) (w 0x554021806d026a 0xbe476680df029e 0x13ec29740bf81ce 0x272c3b289150a72))) (q (q (w 0x3401586c30d96 0x372c0ac850081e3 0x375419d410b8a72 0x42c3b2871f070e) (w 0x1b441581250d42 0x3c40a781550086 0xac22e80bf122e 0x39c17c88b71212)) (q (w 0x245c27d82b68087 0x117405f853909de 0x28ac45b89090056 0x233c55f891505f2) (w 0x23b43f5880d0086 0x2fe27882228087 0x1d9429c80210a7d 0x1b24365893f0e3a))))))))) (q (q (q (q (q (q (q (q (w 0x49423a40218d86 0xcfc0a7815504be 0x16a43b2871f0d96 0xc9c286854905ee) (w 0x22dc015882b0376 0x2b446ef81528217 0x1b2c51e825f08ea 0xbb42d487650e3e)) (q (w 0xc9c286854905ee 0x3ac06d882b0376 0x22dc484802b0216 0x67c415410b91da) (w 0x1c643ae8d790a72 0x8417d8699029e 0x1992092c02b116e 0xa4c1b1872f033e))) (q (q (w 0x8429c828502b2 0x11d46ea815282b3 0x35e41a08d4d0646 0x1d943ae871f127e) (w 0x3ac06d882b02b2 0x245417d8021024a 0xac085891705ca 0x3447688b71212)) (q (w 0x245a021c7eb0086 0x1d40aa80f101be 0x10c45b89090056 0x37e3f580e711da) (w 0x2032078c0a703e5 0xe6448b40df81be 0x14fc05f810b880a 0x8438e8765122a)))) (q (q (q (w 0x9a40aa86c90d96 0x22dc484802b00ea 0x37c02188ed0fd6 0x54e62f8548824b) (w 0x1e94202871f0731 0x18a45c7818d0186 0x4a411b418585f6 0x54e2a481530eca)) (q (w 0x1a7c0cfcc3d1199 0x2ffc3b281290e3e 0x245401082fb02b2 0x20ac0a98917017e) (w 0x22dc484802b00ea 0x16e02d89148043 0x49407580db0041 0x10c47687eb01be))) (q (q (w 0x14fc7a4810a8043 0x282438e876505d6 0x1b0c36486cb11f2 0x242454d859b04d2) (w 0x2afc48a80ef116e 0x1fac0158021119e 0x8ea010c04311da 0x341844043801a)) (q (w 0x37e006873c817f 0xd42085c00d0d65 0x343cc4125801a 0x54e00683ac8253) (w 0x339a0acc00d1085 0x3470641a5801a 0x8de0068c8a8447 0x3e6211cc00d11f9))))) (q (q (q (q (w 0x347be423b801a 0xa4e0068a2484bf 0x261a15bc00d07e5 0x3467642e5801a) (w 0x32600680c88613 0x3722187c00d1b05 0x346c5431f801a 0x60600681808657)) (q (w 0x19fa03bc00d00ed 0x340b6432d801a 0xd2e0068a2c82db 0x19ca1a8c00d145d) (w 0x34204435b801a 0x6f600681bc86c7 0xeca00bc00d002d 0x340fc4389801a))) (q (q (w 0x80e006820283f3 0x1d62133c00d04cd 0x342474395801a 0x36006832e8733) (w 0x295c384827108e5 0x84467842908f6 0xe7e54b88ce865f 0x11ec271806305b5)) (q (w 0x180414887c6875b 0x3cec36184110752 0xeb446780190962 0x1fac010868b0b72) (w 0xf2e511882a8767 0xf7640682f90056 0xe7c0e2c021038a 0x1fac01583b3122a)))) (q (q (q (w 0x3c5a1d9c80d05f2 0xad414881c9031e 0x2f44355805f139e 0x39c5e783590e82) (w 0x24520c7c2f90fd6 0x63c467832f038a 0xac40683b311f2 0x4143458018831f)) (q (w 0x18c63b41c589d6 0x10a423d84e50ada 0x71448a839f0042 0x63c3f580210056) (w 0xd6457a825480c7 0xac08288cf01de 0x245a0e2c0210fd6 0x139405582558796))) (q (q (w 0xbec010802b08f6 0x714197c915073e 0xac0c7806311f2 0x282436140638fd6) (w 0xb6a0c7c8cf1536 0x8423d84e304e2 0x6c4147878c838b 0x138426a824301be)) (q (w 0x245c34280ab0d36 0x11ec0e2891507ba 0x203407382f9031e 0x1fac03180210056) (w 0x4140f888ce80c7 0xcbc031802109d6 0x863f5802b00c6 0x6a031c0c90151)))))) (q (q (q (q (q (w 0x44439240a98202 0x3260fe83188157 0x220c0d380ab00c5 0x10a422e81471936) (w 0x31c271814a80c7 0x2032055c0210906 0x25c05840f181e2 0x38fc1cc81b5051a)) (q (w 0x10140ba4097827e 0xc8c0c3853b1caa 0x48436a89930e32 0x1be17c806f1396) (w 0x37c335866f049d 0x37f40da817d082e 0x25c03780d719ee 0x245c432882b076e))) (q (q (w 0x13ec07889150f0e 0x1d1c69a874500aa 0x11742148c9b1a1a 0x51c45b89090056) (w 0x23b4010813f101a 0xf34041841a80ab 0x35cc39981db0436 0x304c132867d051a)) (q (w 0x1bb2037c13f0732 0x23c0c386af0942 0x101420780270dae 0xacc5cc82570816) (w 0x1bc48a888906ae 0x22dc4848399047a 0x233c07a890305f2 0x4fc476805503e6)))) (q (q (q (w 0x9e0158021101a 0x81c00481e90ae5 0x2f9c15183d31686 0x19f401080df0086) (w 0x2b2a037cd730b72 0x12b40048b4706d2 0x2609f879708ee 0xb343378057040d)) (q (w 0x152c3098611137e 0x241e983cd0ae2 0x3d24475806f04a2 0x7cc60985b91ae6) (w 0x166c47c8021027e 0x203402a88ed004e 0x9e25789148013 0x203402a88cf0012))) (q (q (w 0x9b45b182648013 0x363c30686150596 0x31c48b81931e76 0x120c09f89030d16) (w 0x95202ac0210012 0x8409f802b1ec6 0x37c40f0856e80af 0x363c6c880bd0c22)) (q (w 0x120c09f85230702 0xc9c0b986e680df 0x624045808d1056 0x1e6c36b8961030e) (w 0x22dc0158b8f0f4a 0x233c07a87c705f2 0x13e472b408d901a 0x14943428abd045e))))) (q (q (q (q (w 0x245402b808d122e 0x203417c830d00aa 0x24241813f1206 0x5dc01040558042) (w 0x2032046c00900af 0x31ca047c8ed03e6 0x2404780a7081a 0x18c639408f811a)) (q (w 0x84046800900c7 0x2425788ce8013 0x26406808f122a 0x156010817700a9) (w 0x20ac48b8a231229 0xbe40158f630156 0x8409f8009101a 0x9344758208811b))) (q (q (w 0x15942fe860d0cae 0xf8c1ff84111b1e 0x245c0c984e71e76 0x120c34580c70b72) (w 0x23e4010813f0012 0x233c01380550b36 0x1d1a004c80d011a 0x4341d28dfd10ca)) (q (w 0x240108147119e 0x173c07c89b8804f 0xbb410e86030eba 0x2f6429c85a905ee) (w 0x14340dd8327093a 0x236467882b00ab 0x240108db100b5 0x242445b802b011a)))) (q (q (q (w 0x97202dc903122e 0x23648a8c131912 0x17441b9850b07dd 0x2a241e1859f0142) (w 0x180c315898915ee 0x6344a0875d0eb6 0x23e17d840f1c42 0x376c25681990f2d)) (q (w 0x20c0d480b30126 0x8f4146808f0f8e 0x20ac046813f0732 0x240c00488b70056) (w 0x8423f88cf00b6 0x1c140e584de812f 0x28438c819e8143 0x25a050c2fb0ee6))) (q (q (w 0x9c04bc9030b2a 0x23c3e3402780b6 0x3f41cc81a9047a 0x20ac013808d027e) (w 0x2401088b70056 0x165404b805b1206 0x3e42013c8ed1206 0x371202dc8f90b72)) (q (w 0x6ac07e408d8906 0x24010808f8906 0x15e02b8027804e 0x18c01040978b36) (w 0x35a2031c057004e 0x34cc11b836514d6 0x26742dc805b18ce 0x245417585cb10ae))))))) (q (q (q (q (q (q (w 0xc9c77f81bb0b52 0x16e47c855d0a1a 0x28421d875d0555 0x16c48b840d122a) (w 0x23e44678909116e 0x18c04b88f9173a 0x23b401380090056 0x2d6202bc82b00ae)) (q (w 0x8402b820d0a6e 0x1f3a004c0270012 0x2a5c469402180aa 0x54c09e8d8e804f) (w 0x15cc6a88e4480af 0xa342de81db0436 0x2bc4482405b8452 0x18e03388c9157e))) (q (q (w 0x234448c80551059 0x15622e85a51176 0x15455f8ee3004d 0x9e4a4806315e2) (w 0x23145788a97134d 0x9e6d08949004e 0x1f844a480210fb9 0xb43f387e50fde)) (q (w 0x866d08067004e 0x22ac48381851209 0x15633b88e4804f 0x1f8c033858d0fc9) (w 0xac010800880c7 0xae2ca88268043 0x1ab40048c930041 0x98c41540098012)))) (q (q (q (w 0xe8c35b896c8043 0x53a04bc7b907ee 0x1adc2c340a18432 0x140c6f383a31576) (w 0x29da053c3750416 0x75438240ab85f2 0x2ce2ae87668163 0x1a9c36086071cd1)) (q (w 0x237c09582fb1d92 0xe3436240c78012 0x1b0434489610782 0x39c182896c81e3) (w 0x25a448d40f58256 0x1b0c36089d5127a 0xe1c6288b1c81f3 0x2aec27a87650eb6))) (q (q (w 0x141407c8155106a 0x3cf4093812d01ce 0x68c13080a481f3 0x309c37f849f0342) (w 0x242445b83f7165a 0x309c04b40a58a0e 0x1ac405282fb1a96 0x1cc1eb86db0eb6)) (q (w 0x391c498874b127a 0x211449b89350f72 0xdd4415812b0a0e 0x237c48488b71206) (w 0x1ce3f588ed0012 0x32b2052c4c5012d 0x160c4a5817d0c16 0x131421e8dee81fb))))) (q (q (q (q (w 0x1cd448b809703fe 0x20ac095850704c6 0x1cc10a891505f6 0x2446f8909116e) (w 0x9a2039c7eb11da 0x102c1dd83a30d6e 0x4461498c58820b 0x245410a82e11205)) (q (w 0x23b43f5800911be 0x9f4027412180e6 0x20dc59587350816 0xbec415812b0a0e) (w 0x22dc47680730242 0x1fac00488df1212 0x203414989a8809f 0x4ac28c8f3d122e))) (q (q (w 0x253c27187eb1056 0x245410a8903009e 0x3c2a039c00911be 0x1a7c12c8f131d66) (w 0x22840d682911bb6 0x1b406d825f0e3e 0x20343a5805f139e 0x121c3dc89331262)) (q (w 0x22dc415812b108a 0x253c27187eb1212 0x240c1ba804f0d16 0x2446f8915042a) (w 0x1d42c0412180e6 0x240c1ba80730242 0x2446f8915042a 0x7fc65040738fd6)))) (q (q (q (w 0x240c2eb86851aee 0x20ac13180c7122e 0x2446f880d01ce 0x1cc17d804f0fd6) (w 0x38f424940e789f6 0x15cc2018b228243 0x23e439985bd03b6 0x37ba09ec3750b1a)) (q (w 0x7fc2eb8b0514e2 0xcac146813d1206 0x1a1460886c70e52 0xbec3f58263122e) (w 0x13c039800911be 0x4860908554827b 0x4f44e78419035a 0x20ac13189170d0a))) (q (q (w 0x1fac00488df01ce 0x13ec03982fb009e 0x7243ca890281cf 0x32a45798f3d11f2) (w 0x39c195812b00ea 0x245c27d804f0d0a 0xbec3f5882b04c6 0x4f6039800911be)) (q (w 0x73c481879511f1 0x1d456980c70392 0x13c34280e70656 0x20ac131891709f6) (w 0x2446f82fb0fd6 0x18ec3cb40c780e6 0x31433a82530297 0xcdc2cd831d11f2)))))) (q (q (q (q (q (w 0x139441c87c70502 0x203406380ef119e 0x1b24342871d027a 0x20ac1318c23122e) (w 0x2446f84fb01ce 0x1cc17d804f0fd6 0xad412381b8818f 0x24fc2468a0b0fd2)) (q (w 0x240a073c2fb13aa 0x245c1b7837508a6 0x20ac09582631266 0xbec3f5800911be) (w 0x237a09ec0c700e6 0x1cc17d80090042 0x166c74488f882a7 0x24cc1b783751206))) (q (q (w 0x54c48b882b0256 0x1fac00488df027a 0x3d4415413d818e 0x1cc00488df101a) (w 0x482039c7eb018e 0x1cc0d68ddb1e26 0xa440a989170d0a 0x17c4e780750832)) (q (w 0x1fac004804f027a 0xeec49e828a809f 0x3b2444a86c10d12 0xe4095885d064e) (w 0x1dfc3cf816280e7 0x141407140c78106 0xb343d4831881eb 0x4041d3412183fe)))) (q (q (q (w 0x1f1c0d480c6827b 0xbac3ad84f119d6 0x3bfc0dd85d5122a 0xed4467810d1056) (w 0x237c48b850506ea 0x7cc406804f0012 0x20423487c6818f 0x4843ad879f19d6)) (q (w 0x13c06389030706 0x2446f89170a0a 0x103c1408bf4818f 0x10ac02e812482a7) (w 0xdac22c8bf7085a 0x7a4101899d0726 0x65c0cd879f0126 0x1f1c0d482f50efe))) (q (q (w 0x31c48b882b02a6 0x43427888df05d6 0x3e3417d8915129e 0x13c0f9880d0012) (w 0x224c51d8a0080bb 0x1d6c1718d290776 0x20ac19385d5043a 0xbec01c805d1206)) (q (w 0x242445b81f31f1a 0x17600488df122e 0x24e26484a914c1 0xc3c33885dd1619) (w 0x992063c67d0c6a 0x315411141259ae6 0x49458682b70bba 0x233c04989150cfa))))) (q (q (q (q (w 0x6f448183750d26 0x20ac283805d009e 0xa7a092c00911be 0x4bc13e81cd127a) (w 0x346427b85fb0eb6 0x13242548cb1115e 0x10a097c50705f2 0x35cc3fa855f14aa)) (q (w 0x2c4c586842b0bbe 0x19f431a81bf1522 0x12cc53441739996 0x5cc063831d06a2) (w 0x224467812f122a 0xbe44158507024a 0x237c02e8909116e 0x13c408841258012))) (q (q (w 0x4be0ed82648223 0xe741aa858d1ee9 0x16bc097821b00be 0x117c14686030c8e) (w 0x24fc49e8a410732 0x1d743ad875f0246 0xbec2078ceb0dde 0x240c1ba8111122a)) (q (w 0x20ac283805d037a 0x237c0278125101a 0x244377412f8012 0xa440b181230f3e) (w 0x4bc3e381a90106 0x240c41583750a0e 0x2446f805d037a 0x13c092880d021a)))) (q (q (q (w 0x3a3c0e683168123 0x24f419d82ad1b6e 0x1d943ad871f0d56 0x392418b412f85f6) (w 0x1c64397893d13aa 0x210414286a90e2e 0xbec2838735025e 0x24f41c8845e825f)) (q (w 0x141c4208d290e2e 0xdc44dc417585f6 0xd0422f827904fa 0x1d943ad871f127a) (w 0xa5c06184c502ea 0x1cd409786050c0e 0xbec048882b0a0e 0x242445b8111122a))) (q (q (w 0x203400488df00ba 0x17bc4154091824a 0x17402781bd1206 0x233c01c84c1083e) (w 0x17600488df0122 0x96c13e81cf0785 0x29a427b85fb0eba 0xe417d84c10bce)) (q (w 0x244467805d1e06 0x2c3202ec00911be 0x37c1a88c55056e 0x1152048c0c702e6) (w 0x245c1cc822d02fe 0x4f40fe801e818f 0x1d2a088c48902d2 0x1e7c043801d013e)))))))) (q (q (q (q (q (q (w 0x9dc13f81110246 0x240c58e8717067a 0x245c32683270a32 0x237c48488b70122) (w 0x6bc3e3882b0012 0xf6c0d5880d05f2 0x13c02e88ed0912 0x5a4064813c810f)) (q (w 0x13c02e88ed0912 0x9fc36d8b508123 0x1cec5d087b1099e 0x27e1938ba30a32) (w 0xb1c062814b0ce9 0xcac14681d90422 0x27c48b86851e26 0x244091879f0262))) (q (q (w 0x203417c8087122a 0xf6c0d781ab0f8e 0x2446f8909116e 0x174476882b0912) (w 0xb744dc4087809e 0x9ec13f86db0146 0x1ec43d584bd099e 0x2e8c39d86291742)) (q (w 0x203406382fb064e 0x59c48a816f0356 0xa943e38b9701aa 0x20c080842d026e) (w 0x122441580870036 0x2446f8909116e 0x20e027805d11da 0xe420f87491055)))) (q (q (q (w 0x240c1ba8083119e 0x32467240878242 0x1a4c40681ab02c6 0x23b409089031056) (w 0x20c467804f00ba 0xcaa048c00911be 0x26410d8f13051a 0x1a4c47c880d03c2)) (q (w 0x1a140de89030b1a 0x1e7c4158b8d122e 0x17447680910246 0x233c01c841f009e) (w 0x24600488df0106 0x24400d8137010d 0x21e00488df009e 0x1e5a04cc9e10455))) (q (q (w 0xdb41d88b590136 0x203467284330132 0x20ac146820f0d26 0x245c3428399059a) (w 0xa940908903010e 0x6c03d8081026e 0x20c467894f0122 0x174476800911be)) (q (w 0x20e6cf807b809e 0xe448488b70a25 0x20ac00488df122e 0xcdc2ea8716810f) (w 0x1f1c17c83270502 0x2446f81af1056 0x174476807b009e 0x245418280208123))))) (q (q (q (q (w 0x22446784010137 0x240c048800911be 0x174476880d122e 0x193404d4089809e) (w 0x2446f89170112 0x253a044c80d00ba 0x143c47c409189c6 0x99c6bb409b8b36)) (q (w 0x20c34285270822 0x26c044805d11da 0x22402e88ed00f6 0x2edc41540838106) (w 0x2446f8401122a 0x23b4041807b0356 0x233a044c04f00ba 0x245c0448087810e))) (q (q (w 0x1ba403b84548113 0x60c1d7800b06b6 0xb5c24484370356 0x8d4298400b821a) (w 0x1224388810d0016 0x1064004804f0106 0x1f1c043805d11da 0x12cc2fc400b8112)) (q (w 0x245417d88df0016 0x20c00481ab07a2 0x245c027805d11da 0x23e45908d9e8017) (w 0xf54004807b0b36 0x23b404181ab0016 0x93a027c04f00ba 0x13a4789832b0bba)))) (q (q (q (w 0x2d64208800b0d0a 0x1744768083009e 0x13e0e6806a8017 0x1f202ec0ad0fbd) (w 0x259c29c406b927a 0x1ee1ae800a80ef 0x11a03ec12b104d 0x112c13740478a12)) (q (w 0x2352041c0090016 0x230c00580831966 0x324c47140838012 0x2c0048083010f) (w 0x1b3c79385fe8107 0xea43e184190522 0x200425986c30f56 0x18a42578a9701ce))) (q (q (w 0x10dc2f4868d01de 0x20c005800904de 0x286c0058009010e 0xa12041c0090016) (w 0x4b405384c50d4a 0x22617d80a1024e 0xe8c202835f0d51 0x3ac35b81490e46)) (q (w 0x27e30f800a8137 0x22ec48680731059 0x303c51d889280e7 0x1d6c759833f0e7e) (w 0x2c7410e80e30e2e 0x3ac34f8123022e 0x28628287b901b6 0x20b4212862f1715)))))) (q (q (w 0xfdc52686ef0776 0xdd407c80730142 0x241448688bb0a0a 0x1a1c0338039134e) (w 0x1ce0058083013e 0x1a7c307801d0491 0x48c09381170596 0x1ee4262831d012e)) (w 0x14144e481d10e6a 0x19c45588ff11ce 0x1d85f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990910679572586548),(1,123703179010133),(2,8781713153955353460868),(3,1148544363044741160),(4,14429388853),(5,16643981365),(6,140203235115048),(7,14631420108),(8,136903627268137),(9,15385147560759206051860),(10,139103322218702),(11,7047507506656709771304),(12,77380587539285588705968168),(13,689131016530862120),(14,41376765155957569260796153940530233369),(15,96768164429864),(16,9150157086440144166972),(17,4464589483685653487641),(18,7933054781343073214504),(19,5152356030624469916346449435992105),(20,6247705145133016491029139992936485),(21,15435374622),(22,548888),(27,436900842579329041),(28,8322211925),(32,139102516093015),(33,12483674284),(34,76473745600619275146928169),(35,572024229798355023),(36,138548733771828),(39,270245117452034053),(42,126459139850336),(43,65289927305011402011459716),(44,138549606187129),(45,9371981943267057311784),(46,117655797940248),(48,139649050722388),(49,136904499724312),(51,2040039),(52,841870561786871402707760619572),(53,1860039978525581334),(55,8449622213886525775912),(56,572004987136368669),(57,4686031507050274816025),(59,58488547095799759462919609156178034716),(60,139103322087612),(61,65977543204894),(62,1035883995226906647),(63,79723788017704),(64,84121834528808),(65,65976469463065),(66,684629066641383558),(67,136903559987286),(68,20771337624602265640374138572059648020),(70,1013428127551135879),(71,123709487816857),(72,9335169517714511937656),(73,4612122919274128392221),(74,76473265994285508911079476),(75,144295842370696158860698959500151798046742),(76,77379702018981915792801924),(77,79328026359721739102171444429329340771320175865798662),(78,12617556020),(79,17180852277),(82,1393940870750534649933390426905384988807733270),(83,1393940871747516498951741343542948781707378694),(84,7859002108066067292200),(85,3468379728163981434902),(86,117658012811350),(87,138553901154425),(88,69291932053408242524181324748848168964),(89,130857387728936),(91,940872817863892785662557438005),(94,9798992004),(95,103915527053364),(96,138551150108828),(97,4612235510914550038588),(100,82472499994664),(101,15504023604),(102,671110017394835484),(103,127008962617540),(104,1139534965237276850),(105,4686035992510107738137),(108,423386195674996755),(111,17114325164),(112,67704531835337500025757721),(114,21103644608692004916113428338297774105),(115,1032479776197258495520778952724),(116,544982286102372374),(118,140199276494900),(120,46691709527480674806709028161969471510),(121,126454307004444),(122,4685936918815998197820),(123,86321931657268),(125,125904350126132),(126,77077802691060870657065126),(127,84122639949876),(129,86321663205428),(130,92797499480925784956965012855125850209222795334983686),(131,117107988783156),(132,211029054255711108461383086262315783094457576611635228),(133,139100905914420),(135,84122639835188),(137,117108257234996),(138,86321663090740),(139,14905644821327525699624),(140,117108525670452),(141,117107988668468),(142,7748194942241065057763209997778960),(144,1040415636628873256),(148,108312164229252),(151,2535563673064448460001983794061343),(153,123155570753623),(154,25994340227052891329839108),(156,972895730300821651),(161,118206560108584),(166,12751913012),(168,1261037034399776773),(169,572010481741717521),(171,17114497145),(172,959364588843016244),(173,8321925150),(175,84122774044792),(176,8486470636347233214504),(178,8301741978034516303912),(182,123709353599129),(187,1040449721690660904),(188,7748474770410060284051),(189,1139537164662259740),(192,109411675840564),(197,15237582630763155349583),(200,62870636581021727692275848),(202,572024229194072095),(210,557138307531939158265110757527),(219,116556286296105),(221,572010483016966175),(222,1148544908840575016),(224,140202161938472),(225,1040421683607961640),(227,1135034108012863528),(232,572025878461530165),(233,68177841971287),(235,95118829191208),(236,95118829854760),(238,90718635196456),(239,125905154768936),(240,125905155432488),(241,563017030140936221),(242,125905692565556),(243,4259921471596003737765284261618336664658493484),(245,127003861770292),(246,1026915284114505769),(247,1139536058171293783),(250,563005485268770893),(251,11745419304),(252,6862981519123384008744),(253,127005338173480),(254,11208286248),(255,15503515688),(256,1139536064413335652),(258,5608368711287790272536),(261,563003285842878534),(265,96768164659240),(267,91270472073256),(269,96768030212136),(271,8052730667180552387098780100698137),(272,689132665597231156),(274,572023678968258585),(275,17114521721),(280,1531271707766267929),(281,126458199482454),(284,1139548705977974836),(285,139105067131052),(287,114859760166774358537576493),(292,9224331408039077773352),(293,102762605791365006471888902),(299,15938549880221713530900),(305,572025877991751711),(306,136354743648359),(309,314474553374939047715848863761),(311,136903559970902),(313,5030510527697029477226265910714449),(314,97020208170713515223670809),(322,193522435891277),(323,11879702568),(324,12013690932),(326,11879686184),(328,11879456808),(333,32038858743756181790359570),(334,1466420),(336,37782510954696409709330492),(339,1040449721690652712),(340,841892323337261872088598618137),(344,1387137824704372755),(348,5192923327529778987907505672716340),(349,1720444883153936415),(350,103366039601204),(351,97867541938228),(352,846774597487591476),(353,103365100077108),(354,16711852185),(362,9297843630118472687640),(364,1135025313731870844),(365,9335065933273747882199),(370,1153060607593136180),(372,10067542068),(375,14906410421716353663005),(377,95116883034152),(385,114859316629765052390809620),(387,307041168527758110209454997532),(388,118210721669252),(389,139100906020916),(392,139099831173160),(393,139100905775156),(397,1010196854899879905402200621122),(399,12819341489),(404,8449171802239359688757),(406,140202833797292),(410,9150157086440144248924),(412,14020966716627682312237),(417,127008761045032),(418,8338896678808546385944),(419,127008023109798),(421,1153061709118554284),(422,1139537163924963430),(423,38388007003776739223027765),(425,968365190423847046),(427,4612068857383009550348),(433,990910679572750388),(443,7896161296496068403286),(444,517249969381977048935142073243001726402609),(445,139102583947294),(446,12617809972),(449,15238051006223309529128),(452,12483698728),(453,1842040974185308206),(454,14093884498192760496175),(455,123159664394264),(458,851278197249310760),(459,1013428127551504537),(464,118207633670168),(465,15053020595190753755202),(468,1261054628464893969),(469,15384967400829514850329),(470,1139536614907371733),(472,1148556458747240655),(474,572010484829167686),(476,1026874047126118425),(478,114860939934234693262360653),(482,85837127740363342447091732),(484,1040457422433624104),(487,68727597416501),(492,46525129998359798723265975957856706585),(495,9482765982804229693492),(497,9150598493086072537208),(498,139654687866976),(499,1022576859608056048777880059908),(500,860271100101074968),(501,113945944534679554886189109),(504,954829098478895145),(507,53332153065494),(510,113945944516667357480370207),(515,8449171802238554120217),(521,1950149901673537561),(528,139098758094900),(533,117112150016204),(544,76473081517832621738139688),(546,58488567378209362081450753490157928479),(548,572025878663045151),(553,140203236311080),(560,11007066164),(561,544988887400505375),(562,125906698272808),(563,140754200223897),(566,7969952822025031721012),(576,1008876143640313943),(578,127005405282344),(581,125904013918248),(587,68727597277225),(590,572024229395660831),(594,136903559790678),(595,66522131382280),(596,563003286044172317),(597,125907236134964),(616,551314261484843848226273820464185927213077),(620,118210251923508),(621,1139532216055480524),(622,1135023664799686749),(633,1144053407936053374),(634,980554901272097694702830632989),(635,436900847075950640),(638,8449577176787116400692),(650,1139534415145148502),(651,81921736646678),(654,2555846082063747991168796903096350),(656,97315302875167),(662,139104932765849),(666,6937277362911205783907758458003481),(672,1585335794821365789),(673,527425932572828993108897931316),(674,103366039478324),(678,90170222338100),(687,15436906723),(689,141303955308668),(691,311998673296368287164372680729),(692,139102516387892),(699,572025878663102495),(701,4021840619162602684460),(702,933474494153111147264906641461),(706,9334737114967692730421),(707,170158797820741757707687475583432677031944),(708,126458870366249),(711,103364361871412),(722,876630),(723,963856090553565245),(725,1031441972680376372),(731,114861382656092462492590124),(737,69219120722232883017269396),(738,118209245290548),(739,1139536614974136360),(746,1860056472005304351),(754,572010484829167636),(755,1585320401457307733),(757,436900846740611092),(760,97868145918004),(762,116556286296088),(763,436896998315253785),(772,1927607717301207090),(799,991299),(800,140204444491989),(802,127008962560040),(807,9298019298545446846516),(812,8412287323490419925052),(817,10268893316),(818,14647975838706609340434),(829,959350842195345448),(833,4021840609816753848364),(846,1751958533391613983),(847,1823994134176776196),(849,1932183892480761948),(851,2213848007114865426452),(852,193520556761167),(853,3547445),(854,16711868569),(858,801724854700769341),(860,138553902006396),(861,139648044269620),(863,4686035998008270356542),(866,33551455035463848864268334),(869,3547417),(870,3800466180030908244028),(872,3350811),(873,1062190941012775680964485652501),(875,3547421),(878,90169685377064),(879,3252517),(881,11745280052),(882,14094753694022233456687),(883,63473212974265539158703144723340951583),(888,954847243776589908),(889,76774648808847447054925876),(891,117110606078004),(893,1176501089039917271056484411686916),(894,3350833),(897,125358352932996),(903,1040457422299242536),(905,15238019481026521989207),(911,3547457),(917,1148555904158957620),(918,1878068121400131634),(919,14610298737421724516418),(920,1445725305884565583),(921,1153047412648288296),(923,846760851511083048),(929,1139541562978214096),(932,4686035992509906731039),(935,7969952787936882098216),(944,16711950489),(945,136354475057248),(950,4685909891720205819926),(955,139103322087600),(957,90169685352488),(962,1062975419294580776),(967,1139537163924217958),(974,9335092958719668560078),(975,1116976830361927800),(979,127008962355240),(985,123159664861280),(986,139102583193686),(987,1139534415213011092),(988,51682885181447),(990,10268860468),(991,1026939476591665204),(1003,9298118361792853803060),(1017,1153060607123234868),(1021,9335025395928627650612),(1029,309517049934616048952525709337),(1032,1135032458745421865),(1050,122414069709916001290829830),(1054,15436906617),(1059,4686017988557764313119),(1060,1126026365982359730),(1067,1139537714687484116),(1072,12751790132),(1076,968358592548855860),(1078,1031422181739896884),(1089,8523368657784918974599),(1091,117108995465268),(1093,138552828133500),(1094,4686036004055584063548),(1099,990910129816936500),(1100,117108995498036),(1102,1153060607593127988),(1104,1139534415682314385),(1114,139653278580857),(1116,1116972980930379896),(1118,15301812254),(1120,125358553636948),(1157,9371959417022582866041),(1159,15089828501747556081668),(1161,9150598488138068492316),(1165,1540287703718486098),(1166,11141300276),(1169,12751806599),(1170,8264825944947502260245),(1173,1540282755446382614),(1174,5608481308422950846488),(1176,3468379737509561810964),(1182,3383639),(1183,3416445),(1184,4612172460519632535612),(1185,4686036004055785652309),(1188,16711868629),(1190,139098758209588),(1191,1139547059529613432),(1192,77078171616901607065583668),(1193,138546787024920),(1194,1540282755446104086),(1195,1130524467246309524),(1196,77380587570808037050065044),(1199,1031441424602669108),(1200,3383679),(1201,954848891298914397),(1209,3800443658184345960468),(1216,1139536064412590180),(1218,9334737104521325355032),(1220,3416405),(1225,3514721),(1226,7821991513130841833532),(1228,14906410433264178602025),(1229,3449173),(1230,139103724937380),(1231,136903425425432),(1234,1139534415213011140),(1235,138555176222816),(1240,9150274193224595308596),(1243,117110606028852),(1250,563016477431971876),(1251,959348643239198744),(1252,4686035998008136097852),(1255,1116971880478351369),(1263,8264713370900475076661),(1267,9297731038480131874841),(1268,77380034145966727443644582),(1269,572025877991653407),(1274,125354527105048),(1276,8120664112),(1277,125359358943328),(1279,980554900497293909560847351874),(1280,1720444883154198590),(1281,136904298913945),(1287,551315923019910383822771350907974771392556),(1288,15237582613719651172374),(1290,3579091732647842619414),(1294,139653278580777),(1295,1121519466880598168),(1297,572025878327296031),(1299,262463237855234218180017823750),(1308,3449175),(1310,175930383663135),(1314,1711498158918287452),(1318,3579091739247999762454),(1319,4686022487209388245054),(1320,572024229395562527),(1322,137454121795771),(1323,1139534415213011077),(1324,124259512541371),(1334,563017030140674077),(1337,1711436586065690677),(1341,563017030878871612),(1342,137454121820307),(1350,14056873898312282120217),(1359,8412287321291396669465),(1362,1157562007659970644),(1369,1139532216055480348),(1372,139652338819167),(1373,1787965337627672585),(1375,563003285439946777),(1379,4612235524108890841148),(1383,139103590695076),(1384,1783483730447679532),(1396,3579091736498079473686),(1400,2072825),(1404,1585320401457291293),(1406,572025878327058461),(1409,1540300898059345987),(1410,140203236532443),(1411,3449113),(1415,117656267702335),(1419,117661570228358),(1423,954832946501247060),(1424,1148544913942167758),(1428,176481749901320),(1431,140754200305877),(1432,2040033),(1433,572025880273715260),(1436,117657945956485),(1440,1117010915222388856),(1453,127006345150639),(1456,1144040764491153529),(1465,139650796069038),(1466,16040476847),(1474,4686035996356855169072),(1477,4686022481711024300057),(1479,1711437685778513980),(1486,127008962699471),(1489,1720444885033213983),(1490,8120680496),(1493,1135033560404377661),(1496,14093884498192089202719),(1497,572025877857296413),(1501,138553766936697),(1505,9445795929612505972911),(1508,9445872506201682968733),(1516,572010485097603134),(1521,38386973864499874327928857),(1525,136347965653055),(1526,1116962534630105183),(1534,119996218156275477900419097),(1535,153934379556886),(1538,990910679573217301),(1542,1261090910469521416),(1543,1720444882952527919),(1544,1261055726500126728),(1553,1261055727171264537),(1555,193520556818509),(1557,15238051027666000945239),(1562,14094897809210108289103),(1564,175930384293947),(1566,175930249535519),(1570,28412966877251568299925529),(1575,1153060606586519697),(1576,1819524075560099884),(1577,125358687854678),(1582,9445872500154771898583),(1587,15503999151),(1592,1711471770773463132),(1593,136354743648297),(1595,74961592143371466978656376),(1598,572024229194088508),(1599,4686022485557973049373),(1600,1040450275608535175),(1607,139653413634174),(1608,139104932782293),(1609,2089209),(1610,1144052852139499615),(1618,122408425186410819356295234),(1623,1585335794821480533),(1625,16711950549),(1629,38386973864499872247554073),(1631,3579091739247865643028),(1632,3800466176179530096665),(1633,1121515609998917656),(1639,572017632325533727),(1645,130307430326404),(1647,1585336894332993567),(1653,193520556818449),(1655,1139548160517742812),(1657,9335065929974743072916),(1663,3579091739247999860758),(1665,175930383761439),(1670,1035946126090641542),(1674,8153897781426362400790),(1676,37782510954696409709248534),(1678,14429765779),(1687,66522131382292),(1689,129757876101316),(1701,563003285842878486),(1706,990910679573217413),(1711,139104932864213),(1713,983009019209995691254937231378),(1714,1148557008704413871),(1717,139104932864215),(1723,1153061709118496990),(1731,9335178530960543547549),(1734,3210102802479491235860),(1743,136354877866025),(1744,16711950551),(1750,153933305790481),(1768,136903560691796),(1785,84122774044758),(1794,4686036005155297280085),(1806,12618144951404268347417),(1807,14093884498193632993367),(1811,175930383654953),(1812,118209446723737),(1834,175924880678941),(1836,68727597342768),(1846,1711436586065633325),(1849,208915598762037),(1853,74957828471584446353129497),(1854,32039855025580842439712786),(1860,140203236565190),(1863,1783483730783207455),(1884,9371513496330056687701),(1892,1261055726500126740),(1897,136903425769556),(1919,572025878662783007),(1923,1031444175731146949),(1930,74958086838606862133903385),(1932,9445795929614452129967),(1934,126458064961577),(1935,1139548160047980764),(1945,1265568125979082774),(1947,14093997089284835434520),(1952,175933807050812),(1954,67704531934416691828244505),(1956,140204712960188),(1958,2535563671855448907461402672087084),(1986,3579091732647842619412),(1993,7748194942240954539450896461873196),(2003,126459139260440),(2006,153933305774097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730722 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f44b08b031f25 0xabc0218701047a 0xb3c14a82a303ee 0x141449881230596) (w 0x14141ba8ae88143 0x764019821a8147 0x92422c83890086 0x183c30a82a303ee)) (q (w 0x28c09182cb059e 0x131418e80a101ae 0x272410581d10966 0xdd431482fb0a0a) (w 0x27c3468073003a 0x1a344ef80830016 0x1cc0058083013e 0x1a340a38009143e))) (q (q (w 0x2ae200ec00b013e 0x1a3400e88f10012 0xce005809f0d02 0x22fc01980a51499) (w 0xdd410582fb1222 0x241c34688f10ac6 0x27c3408067003a 0x2c2019c0830016)) (q (w 0x1d7437085b10b6a 0x102c142869f1282 0x22405380eb098a 0x1b743e5407385f6) (w 0x22fc2c3803700be 0x131455f80611222 0x26c17d83750542 0x4b403982a1098a)))) (q (q (q (w 0xdd41058033024e 0x241c48882fb157e 0x742b188bf11e2 0x19c04f86810d1a) (w 0x41200ec0830016 0x2ffc50a86c100d6 0x1f43dc80ab07ee 0x23fc28284370c86)) (q (w 0x19c041801d1156 0x1cc44cc40338016 0x243c09383a30d3e 0x131425b804f012e) (w 0xcc482802705f6 0x197c00e85050f72 0x2c03388ff1156 0x32cc47340278106))) (q (q (w 0x9e0058067004e 0x112019c03f0179 0x1a1c2788bc9062a 0x7201bc5b90016) (w 0x9e013803f8b2a 0x9c00580671e39 0x2e2c03d4027803a 0x9c01c8629083e)) (q (w 0x9e00e85950106 0x10a022c2fb1329 0x4bc482404f8546 0x201c49e803712aa) (w 0x141c61180ab0d82 0x20c47988270256 0x19c47f88ab003a 0x19c464859b0016))))) (q (q (q (q (w 0xde01f801d0016 0x241c464864111cd 0xdc013800b00ce 0x39f46c64027807e) (w 0x1b0c28882990756 0x4ac6118c450d4e 0x2c03388ff104e 0xe417d80ef083e)) (q (w 0x165400e80270106 0xb1416a401d803a 0x2c00e809f0d0e 0x9c16287ee804f) (w 0x2c4cf801d0016 0x9e0058c93003a 0x9c1c78cb30015 0x1f7201bc009003a))) (q (q (w 0xdc005801d0ec2 0x2400e8027071e 0x241c77f8826804f 0x17401380391926) (w 0x2c00e80670012 0xbec55c86cc806f 0x7402e80370072 0x2c64980270012)) (q (w 0x9c598838e804f 0x260058009003a 0x2412005c8470f9d 0x7dc164401d8f1e) (w 0x8e0118008804f 0x230a01bc0ef01cd 0xfe00488c5004a 0x239c4558847104d)))) (q (q (q (w 0x211c410406b8012 0x241c11388d880e7 0x1ac011817a80f7 0x8e00480af1156) (w 0x72438781c30f89 0x4d405c82b1017a 0x13ec23c863f070a 0xe6c091853d19be)) (q (w 0x34bc02f806500da 0x264c355859702aa 0x1b2c7d684290f22 0x1ae004861b0f26) (w 0x200c2ae8c670881 0x13c068406d91ca 0x15743d385c318ce 0x211c45e81ff068e))) (q (q (w 0x1b403580d70c7e 0x1641a384131566 0x186c3c9859703fe 0x2952027c0230012) (w 0x8ec2ec80430856 0x34cc1b080b318ce 0x235c2ae85b90f4e 0x242cb804f11c2)) (q (w 0xaa4472404f8046 0xaa446b405991de 0xfc02c802511c2 0x1e4c3558597009e) (w 0x2430d878b1312 0x18e41c4403f8046 0x336c3818cef0c02 0x26942718a57075a)))))) (q (q (q (q (q (w 0x71c027c5150d16 0x215c00c40598012 0x147c007406b8d16 0x1f1414888a1189e) (w 0xd1c20983a9100a 0x1a2c03588c103fe 0x1e4c36585970a2a 0x1640e380090c36)) (q (w 0x8e0048023007e 0xfe45a80611339 0x35dc59083f91d11 0x89c31a867d11ae) (w 0x704470403f807e 0x9447840599232 0xfc21b815709e6 0xfe004859700b2))) (q (q (w 0x16648c822711c1 0x13c113806b1169 0x1ec01f80590a2a 0x1694011403f8012) (w 0x7fc6154023807e 0x8c2c289e6807f 0x2cc5dd40598012 0x117400e89190bae)) (q (w 0x8c2c280590012 0x8e004859d0012 0xd3a02cc15107cd 0x206a036c0090b4a) (w 0x15f2036c06d1dfe 0x186c011806d1146 0x2aec606406d8012 0x2b4414a829905a2)))) (q (q (q (w 0x1aac3658303055e 0x186c3c5893f0f26 0xc741908c050012 0x11ec0ff881b07d6) (w 0x258437288270852 0x1e4c38f8d030f12 0xbec59984b30c36 0x18a401b40838012)) (q (w 0xde004861b0f16 0x340c2d28083103d 0x186c3c9871f05f6 0x1a0a01bc0370012) (w 0x1b9435583030b2e 0x1e244b087930e3e 0x24fc3148a73078e 0xbec599861b0f16))) (q (q (w 0xdc41040838012 0x1c7c01182fb1a06 0x1b4004861b0f26 0x16201bc0090b3a) (w 0x1b2c3c4812b0a32 0x166004861b0f26 0x1b62d08e1f11d1 0x24f470e834900b1)) (q (w 0x166004861b0f12 0x24fc73980b71045 0x226004861b0f16 0x22404bcb031145) (w 0x2430d8789127a 0x8fc628408980b2 0xfac190808309a2 0x24f43c986ab0e3e))))) (q (q (q (q (w 0x2ccc1e38e730f12 0x24fc3148a7305f6 0x206c004861b0f16 0xdc02c80890a66) (w 0x2cc46b40378046 0x2447185d70b2e 0x10c52c8f0680b3 0x234c03087a70ade)) (q (w 0x101c2ae8343173a 0x1ec02c8227116a 0x8c004859d0012 0x3f42294059806e) (w 0x24fc73985668107 0x208c004861b0f16 0x20ba044c0370046 0xa341a54037806e))) (q (q (w 0x160c1d8860b13d2 0x1a1458281ff0166 0x22441380370bae 0x1bea01bc0230c86) (w 0xd0411f80db0646 0x36b40328c3d0676 0x4ac6088ec902a2 0x1c7c01182fb006e)) (q (w 0x24fc3c986ab0d96 0x2402c861b0f16 0x242c880090b3a 0xde1fe87ce8047) (w 0xc9c14a83a105a1 0xbec1f583e9055e 0x2411387ef005a 0x295202cc7930d56)))) (q (q (q (w 0x8ec02180bd0862 0x1fb44ce85c703c2 0x186c0ff834500b2 0x244fa855d0686) (w 0x16601187e50fbe 0xb43db80370fc1 0x1f7c11387ef0fce 0x2402c80d70046)) (q (w 0x940358924806f 0x1f9430d80370fba 0x8c4fa80590fbe 0x15ec53940378012) (w 0x2ccc1f583250642 0xdc3f6862905f6 0x1e2c49f8597005a 0x1f7c11387ef0c36))) (q (q (w 0x1aa01bc0230012 0xfac3f087ed009e 0xbdc3e783270376 0x1fbc4fa861b006e) (w 0xb400487df044e 0x1fb201bc0230fca 0x258401189851e6e 0x2401b861b0f12)) (q (w 0x7fc1f48082809f 0x1fb402787ef0bae 0x1f9401b845d130a 0x242c880230012) (w 0xde5ce879c8047 0x8a027c4ed09b5 0x231a011c0090b3a 0x389c1ec40598c8a))))))) (q (q (q (q (q (q (w 0x1ae0e985a480cb 0x13ca041c84706f5 0x55c469408982ae 0x27e262831a8137) (w 0x2f2050c327079d 0xe410240a38282 0x29e26783c4814b 0x8c004817718a5)) (q (w 0x2c6004883d0157 0x2de090813b162d 0x2cc32283c907f6 0x28441340b98046) (w 0x2405880b900f6 0xeb400a801880f7 0x2414473806f0d16 0x2405880b9003a))) (q (q (w 0xfaa00cc07b0046 0x8c0a3802d161e 0x8c094812080df 0xbec13188bc80f7) (w 0x2402081c70012 0x148424240a18032 0x4843788081103e 0x8c09980030142)) (q (w 0x22d2050c0090032 0x2c60118009037a 0x18409b801b042d 0x8c0ff81bd0242) (w 0x18605080b08037 0x1764067842b0349 0x2cc322812100f6 0x4cc01184890e1e)))) (q (q (q (w 0x1ee03080230032 0x8c0b380a902d5 0xfec05b80228143 0x1ec2b080590166) (w 0x4cc004800300c2 0x16600c845d0046 0x2712030c009107a 0x1dbc2db86050052)) (q (w 0x8fc747869d0dbe 0xbec47f8827079e 0x1aac38f8561003a 0x186c3c5893f0f26) (w 0x6402c845d00c2 0xb403940298012 0x242d28023028e 0x8c055801b0792))) (q (q (w 0x16621b85750052 0x1e2401f84370035 0x1642ba80290c36 0xe0c3c4401b8012) (w 0x186c2ba80290a0a 0x1bc30d403f8012 0x186035808280b3 0x238c75c8463105d)) (q (w 0x15d4014815711a6 0xfc035c0090036 0x6c2ba888b00b2 0x18201fc06b0012) (w 0xb4035803f0c86 0x15d40148023028e 0x6c01280090036 0x6e00485750052))))) (q (q (q (q (w 0x8fc72c84450675 0x24fc4c98827187a 0x1e2c3c8871f0d56 0x23fc014861b0f26) (w 0x6c0118147005a 0x22014c2fb0012 0x6c05780290b22 0x6c11980090082)) (q (w 0xca45b040298012 0x234c48580390f66 0x2400d8029000e 0x2b1c40f40078046) (w 0xa400482fb1dfe 0x11201fc0070c52 0x2401f87b30006 0xfe00380230052))) (q (q (w 0x186c3c485d506f5 0x222c00d801d000e 0x8cc0048029007e 0x322003c0090036) (w 0x11fc0508d0d02c2 0x4fc004801b004a 0xcca00dc0070046 0x34740bc82cb03ee)) (q (w 0x62011c2a50862 0x1174004801b0b22 0x1e004859d000e 0x11fc089874f00ad) (w 0x2600384fd0852 0x220c1bf81390179 0x13c2ce80088033 0x6e0038049112e)))) (q (q (q (w 0x119a012c13f0d75 0x22014c00707be 0x13f400c89030b2a 0x11fc2148897009e) (w 0x12400d80070052 0xc4c6c34009800e 0x1042d54019800e 0x6e00380090092)) (q (w 0x32c4818beb01e9 0x14b437b82eb000e 0x254448b4029800e 0x1c01481130a5a) (w 0x138c1b14029815a 0x1c01487b30912 0x1c02480090036 0x6e06580ae8013))) (q (q (w 0x6a014c5910039 0x1144160401b800e 0x1b8a01fc0070cb6 0xfc08580070612) (w 0x1e14305861306ce 0x1c0ef85b9159e 0x257c08380bc807f 0x1c14e81430916)) (q (w 0xfe01f801a808b 0xfc0ef899d0051 0xb0200dc0070036 0x46418987fb0c2a) (w 0x25401b4029800e 0x6a01bc0070b72 0x255c00c401b8b3a 0x252448a401989e2)))))) (q (q (q (q (q (w 0xdc6cf403f8036 0x324400d8045007e 0x7e445c4037807e 0x42c1858107050e) (w 0xa74232848b12be 0x6c48a800703be 0x1c08c8018807f 0x31443188c7c8033)) (q (w 0x55441a8ad1144e 0x1c7c3658e551c4e 0x87c06c84f50eca 0x22dc48485050f72) (w 0x3594481404580ea 0x245c7a4810b0b2a 0x16e400c880d008a 0x1fac2998495000e))) (q (q (w 0x245401b88df0012 0x1d0a01fc03f0036 0xae478384110bc2 0x3c7c172860d0c6e) (w 0x23b427185b90d16 0x1c00d8915007e 0xe540fe87d68037 0x77c14e84650916)) (q (w 0x3304416403f800e 0xdc137803f008b 0x1fb44d38067120a 0x6a004c01b0012) (w 0x1f7a004c00915e2 0xafa00dc0070b56 0xde0038289020e 0xe3425b85910d89)))) (q (q (q (w 0x387c1de85390d52 0x25843c5893f0a0a 0x18a43c889930f12 0x1c0898024807f) (w 0x85c18f8922804b 0x2f4024c1fd0426 0x77c232803712be 0x1674027c007053a)) (q (w 0x257c02488b880af 0xa740ef8465006e 0x65201bc00700ae 0x4241c540598a1a) (w 0x12dc04f82f10da2 0xc9c24e8059098a 0xda030c6290a1a 0x15c06589030b2a))) (q (q (w 0x324c3f74037800e 0x24c03087ce80af 0xdd43148505008e 0x330c3f387e50fde) (w 0x19c0048437005a 0xdc3118c93058a 0x60c030882080d7 0x2082037c5a5113e)) (q (w 0x11c03785a700b2 0x16647188d90c52 0x3c2037c595009d 0x352c5ff8a150816) (w 0x22ac483807d0a0a 0x24035805900de 0x13c4a48c9300ce 0x3844734009806e))))) (q (q (q (q (w 0x252447888d5071e 0xdc0338c931966 0x92a004c009009e 0x35c08780ff0066) (w 0x29140344033800e 0xde0038989127e 0x1822027c5f30435 0xbfc2bc83250536)) (q (w 0x1afc70280dd0da6 0x14142f289c9076a 0x166003841f0c52 0x9ba034c577103d) (w 0x1c15f406b8072 0x1d600382bc80df 0x46203dc0070585 0x1c07f407d800e))) (q (q (w 0x25600381068107 0xa72050c0070235 0x1c0f240a9800e 0x2be00389b08157) (w 0x532058c00706f9 0x1c21040b3800e 0x2e600380be816f 0x27205fc00708c1)) (q (w 0x1c236409d800e 0x31e00385f0818b 0x42a064c0070c9d 0x1c37140cf800e) (w 0x356003872a81a3 0xa6a06dc0070f7d 0x1c18340dd800e 0x39e003815881c7)))) (q (q (q (w 0x1512075c00710c1 0x1c43440ef800e 0x3d6003886c81e3 0x227207cc0071131) (w 0x1c3f940fd800e 0x3ee00380fa81ff 0x2472080c0070471 0x1c35d4105800e)) (q (w 0x426003892c820f 0x2542085c0071299 0x1c172410d800e 0x4460038542821f) (w 0xba208cc007136d 0x1c4e3411b800e 0x32e00380ca8243 0x221a092c0070301))) (q (q (w 0x1c4a94127800e 0x33600380cc8253 0x15a2096c0070de5 0x1c081412f800e) (w 0x4c600382208207 0x44a07bc00701ed 0x1c0004113800e 0x45600381148003)) (q (w 0x77a099c0070955 0x1c0ad4135800e 0x4e6003858e826f 0x77209dc00703d5) (w 0x1c076413d800e 0x52600381d681db 0x15320a5c0070b89 0x1c232414d800e)))))))) (q (q (q (q (q (q (q (w 0x556003848a82a3 0x1cda0acc0070ded 0x1c3de415b800e 0x58e003831082c3) (w 0x1e120b3c00705e5 0x1c0a1416b800e 0x5be003867a8287 0xa9a006c0070019)) (q (w 0x1c26c4173800e 0x5d62c98916800f 0x18a449f8c71006d 0x45608a80bc806f) (w 0x19203fc07f02c9 0x1c7c1938339187a 0x1e2c49f87930d96 0x287a032c6290c36))) (q (q (w 0x269c48a41658012 0x222c035894e82ef 0x5ee25288de82f3 0x238a0bec09b119d) (w 0x1f820bfc8df02ae 0x1fba0c0cda10d5a 0x4c20c2c7eb02ae 0x4d400487dd0092)) (q (w 0xe520c4c15502a2 0x4a40c6c0cf03ee 0x63e0a881350152 0x2a4004818d11a1) (w 0x24520c9c151026a 0x54409a80a9031a 0x48c38f8f40831b 0x2a430d8d2f0f26)))) (q (q (q (w 0x55406b815105d6 0x4dc64a8cba832b 0x33c05c88ef101e 0xe54340856303ee) (w 0x6540c68da10c3e 0x63c0a881350152 0x6540bc418d8326 0x240c78193031a)) (q (w 0x3ec0a680bc831b 0x288c1d0414d826a 0x1fac0c283e90596 0x54417580a90012) (w 0x2ca0c7c143029a 0x15dc02183a105be 0x324c0c087ef00b6 0x60c26680c1031e))) (q (q (w 0x240a1814d0212 0x190c0aa81510196 0x612060c18d0312 0xe3c2f28049029a) (w 0x4d400486190006 0x6c0aa80d702a2 0x1fac024814c8213 0x287a0c0c151026a)) (q (w 0x604024814d1662 0x240c480c10212 0x1a2060c151026a 0x324c46288d312c6) (w 0x240ca88cf1b42 0x4d402480cd0306 0xde2034c15102aa 0x1e2c3c4893f0316))))) (q (q (q (q (w 0x186c4fc84cf097a 0x158404d86291666 0x2324461889b1196 0x2ca04dc0cb0012) (w 0x12a418e8cff0246 0x234c4b185050d7e 0x233c5988c93118a 0x60c03488c30136)) (q (w 0x4d40048049019a 0x6340a882eb02aa 0x65406040698182 0x33619a88ec8137) (w 0x14740ce81710cc9 0xefc250872f019a 0x1504657818707c2 0x95c361875d0dae))) (q (q (w 0x2034260801306ae 0x35c17588b711da 0x63403480c102aa 0x2e422e85a50136) (w 0x2a409a839503ee 0x13c0b5401382a2 0x50408f803b005e 0x16c02182df0166)) (q (w 0x2e4009861f1926 0x2a4004839503ee 0x5540a881350196 0x1f1a009c0c1028e) (w 0x1dec19386e70116 0xb7c1658b411056 0x29c099804305a6 0x1b5c4cd844306aa)))) (q (q (q (w 0xd5c12b87a10f56 0x35c1758b8f006e 0x32c48188b702aa 0x7dc05c880d099a) (w 0x5440548135072a 0x59c20c8084805f 0x245c342832d0e66 0x50c0098da1005e)) (q (w 0x3040a3818d02aa 0x39ea009c09b00d2 0x237c476841f0982 0xbc0a38164805f) (w 0x304034809b0026 0x40c05e402f831a 0xde0aa80a901ea 0x25cc48d819d1055))) (q (q (w 0x1ce436b893d030e 0x244c26682310e82 0x240c20f8049006e 0x4d4065800911be) (w 0x55406b815105d6 0x26c009802f031a 0xbc59880c100d2 0x32c46485930027)) (q (w 0x2bc4467402f8012 0xbe00488d1005e 0x23240098593119d 0x18201bc0cb0012) (w 0x11c40f85770992 0x368446988c50c52 0x226c22e85a51926 0xdc01780cb1192)))))) (q (q (q (q (q (w 0x2be4071402f8012 0x27fa01bc50d0576 0x1734583899317fa 0x28f4667871b0e3a) (w 0xee1938bd90a1a 0x32c48185950025 0x1242ce80128093 0x1fbc22487e08093)) (q (w 0x1240178c930d5a 0x13e0248af10252 0x12402786ad0f9d 0x6442018f84809f) (w 0x35c0828053009a 0x1d416c80bd023e 0x340c3e482eb013a 0xec13a815304ee))) (q (q (w 0x22ec48289a70a1a 0x2430f8af10ac6 0x11742d280cb0152 0x51c01780490022) (w 0x1622008c013009e 0x13c01780cb1016 0x4c22e85a50022 0x228c22488be8077)) (q (w 0x1240088c930076 0x4c065802b005e 0x253a008c0491b42 0x24445834d0b26) (w 0xae00880130196 0x179c46485930be9 0x245d187af1326 0x6c28380130196)))) (q (q (q (w 0x241a017c011071e 0xee00980cb02ea 0xec06b81570219 0xbc0be81850bd6) (w 0xe3c28380090056 0x3462017c0110036 0x1d408d82eb0246 0x107c2608cbf01ae)) (q (w 0x141c017899f0072 0x6c0548009071e 0x1ad4131402f8022 0x2a400487dd02fa) (w 0x1d2026c0110036 0x98c48982eb01ee 0x1fac054800900e2 0x4400d804d0006))) (q (q (w 0x93404c404f805e 0x1a1407680ab0162 0x3ec3cf804f122e 0xac02680030fd6) (w 0xbc008801b0012 0x1f947a68032809b 0xdc44c4807511fe 0xbfc178827906ea)) (q (w 0x27ac3a487ab05d6 0x32c0548ba304c6 0xe420f8013005a 0x244cf80110036) (w 0x6c3b080568037 0x237a00dc02f009a 0x6c00885a500ca 0x894467402f8026))))) (q (q (q (q (w 0x227c01740339186 0x24008801b0066 0x24015803301a6 0x5e2015c01b0022) (w 0x308a017c88b0112 0x55c481812b1e66 0x5f40bf841f0076 0x4406580090056)) (q (w 0x14d2015c0130036 0x1eb426286cb1472 0x2ec44628a4f0f62 0x187c552868d0c52) (w 0x232c46488c30a32 0x6c00880cb0012 0x2352019c3270056 0x227c30f868d1016))) (q (q (w 0x1ac009801b0b4a 0x34c01580110066 0x6c008803300d6 0x2476940138056) (w 0x17dc64983e48067 0xcc00880870036 0x1d2009c02b0026 0xae06b801b85d6)) (q (w 0x4600980111041 0x260048013103d 0x1794260802b0185 0xae31480a90a0a) (w 0x130402c40338072 0x1a3401988228077 0x2402480130c3e 0x324c41740098022)))) (q (q (q (w 0x2600480490026 0x2e941928a0f18a1 0x39b461a826b023a 0x1c7c31482851872) (w 0x25843c5893f0f26 0x186c3c889930f12 0x197c012800a8023 0x209400881368017)) (q (w 0x169400583b9108e 0x211a005c63f0012 0x1694005881f1136 0x25405080bc8017) (w 0x28409e806e8023 0x2f404a811a8027 0xee40a180131682 0x2c46780250fd6))) (q (q (w 0x2e004865f0152 0x2c44f807311bd 0x50408d400b8b4a 0x50c00980bd012a) (w 0x1d8c47240258152 0x2352005c0090016 0x2445e403380e6 0x13600489fa8093)) (q (w 0x1ec17381490085 0x56c05e808301e2 0x13e0b9883c8087 0x340c6078241006d) (w 0x1c7c6578137147a 0x264c3c489610f26 0x22f201bc61b0f22 0x169400480370a1a))))))) (q (q (q (q (q (q (w 0x2dc05e40378016 0xdc02640538216 0x50c5b98042806f 0x31cc3f5814b000e) (w 0x2452003c65f0012 0x50c029882b0892 0x2fac5f68be28087 0x1c1dc8043101a)) (q (w 0x24005803711da 0x237c46d8032800f 0x1ea003c007113e 0x46405e80a1027a) (w 0xce01e81ec8017 0x28a01bc1030229 0xdc05f8107027a 0xa0a021c65f0286))) (q (q (w 0x223420786fd048a 0xc74528809f170a 0xb244108ab90186 0x9640fb804705d6) (w 0x197c03e80e700ea 0x9bc31488db113e 0xddc054861902f6 0x10e003804304de)) (q (w 0x11e00480670d71 0x29b2026c00900c5 0x78c1d08ca5022e 0x1f8c3e6857703ea) (w 0x18a42d2802d1986 0x15dc412402d8012 0x3ca02bc00909ba 0x18a458f805b83c6)))) (q (q (q (w 0x2a345c7406180ce 0x1842c68bab100e 0x1374033802d00ae 0x25243568623008e) (w 0x42016c043000e 0x1e8a02bc2cd03fa 0x169c2648b8f0d46 0x10c016826f1002)) (q (w 0x152016c0070cbe 0x24021c00700ce 0xb60038af1005a 0x1a02ac13f020d) (w 0xee47d340618d5a 0x184016800700ce 0x10e00480430012 0x2b446a83b90fbd))) (q (q (w 0x1c30c802d0086 0x162c0f740078012 0x4f4378402d8012 0x7fc09882cd00de) (w 0x2a4016801d0276 0xe422e80a50082 0x344067401d8252 0x233c0b7815902be)) (q (w 0x4a401c801d0fd6 0x58405e401d800e 0x24479813b02de 0x7fc06482c8805b) (w 0xb2021c8070152 0x1d6c2f3402d8b2e 0x141447988c70706 0xb601685970012))))) (q (q (q (q (w 0x7fc05483e90591 0xb62c8802d0fca 0x5bc0af81130235 0x16cc06e872c80c3) (w 0x33fc05d875d0b9e 0x179c70289430d7e 0x233c20f84c10bca 0x18a4282855900c2)) (q (w 0x2447c87eb1212 0x4f4040821680c3 0x240c0ff82cd0f3e 0xb43f580a900c2) (w 0x4da00ec007003a 0x24132402d844a 0x7f4067800a80c3 0xa4405a400b83ee))) (q (q (w 0x5143e380510096 0x100c24a80db19d6 0xb343ad81b30a7a 0x2c03089030706) (w 0x24544a780a9025e 0x51c282845d005a 0xb60048007003a 0x1e2449e8097007d)) (q (w 0xfe01680070c36 0x116c66d87031785 0xbac4e484b3092a 0x1f40738075050e) (w 0x2a4003845d0026 0xe0c48140518012 0x130465780590eb6 0x78c4068051119e)))) (q (q (q (w 0x18a4347803f1212 0x740a3802d0c86 0x7600385050cbe 0xb600e8af1008d) (w 0x1201fc2c50099 0x223409681110b5e 0xb2400f831d0096 0x272408381f716ea)) (q (w 0x39c03a828705d6 0x1f40a3865f0026 0x1605480090a0a 0x23cc40283750125) (w 0x1414002805b0012 0x1c01f862900ce 0x231a002c02d003a 0x2447a88f30076))) (q (q (w 0x11740158dd0803f 0x740168005000e 0x116c2e08032800b 0x2427880190052) (w 0x10740918d148033 0x7622d80c502d2 0xa6004804104c9 0x48c0ae82730ed9)) (q (w 0x240c0688b5b1056 0xd4018801d0052 0x31c06781ed007a 0x2bc0548159024e) (w 0x141409480410fd6 0x240038039000a 0x1dc6b1872e803b 0x2452014cc270072)))))) (q (q (q (q (q (w 0x13da016c0091022 0x141413e82fd01ca 0xc941908ad08063 0xd63188c7e8067) (w 0x2c1c4c98a010051 0x1c6c38e873112c2 0xd45688e270e2e 0xcc018850501b2)) (q (w 0x22dc282821f0062 0x125400c40299212 0x104014880d00fa 0x1c0a3845d005a) (w 0x80200cc005003a 0x1422e888b0b32 0x1c01c8019119e 0x125c0f340198012))) (q (q (w 0xef43c48961071a 0x24fc31487911326 0x1b4282861b0f16 0x1e2449e8961012e) (w 0x2463980070c36 0x3e9a00cc019000a 0x6403381290a5a 0x114482401d8012)) (q (w 0x2ce40f6402980ce 0x2fc016c107018e 0x2a40a3845d0cbe 0xbac05840318012) (w 0xc7431381ed18fa 0x1134075861701fa 0x18740508011088e 0x141434380a90062)))) (q (q (q (w 0xa400480670abe 0x640028007003a 0x19c1628fa6803b 0x201a014c0090032) (w 0x18a428281e30b2a 0x1f401680f88063 0xa40a380a90062 0x14003845d0cbe)) (q (w 0x2400e801900ce 0x117403581b6803b 0xac1f840298c32 0x18640338007003e) (w 0x7c015899e803f 0x6400280070052 0x260447d4005803a 0x120200cc00911f2))) (q (q (w 0x1a00ec007000a 0x41a00fc0050e26 0x340a014c0a900ae 0x53c41180d70036) (w 0x1c5c36080290246 0x11741c7865f003e 0x1403388e7000e 0x19c47380e10152)) (q (w 0x11741c7801d11da 0xe3a00dc005000e 0xe420f845d1e8a 0x14003801b118a) (w 0x4941cb8014800b 0x197c0a58055021e 0x92003c0050d16 0x3a4402401b8b3a))))) (q (q (q (q (w 0x50c08280530246 0x167400488fb03fe 0x6c463859111e6 0x23ec46b80070fc6) (w 0x368447c40078012 0x1446b8007003b 0x357c10040078012 0x23ec003845d0032)) (q (w 0x5ca003c009000a 0x23e42c888f30b3a 0x235c00287e31406 0x194412401f8012) (w 0x2e9419c811c8053 0xb24091831d1b5a 0x18a447a81ff020a 0x1b2c2c888f30152))) (q (q (w 0x1e244b0878b127e 0x186c3c9871f1872 0xa40048007003e 0x23d4453801b118e) (w 0x2400388d7003e 0x2400288d7003a 0x2a435a86588037 0x1400187e3000e)) (q (w 0x6c54f80090036 0x1d843f1401d8012 0x209200fc009000a 0x2cbc463841f1716) (w 0x7c002868d0c52 0x1c00d801d11f2 0x244fa40078012 0x3c04680bc8037)))) (q (q (q (w 0x317403c815b0272 0x13a007c4830d16 0x16640048c530012 0x7600489f5000e) (w 0x5432984111e31 0xf8a00ac0cf0d16 0xa1c00a82db0eee 0x120c6b5800f019e)) (q (w 0x1c00281290b36 0x945d985f4801f 0x14047882b101a 0x3e00780051b42) (w 0x3c00ac59b000d 0x3c6d087ea801f 0x3e002801d00ba 0x347408081ff1091))) (q (q (w 0x3bc05e84310282 0x24054814302c6 0x7e0fb80ce803b 0x1212014c597000d) (w 0x129c5d2805f04ee 0xb2418e82cd0246 0xe52015c0a903fe 0x33c0fd81ff06a6)) (q (w 0x163400e81431206 0x1ed46d080a90b36 0x1c002853302ee 0x8c05e402d8052) (w 0x8e0a180371682 0x2e419d8b2901a1 0x1fc03d89cf05d6 0x2fac01b8023027a))))))))) (q (q (q (q (q (w 0x8e002865f0286 0x320427d8f931205 0x11546aa801118ee 0x233c4b0842908f6) (w 0x12f426685b30e2e 0x29ec19d84b3099e 0x14193830115fa 0x8a018c8b70c52)) (q (w 0xa4003800f0b36 0x2034018882a801f 0x1c0168029001e 0x5ea007c0051b42) (w 0xa4003800f0b1a 0x240b688c0801f 0xa618082628047 0x44c02481290086))) (q (q (w 0x1400180230082 0x2400280031182 0x3c003858b0036 0x25640008cda8007) (w 0x1224345809119e6 0x4a2000c0090226 0x203441580010052 0x1fac22e800502da)) (q (w 0x48c0ff82cc8003 0x2a42c6892b1206 0x14645d187ad1472 0x3c01c80071056) (w 0x3c0018001119e 0xac2c588268003 0x4003800f044a 0x1b0441a82ee8007)))) (q (q (q (w 0x284406c87b90e2e 0x20ac28c812b064e 0x43c07f8259101a 0x5dc3458091129e) (w 0x242422e80050a66 0x1f44064007916e 0x84175830100ea 0x400180070152)) (q (w 0x107c78a401b801e 0x1c314801b119e 0x5400780010006 0x5a000c0051662) (w 0x89c3f74003827a 0x412002c0010fbe 0x2a400580131be6 0x7400f8e28800f))) (q (q (w 0x14003817d005e 0x1600081290152 0x1422e80410111 0x29f2002c0010252) (w 0x484003c0bd01aa 0xb240fb81fd01ce 0x2a400983e90fde 0x198c08d400b8002)) (q (w 0x2a4009800b0226 0x3e0ab8b608017 0x15d42af80050016 0x6200ac0010012) (w 0x9a00cc0250b16 0x1a00dc0a90662 0x45b040078022 0x145c06440118012))))) (q (q (q (w 0x7f416682c90246 0x4400d80e7000e 0x157c00980190c86 0x2400a80a90aea) (w 0x240008575001e 0x52400b80b0801f 0xb34164804b01be 0x4c073800703fa)) (q (w 0x992003c01b0152 0x55a007c009001e 0x42af89070016 0xc0ad400b8012) (w 0xb241f486630102 0x1400581ff059a 0x1c0ab40038152 0x24000855f120e))) (q (q (w 0xe00780030056 0x4481800d122d 0x323a001c00f0006 0x24000800300ce) (w 0x2872001c0031926 0x600480030002 0xa002c59d0005 0x14649800918e6)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h36 h44 h52 h58 h59 h64 h79 h91 h92 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u101 Z2000 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z181,Z4033,Z181,Z181⟩,(R u32 Z1199 32),Z2255,(R u120 Z3295 120)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u32 Z1516 32),Z2386,Z3563⟩,⟨(R (R Z670 u69 69) u79 79),Z1809,(R (R Z2641 u116 116) u123 123),Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3971 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R u57 Z2070 57),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3327⟩,⟨Z509,(R u32 Z1557 32),Z2411,Z3620⟩,⟨(R Z746 u16 16),(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37),Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1078 21),(R (R Z2141 u44 44) u58 58),Z3155⟩,⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1339 u122 122),Z2341,Z3432⟩,⟨(R u91 Z554 91),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2462,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),(R u120 Z2794 120),Z3905⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z466,Z4131,Z466,Z466⟩,(R u85 Z1478 85),Z2366,Z3495⟩,⟨Z609,Z1755,Z2541,Z3762⟩,⟨Z925,(R u37 Z1960 37),(R u120 Z2842 120),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,Z2020,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z258,Z4040,Z258,Z258⟩,(R u120 Z1218 120),Z2262,Z3302⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1532,Z2390,Z3570⟩,⟨(R Z697 u16 16),(R Z1814 u100 100),(R Z2646 u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3975 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨⟨Z363,Z4088,Z363,Z363⟩,Z1288,(R u101 Z2311 101),Z3337⟩,⟨Z517,Z1569,Z2420,Z3656⟩,⟨Z814,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),Z2152,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4117,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2345,Z3437⟩,⟨Z567,(R u37 (R u1 Z1677 1) 37),Z2478,Z3722⟩,⟨Z883,(R u37 Z1915 37),Z2804,Z3916⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4017,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1157 85),Z2201,Z3240⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,(R u85 Z1488 85),Z2370,Z3515⟩,⟨(R Z615 u92 92),(R Z1760 u100 100),Z2586,Z3774⟩,⟨Z930,(R u37 Z1971 37),(R u120 Z2887 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u120 Z1227 120),(R Z2271 u100 100),Z3317⟩,⟨⟨Z500,Z4160,Z500,Z500⟩,Z1544,Z2395,Z3610⟩,⟨Z708,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z2655 36) 52),Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3384⟩,⟨Z530,(R u91 Z1597 91),(R Z2434 u79 79),Z3666⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1896 101),Z2770,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),Z2161,Z3200⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u91 Z1393 91) u123 123),Z2351,Z3449⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2484,Z3746⟩,⟨Z901,(R u101 Z1935 101),Z2825,Z3920⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,(R u85 Z1168 85),(R Z2217 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z476,Z4140,Z476,Z476⟩,(R u32 Z1504 32),Z2374,Z3522⟩,⟨Z619,(R u36 Z1770 36),(R Z2592 u122 122),Z3813⟩,⟨Z934,(R u101 Z1985 101),(R u120 Z2894 120),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3964 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1040 u92 92) u116 116),(R u120 Z2057 120),Z3052⟩,⟨⟨Z291,Z4049,Z291,Z291⟩,(R u57 Z1245 57),Z2276,Z3321⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,(R Z1548 u96 96),Z2401,Z3615⟩,⟨Z722,(R u52 (R u36 Z1834 36) 52),(R u52 Z2662 52),Z3871⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),Z2124,(R u121 Z3138 121)⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1331,Z2333,Z3415⟩,⟨Z542,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),(R u120 Z2790 120),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R Z2168 u122 122),(R Z3207 u122 122)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,(R u21 Z1458 21),Z2359,Z3460⟩,⟨Z595,(R u36 Z1726 36),(R u57 Z2490 57),Z3756⟩,⟨Z921,(R u101 Z1939 101),(R u120 Z2838 120),Z3926⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,(R u32 Z1187 32),(R Z2222 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z481,Z4145,Z481,Z481⟩,(R u32 Z1512 32),Z2380,Z3546⟩,⟨Z650,Z1782,Z2606,Z3821⟩,⟨Z968,(R u101 Z1995 101),(R u120 (R Z2907 u116 116) 120),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z980 91),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,(R Z1205 u56 56),Z2256,Z3296⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,Z1518,Z2387,Z3564⟩,⟨Z671,Z1810,(R (R Z2642 u116 116) u123 123),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3972 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),(R u57 Z2074 57),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z309,Z4085,Z309,Z309⟩,(R u121 (R u91 Z1274 91) 121),Z2299,Z3328⟩,⟨Z512,(R u32 Z1561 32),Z2413,Z3641⟩,⟨(R Z747 u16 16),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3996,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1079 21),(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1340 u92 92) u122 122),Z2342,Z3433⟩,⟨(R u91 Z558 91),Z1659,Z2466,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),(R u120 Z2795 120),Z3908⟩⟩,⟨⟨⟨Z149,Z4014,Z149,Z149⟩,(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z469,Z4132,Z469,Z469⟩,(R u85 Z1481 85),Z2367,Z3496⟩,⟨(R Z612 u92 92),Z1756,(R u52 Z2553 52),Z3763⟩,⟨Z926,(R u37 Z1961 37),Z2849,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u36 Z2022 36),(R u121 Z2939 121)⟩,⟨⟨Z261,Z4041,Z261,Z261⟩,Z1220,Z2265,(R u120 Z3304 120)⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1533,Z2391,Z3591⟩,⟨Z698,(R Z1815 u100 100),(R u52 Z2649 52),Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3978 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨(R Z375 u16 16),Z4089,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1294,(R u101 Z2316 101),Z3339⟩,⟨Z519,Z1573,Z2425,Z3661⟩,⟨Z816,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z2154,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2346,Z3439⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 (R u1 Z1678 1) 37),Z2479,Z3724⟩,⟨Z894,(R u101 Z1932 101),Z2806,Z3917⟩⟩,⟨⟨⟨Z155,Z4020,Z155,Z155⟩,(R u85 Z1158 85),Z2203,Z3247⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,Z1500,Z2371,Z3517⟩,⟨(R Z616 u92 92),(R Z1761 u100 100),(R (R Z2588 u116 116) u122 122),Z3776⟩,⟨Z931,(R u37 Z1972 37),(R u120 Z2888 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3961 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1037 u92 92) u116 116),(R u120 Z2047 120),(R u121 Z2943 121)⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,(R Z1229 u96 96),(R Z2273 u100 100),Z3318⟩,⟨⟨Z501,Z4161,Z501,Z501⟩,Z1545,Z2398,Z3612⟩,⟨Z709,(R u36 Z1825 36),(R u52 Z2656 52),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u121 Z2109 121),Z3129⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,(R Z1313 u58 58),Z2329,Z3390⟩,⟨(R Z533 u27 27),(R (R Z1603 u79 79) u96 96),Z2435,Z3668⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1898 101),Z2771,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4004,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R Z2164 u122 122),Z3204⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,Z2354,Z3454⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2485,Z3747⟩,⟨Z903,(R u101 Z1936 101),Z2826,Z3921⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4025,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1169 85),(R Z2219 u123 123),(R Z3259 u123 123)⟩,⟨⟨Z477,Z4141,Z477,Z477⟩,Z1507,Z2375,Z3524⟩,⟨Z621,(R u36 Z1771 36),(R (R Z2593 u116 116) u122 122),Z3816⟩,⟨Z936,(R u101 Z1986 101),(R u120 Z2900 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3967 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1041 u92 92) u116 116),(R Z2059 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,(R Z1256 u27 27),(R u37 Z2278 37),Z3322⟩,⟨Z505,(R Z1550 u96 96),Z2402,Z3616⟩,⟨Z723,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z2663 36) 52),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2135,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z408 1),Z4099,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1336 u92 92) u122 122),Z2335,Z3420⟩,⟨(R u91 Z546 91),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),(R u120 Z2791 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R Z2169 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z462,Z4127,Z462,Z462⟩,(R u21 Z1461 21),Z2361,Z3467⟩,⟨Z596,(R u36 Z1727 36),Z2511,Z3758⟩,⟨Z922,Z1957,(R u120 Z2839 120),Z3927⟩⟩,⟨⟨⟨Z175,Z4029,Z175,Z175⟩,(R u32 Z1190 32),Z2250,Z3291⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,(R u32 Z1513 32),Z2382,Z3547⟩,⟨Z651,Z1783,(R Z2620 u59 59),Z3823⟩,⟨Z969,(R u101 Z1996 101),(R u120 (R Z2908 u116 116) 120),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3953,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z982 91),(R u36 Z2016 36),(R u57 Z2925 57)⟩,⟨⟨(R Z189 u100 100),Z4037,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1214,Z2259,(R u120 Z3298 120)⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,Z1519,Z2388,Z3566⟩,⟨Z678,Z1811,(R (R Z2644 u116 116) u123 123),Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3973 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1053 21),(R u57 Z2076 57),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z323 u5 5),Z4086,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2304 101),Z3331⟩,⟨Z513,(R u32 Z1562 32),Z2414,Z3653⟩,⟨(R Z748 u16 16),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z2145,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1378 91),Z2343,Z3434⟩,⟨(R Z560 u79 79),(R u37 (R u1 Z1666 1) 37),Z2468,Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1912 37),Z2796,Z3910⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4015,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1145 21),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z470,Z4133,Z470,Z470⟩,(R u85 Z1482 85),Z2368,Z3506⟩,⟨Z613,Z1757,(R Z2566 u58 58),Z3764⟩,⟨Z927,(R u37 Z1962 37),Z2850,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,Z2026,(R u121 Z2940 121)⟩,⟨⟨Z262,Z4042,Z262,Z262⟩,(R u120 Z1221 120),Z2268,(R u120 Z3307 120)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1536,Z2392,Z3602⟩,⟨Z699,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z2650 36) 52),Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3979 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3341⟩,⟨Z521,(R Z1579 u27 27),(R Z2430 u79 79),Z3663⟩,⟨Z818,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),Z2156,Z3194⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2348,Z3445⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 (R u65 Z1692 65) 101),Z2482,Z3739⟩,⟨Z897,(R u101 Z1933 101),Z2823,Z3918⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4021,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1166 85),Z2205,Z3253⟩,⟨⟨Z474,Z4138,Z474,Z474⟩,(R u32 Z1501 32),Z2372,Z3519⟩,⟨(R Z617 u92 92),(R Z1762 u100 100),(R (R Z2589 u116 116) u122 122),Z3786⟩,⟨Z932,(R u37 Z1974 37),(R u120 Z2889 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3962 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1038 u116 116),(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,Z1235,(R Z2274 u100 100),Z3319⟩,⟨⟨Z502,Z4165,Z502,Z502⟩,Z1546,Z2399,Z3613⟩,⟨Z719,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z2657 36) 52),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z2112,(R u121 Z3132 121)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,(R (R Z1314 u28 28) u58 58),Z2330,Z3399⟩,⟨(R Z538 u27 27),(R u32 Z1608 32),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 (R Z1904 u69 69) 101),Z2773,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R Z2166 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u21 Z1449 21),Z2356,Z3456⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1712,Z2486,Z3749⟩,⟨Z906,(R u101 Z1937 101),(R Z2829 u56 56),Z3922⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4026,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1170 85),(R Z2220 u123 123),(R Z3260 u123 123)⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,Z1510,Z2377,Z3525⟩,⟨Z622,(R u36 Z1773 36),Z2594,Z3817⟩,⟨(R Z962 u27 27),(R u101 Z1987 101),(R u120 Z2901 120),Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3968 u79 79),Z35,Z35⟩,(R u21 Z1044 21),Z2064,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2281 37),Z3323⟩,⟨Z506,Z1553,Z2408,Z3618⟩,⟨Z737,(R (R u36 Z1840 36) u44 44),(R u52 (R u36 Z2667 36) 52),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R (R Z2138 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1337 u92 92) u122 122),Z2339,Z3424⟩,⟨Z547,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),(R u120 Z2792 120),Z3901⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,(R u21 Z1132 21),Z2170,(R Z3210 u122 122)⟩,⟨⟨Z463,Z4128,Z463,Z463⟩,Z1470,Z2362,Z3489⟩,⟨Z598,Z1729,(R u121 Z2516 121),Z3759⟩,⟨Z923,Z1958,(R u120 Z2840 120),Z3929⟩⟩,⟨⟨⟨Z178,Z4031,Z178,Z178⟩,(R u32 Z1193 32),Z2252,(R u120 Z3292 120)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R u32 Z1514 32),Z2383,Z3551⟩,⟨(R (R Z665 u69 69) u79 79),Z1785,Z2636,Z3825⟩,⟨(R u91 Z970 91),(R u101 Z1997 101),(R u120 Z2909 120),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,(R u36 Z2018 36),(R u57 Z2928 57)⟩,⟨⟨(R Z191 u100 100),Z4039,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u120 Z1215 120),Z2261,(R u120 Z3301 120)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,Z1525,Z2389,Z3569⟩,⟨(R Z694 u16 16),(R Z1813 u100 100),(R (R Z2645 u116 116) u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3974 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3105⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4087,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3333⟩,⟨Z516,(R u32 Z1563 32),Z2416,Z3654⟩,⟨(R Z749 u16 16),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1083 21),Z2147,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1384 91),Z2344,Z3436⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),Z2470,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),Z2797,Z3915⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4016,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1156 85),Z2198,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,(R u85 Z1487 85),Z2369,Z3510⟩,⟨(R Z614 u92 92),Z1758,Z2577,Z3773⟩,⟨Z929,(R u37 Z1970 37),Z2858,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u36 Z2029 36),(R u121 Z2941 121)⟩,⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1224 120),(R Z2270 u100 100),(R Z3313 u96 96)⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1543,Z2394,Z3608⟩,⟨Z700,(R u36 Z1822 36),(R u52 Z2651 52),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1064 85),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3372⟩,⟨Z525,(R u91 Z1592 91),(R Z2432 u79 79),Z3665⟩,⟨Z821,(R u101 Z1895 101),Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z2158,Z3199⟩,⟨⟨(R u65 Z446 65),Z4121,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2349,Z3446⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2483,Z3742⟩,⟨Z898,(R u101 Z1934 101),Z2824,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4023,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1167 85),Z2214,Z3257⟩,⟨⟨Z475,Z4139,Z475,Z475⟩,(R u32 Z1503 32),Z2373,Z3521⟩,⟨Z618,Z1765,(R (R Z2591 u116 116) u122 122),Z3810⟩,⟨Z933,Z1983,(R u120 Z2893 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3963 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1039 u92 92) u116 116),(R u120 Z2053 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z289,Z4048,Z289,Z289⟩,(R u57 Z1242 57),(R Z2275 u100 100),Z3320⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,(R Z1547 u96 96),Z2400,Z3614⟩,⟨Z720,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z2661 36) 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),Z2117,(R u121 Z3137 121)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1319,Z2332,Z3412⟩,⟨(R u91 Z541 91),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2457 u16 16) u44 44),Z3680⟩,⟨Z830,Z1905,(R Z2776 u56 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R Z2167 u122 122),(R Z3206 u122 122)⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u21 Z1455 21),Z2358,Z3458⟩,⟨Z592,(R u36 Z1723 36),Z2487,Z3752⟩,⟨Z920,(R u101 Z1938 101),(R u120 Z2837 120),Z3923⟩⟩,⟨⟨⟨Z172,Z4027,Z172,Z172⟩,Z1182,(R Z2221 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z479,Z4143,Z479,Z479⟩,(R u32 Z1511 32),Z2379,Z3545⟩,⟨(R Z643 u5 5),(R u36 Z1774 36),(R u52 Z2600 52),Z3820⟩,⟨(R u91 Z967 91),(R u101 Z1988 101),(R u120 (R Z2906 u116 116) 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3970 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1045 21),(R u57 Z2067 57),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z305,Z4083,Z305,Z305⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3325⟩,⟨Z507,(R u32 Z1556 32),Z2409,Z3619⟩,⟨Z743,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z3875⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u21 Z1077 21),(R (R Z2140 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1338 u92 92) u122 122),Z2340,Z3427⟩,⟨(R u91 Z548 91),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1909 37),(R u120 Z2793 120),Z3904⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,(R u85 Z1475 85),Z2365,Z3491⟩,⟨Z606,Z1737,Z2537,Z3760⟩,⟨Z924,(R u37 Z1959 37),(R u120 Z2841 120),Z3930⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,(R u32 Z1196 32),Z2253,Z3293⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u32 Z1515 32),Z2385,Z3557⟩,⟨(R (R Z668 u69 69) u79 79),Z1808,Z2639,Z3830⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),(R u120 (R Z2910 u116 116) 120),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
